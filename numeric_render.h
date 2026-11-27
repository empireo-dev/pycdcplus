#pragma once

// nxscriptpp's lossless numeric-source rendering helpers for bundled pycdc.
#include <charconv>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <limits>
#include <stdexcept>
#include <string>
#include <system_error>
#include <vector>
#include <utility>

namespace nxscriptpp_pycdc {

inline std::string parenthesize_negative(std::string literal)
{
    return !literal.empty() && literal.front() == '-' ? "(" + literal + ")" : literal;
}

inline std::string integer(std::int64_t value, bool python2_long = false)
{
    char buffer[32];
    const auto result = std::to_chars(buffer, buffer + sizeof(buffer), value);
    if (result.ec != std::errc{}) throw std::runtime_error("cannot render integer constant");
    std::string literal(buffer, result.ptr);
    if (python2_long) literal += 'L';
    return parenthesize_negative(std::move(literal));
}

inline double parse_float(std::string text)
{
    const auto first = text.find_first_not_of(" \t\r\n\f\v");
    if (first == std::string::npos) throw std::runtime_error("empty legacy float constant");
    text = text.substr(first, text.find_last_not_of(" \t\r\n\f\v") - first + 1);
    if (text.front() == '+') text.erase(0, 1);
    double value = 0;
    const auto result = std::from_chars(text.data(), text.data() + text.size(), value);
    if (result.ec != std::errc{} || result.ptr != text.data() + text.size())
        throw std::runtime_error("invalid legacy float constant");
    return value;
}

inline void require_number(double value)
{
    // Python has no NaN literal. A constructor call can be shadowed and loses
    // payload/signaling information; never silently substitute one.
    if (std::isnan(value))
        throw std::runtime_error("NaN constant cannot be rendered faithfully as a Python literal");
}

inline std::string real(double value)
{
    require_number(value);
    if (std::isinf(value)) return std::signbit(value) ? "(-1e10000)" : "1e10000";
    char buffer[64];
    const auto result = std::to_chars(buffer, buffer + sizeof(buffer), value,
        std::chars_format::general, std::numeric_limits<double>::max_digits10);
    if (result.ec != std::errc{}) throw std::runtime_error("cannot render float constant");
    std::string literal(buffer, result.ptr);
    if (literal.find_first_of(".eE") == std::string::npos) literal += ".0";
    return parenthesize_negative(std::move(literal));
}

inline std::string complex(double re, double im)
{
    require_number(re); require_number(im);
    // Each expression uses only literals/operators, never a possibly-shadowed
    // float()/complex() name. The zero cases preserve BOTH component sign bits.
    const auto imaginary = real(std::fabs(im)) + "j";
    if (re == 0.0 && im == 0.0) {
        if (!std::signbit(re) && !std::signbit(im)) return "0.0j";
        if (std::signbit(re) && std::signbit(im)) return "(-(0.0j))";
        if (std::signbit(re)) return "(-0.0-0.0j)";
        return "(-0.0j-(-0.0))";
    }
    if (im == 0.0) {
        if (std::signbit(im)) return "(-(" + real(-re) + "+0.0j))";
        return "(" + real(re) + "+0.0j)";
    }
    if (re == 0.0) {
        if (std::signbit(re))
            return std::signbit(im) ? "(-(" + imaginary + "))" : "(-(0.0-" + imaginary + "))";
        return std::signbit(im) ? "(0.0-" + imaginary + ")" : imaginary;
    }
    return "(" + real(re) + (std::signbit(im) ? "-" : "+") + imaginary + ")";
}

inline std::string long_integer(const std::vector<int>& digits, bool negative, bool python2)
{
    // Marshal longs use little-endian base-2^15 digits. Convert to hex without
    // signed shifts, precision loss, or assumptions about machine long width.
    constexpr char hex[] = "0123456789abcdef";
    std::string literal;
    literal.reserve((digits.size() * 15 + 3) / 4);
    unsigned accumulator = 0, bits = 0;
    for (const int digit : digits) {
        if (digit < 0 || digit > 0x7fff) throw std::runtime_error("invalid marshal long digit");
        accumulator |= static_cast<unsigned>(digit) << bits;
        bits += 15;
        while (bits >= 4) {
            literal += hex[accumulator & 15];
            accumulator >>= 4; bits -= 4;
        }
    }
    if (bits) literal += hex[accumulator & 15];
    while (!literal.empty() && literal.back() == '0') literal.pop_back();
    if (literal.empty()) literal = "0";
    else {
        for (std::size_t i = 0, j = literal.size() - 1; i < j; ++i, --j)
            std::swap(literal[i], literal[j]);
    }
    const bool nonzero = literal != "0";
    return parenthesize_negative(std::string(negative && nonzero ? "-0x" : "0x") + literal + (python2 ? "L" : ""));
}

inline std::string legacy_int64(const std::vector<int>& words, bool python2)
{
    if (words.size() != 4) throw std::runtime_error("invalid legacy 64-bit integer");
    std::uint64_t bits = 0;
    for (unsigned i = 0; i < 4; ++i)
        bits |= std::uint64_t{static_cast<unsigned>(words[i]) & 0xffffu} << (16 * i);
    std::int64_t value;
    std::memcpy(&value, &bits, sizeof(value));
    // CPython 2 unmarshals TYPE_INT64 as long when C long is 32 bits.
    return integer(value, python2 && sizeof(long) == 4);
}
} // namespace nxscriptpp_pycdc
