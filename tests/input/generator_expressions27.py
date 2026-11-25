def gen_0(xs,a,call):
    return (x*x for x in xs)

def gen_1(xs,a,call):
    return sum(x*x for x in xs)

def gen_2(xs,a,call):
    return sum(x for x in xs if x)

def gen_3(xs,a,call):
    return sum(x for x in xs if not x)

def gen_4(xs,a,call):
    return sum(x for x in xs if x if x>1)

def gen_5(xs,a,call):
    return sum(x*y for x,y in xs)

def gen_6(xs,a,call):
    return sum(x*y for x in xs for y in xs)

def gen_7(xs,a,call):
    return sum(x*a for x in xs)

def gen_9(xs,a,call):
    return sum(y for x in xs if x for y in xs if y)

def gen_10(xs,a,call):
    return call((x for x in xs), a)

def gen_11(xs,a,call):
    return call(value=(x for x in xs))

def gen_12(xs,a,call):
    return sum(y for y in (x for x in xs))

def gen_13(xs,a,call):
    return (call(x) for x in call(xs))

def gen_none_body(xs,a):
    return (None for x in xs)

def gen_none_iterable(xs,a):
    return (x for x in None)

def gen_boolean_body(xs,a):
    return (x or a for x in xs)
