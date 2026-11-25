def handler_return(call):
    try:
        call()
    except ValueError:
        return 0
    except Exception:
        x=1
    return 2

def handler_raise(call):
    try:
        call()
    except ValueError:
        raise TypeError("bad")
    except Exception:
        return 1
    return 2

def handler_else(call):
    try:
        call()
    except ValueError:
        return 0
    except Exception:
        return 1
    else:
        call(3)
    return 2

def bare_handler(call):
    try:
        call()
    except:
        return 1
    return 2

def nested(call):
    try:
        call()
    except ValueError:
        try:
            call(1)
        except TypeError:
            return 3
        return 1
    return 2

def nested_try_return(call):
    try:
        result = call(0)
    except KeyError:
        try:
            return call(1)
        except TypeError:
            return call(2)
    return result()
