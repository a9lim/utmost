"""ctypes wrapper of libvis.so: A visit of M4 by the machine. A(w) -> (state, out) | 'E' | 'G' | '?'"""
import ctypes, os
_lib = ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'libvis.so'))
_buf = ctypes.create_string_buffer(4096)
def A(w, fuel=10**8):
    L = ctypes.c_int(0); st = ctypes.c_long(0)
    r = _lib.visit_s(w.encode(), len(w), _buf, ctypes.byref(L), ctypes.byref(st), ctypes.c_long(fuel))
    if r >= 1: return ('BCD'[r - 1], _buf.raw[:L.value].decode())
    return {-1: 'E', -2: 'G'}.get(r, '?')
