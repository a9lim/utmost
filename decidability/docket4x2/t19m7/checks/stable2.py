from stable import *


def search(n):
    cnt = Counter()
    for z, rs, t in paths(n, 80000):
        r = "".join(p(*k) for k in rs)
        k, b = dead(t)
        if b.startswith(blocked):
            b = blocked
        elif b.startswith(failed):
            b = failed
        y = rawact("T" + r + Q, b[len(S) :])
        key = (
            b == blocked,
            "a"
            if y and y.startswith(blocked)
            else "b"
            if y and y.startswith(failed)
            else "c"
            if y and y.startswith(signal)
            else "d",
        )
        cnt[key] += 1
        if key in [(True, "a"), (False, "b")]:
            print("match", k, z, rs, b, y, flush=True)
            return
        if y and (y.startswith(failed) or y.startswith(blocked)):
            u = rawact("T" + r + Q, (failed if y.startswith(failed) else blocked)[len(S) :])
            if u and (u.startswith(failed) or u.startswith(blocked)):
                print("dual", k, z, rs, b, y, u, flush=True)
                return
    print(cnt)


if __name__ == "__main__":
    search(6)
