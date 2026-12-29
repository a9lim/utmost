/* A plain single-tape TM run loop for the near-miss bench (tm.py loads it).

   tab[(q * nsym + a) * 3 + 0..2] = write, move (+1 or -1), next state;
   next = -1 is the halt (the halt takes a step and leaves the tape alone).

   tm_run executes from (*head, *state) until one of:
     0  the head stands on `left` in a state of `turnmask`, after at least one
        step of this call (the entry there is not executed yet);
     1  a halt entry was read (*haltkey = q * nsym + a);
     2  `maxsteps` steps done;
     3  the head left [lo, hi);
     4  the head stands on `arrive` (if arrive >= 0), after at least one step.
   With left < 0 the turn is a blank left of every nonblank cell written
   (*lowest, updated as cells are written; erasures are not tracked).
   `used[q * nsym + a]` is set for every entry read; `*hiwater` is the
   largest cell index the head has stood on.

   Build: cc -O2 -shared -fPIC -o tmcore.so tmcore.c
*/
int tm_run(const int *tab, int nsym, unsigned char *tape, int lo, int hi,
           int *head, int *state, long maxsteps, long *steps, int left,
           unsigned turnmask, unsigned char *used, int *haltkey, int *hiwater,
           int arrive, int *lowest)
{
    int h = *head, q = *state, hw = *hiwater;
    long n = 0;
    for (;;) {
        /* left >= 0: the turn is at cell `left`; left < 0: the turn is any
           blank cell left of every nonblank written so far (*lowest) */
        if (n > 0 && ((turnmask >> q) & 1u) &&
            (left >= 0 ? h == left : (tape[h] == 0 && h < *lowest))) {
            *head = h; *state = q; *steps += n; *hiwater = hw;
            return 0;
        }
        if (n > 0 && h == arrive) {
            *head = h; *state = q; *steps += n; *hiwater = hw;
            return 4;
        }
        if (n >= maxsteps) {
            *head = h; *state = q; *steps += n; *hiwater = hw;
            return 2;
        }
        int key = q * nsym + tape[h];
        const int *e = tab + 3 * key;
        used[key] = 1;
        n++;
        if (e[2] < 0) {
            *head = h; *state = q; *steps += n; *haltkey = key; *hiwater = hw;
            return 1;
        }
        tape[h] = (unsigned char)e[0];
        if (e[0] && h < *lowest) *lowest = h;
        h += e[1];
        q = e[2];
        if (h < lo || h >= hi) {
            *head = h; *state = q; *steps += n; *hiwater = hw;
            return 3;
        }
        if (h > hw) hw = h;
    }
}
