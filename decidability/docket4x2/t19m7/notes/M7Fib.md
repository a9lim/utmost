# C excursions and Fibonacci addition on M7

[Overview](../README.md) · Run commands from [checks](../checks/).

Start in C on the nearest cell of a finite left word, blanks beyond.
Read it nearest first. The first 0 ends a scan across some number m
of ones. On the way back the machine writes an alternating word ending
in 1. It returns in D for even m and C for odd m, after exactly 2m+1
steps. Everything to the right of this excursion stays unchanged.

Give the left bits weights 1, 2, 3, 5, 8, 13, … in that order. Each
C excursion adds exactly **one**. More generally, with weights
a, b, a+b, a+2b, … the gain is a for a D return and b−a for a C return.
This follows by induction on the initial run of ones. When the run is
nonempty the recursive excursion uses weights b, a+b and swaps the two
return states. See physical, gain and unit in [M7Fib.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Tiles/M7Fib.lean).

If the right side keeps sending C into an initially blank left side,
the replies form the Fibonacci word

    D C D D C D C D D C D D C …
    D ↦ DC        C ↦ D.

After the first D the nearest bit is 1. For a call one cell deeper
that replies D, the near cell replies C and a further C entry there
gives D. For a deeper C the near cell replies D. Either way the near
bit is back at 1. This gives the expansion D ↦ CD, C ↦ D with an
initial D, equivalent to the substitution above. Theorem trace proves
the prefix identity using finite words.

With F₀ = 0 and F₁ = 1, after Fₙ₊₃−2 entries from blank the left side
is exactly n ones. One more entry makes an alternating word of length
n+1 ending in 1. If the next left entry is A for n even or B for n odd,
the machine halts n+3 steps later regardless of the right continuation.
See fill, more, count and shuts.

These counts assume the right side supplies the indicated entries.
A concrete test starting in C on the bracketed cell is

    [0]011011001110001111111110111

The first twelve excursions reply DCDDCDCDDCDD. The next A entry
on 10101 halts seven steps later, at physical step 2,329.
Run python3 check_fib.py to check 2,584 consecutive excursions, the
example and 65,534 single responses from the right. The more general
[recursive tile model](M7Tiles.md) includes the other possible entries.
