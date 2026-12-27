/-!
Depth-91 ordinary callback under returning words: arithmetic core
(part `lean-7e4887e7de7d`, triage classification `n-0b16f3c3b0`,
findings `n-fdc48f9bb1`, kelvinleung).

At the depth-91 prefix `t ≡ 2198171504080851633366083956 (mod 2^91)`
the raw clock-141 arms are `(x, 9x - 7)`.  This standalone file
(no imports) proves uniformly in the parameter `u`:

* two exact returns of the pair shape: `x = 1 + 4u` in 2 steps and
  `x = 4 + 8u` in 3 steps, restoring `(x', 9x' - 7)`;
* three exact exits to ordinary contact: `x = 119 + 256u` in 8 steps,
  `x = 67 + 512u` and `x = 439 + 512u` in 9 steps, both arms reaching
  the same value;
* composition over any finite list of return choices (`WordOk`),
  hence a meeting of the two arms after any return word followed by
  an exit, and the comparison `P B ↔ P (9B - 1)` for shortcut-
  invariant `P` from explicit raw-arm contact hypotheses;
* disjointness of the five starting residue classes modulo 512 and
  the density arithmetic `(1/128) / (1 - 3/8) = 1/80` in
  cross-multiplied form.

Explicit remaining inputs, not proved here: identification of the
raw clock-141 arms at actual depth-91 buyers with `(x, 9x - 7)` for
an odd-slope affine `x(t)`, the CRT coset construction pulling each
word back to a `t` refinement class (and its density), equal-clock
minimality, and the original-rank `Q(P, B)` consumer.  Those enter
only through the explicit hypotheses of `q_of_word_exit`.  Not every
depth-91 point is covered; this file alone discharges neither
callback and does not prove Collatz.
-/

namespace Depth91ReturnWords

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Iterated shortcut step. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter k (T n)

theorem step_even (n : Nat) : T (2 * n) = n := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

theorem step_odd (n : Nat) : T (2 * n + 1) = 3 * n + 2 := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

theorem iter_add (a b n : Nat) : iter (a + b) n = iter b (iter a n) := by
  induction a generalizing n with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
      have h : a + 1 + b = (a + b) + 1 := by omega
      rw [h]
      show iter (a + b) (T n) = iter b (iter a (T n))
      exact ih (T n)

theorem return1_lower (u : Nat) : iter 2 (1 + 4 * u) = 1 + 3 * u := by
  rw [show iter 2 (1 + 4 * u) = iter 1 (T (1 + 4 * u)) from rfl]
  have h0 : 1 + 4 * u = 2 * (0 + 2 * u) + 1 := by omega
  rw [h0, step_odd]
  have e0 : 3 * (0 + 2 * u) + 2 = 2 + 6 * u := by omega
  rw [e0]
  rw [show iter 1 (2 + 6 * u) = iter 0 (T (2 + 6 * u)) from rfl]
  have h1 : 2 + 6 * u = 2 * (1 + 3 * u) := by omega
  rw [h1, step_even]
  rfl

theorem return1_upper (u : Nat) : iter 2 (2 + 36 * u) = 2 + 27 * u := by
  rw [show iter 2 (2 + 36 * u) = iter 1 (T (2 + 36 * u)) from rfl]
  have h0 : 2 + 36 * u = 2 * (1 + 18 * u) := by omega
  rw [h0, step_even]
  rw [show iter 1 (1 + 18 * u) = iter 0 (T (1 + 18 * u)) from rfl]
  have h1 : 1 + 18 * u = 2 * (0 + 9 * u) + 1 := by omega
  rw [h1, step_odd]
  have e1 : 3 * (0 + 9 * u) + 2 = 2 + 27 * u := by omega
  rw [e1]
  rfl

theorem return2_lower (u : Nat) : iter 3 (4 + 8 * u) = 2 + 3 * u := by
  rw [show iter 3 (4 + 8 * u) = iter 2 (T (4 + 8 * u)) from rfl]
  have h0 : 4 + 8 * u = 2 * (2 + 4 * u) := by omega
  rw [h0, step_even]
  rw [show iter 2 (2 + 4 * u) = iter 1 (T (2 + 4 * u)) from rfl]
  have h1 : 2 + 4 * u = 2 * (1 + 2 * u) := by omega
  rw [h1, step_even]
  rw [show iter 1 (1 + 2 * u) = iter 0 (T (1 + 2 * u)) from rfl]
  have h2 : 1 + 2 * u = 2 * (0 + 1 * u) + 1 := by omega
  rw [h2, step_odd]
  have e2 : 3 * (0 + 1 * u) + 2 = 2 + 3 * u := by omega
  rw [e2]
  rfl

theorem return2_upper (u : Nat) : iter 3 (29 + 72 * u) = 11 + 27 * u := by
  rw [show iter 3 (29 + 72 * u) = iter 2 (T (29 + 72 * u)) from rfl]
  have h0 : 29 + 72 * u = 2 * (14 + 36 * u) + 1 := by omega
  rw [h0, step_odd]
  have e0 : 3 * (14 + 36 * u) + 2 = 44 + 108 * u := by omega
  rw [e0]
  rw [show iter 2 (44 + 108 * u) = iter 1 (T (44 + 108 * u)) from rfl]
  have h1 : 44 + 108 * u = 2 * (22 + 54 * u) := by omega
  rw [h1, step_even]
  rw [show iter 1 (22 + 54 * u) = iter 0 (T (22 + 54 * u)) from rfl]
  have h2 : 22 + 54 * u = 2 * (11 + 27 * u) := by omega
  rw [h2, step_even]
  rfl

theorem exit1_lower (u : Nat) : iter 8 (119 + 256 * u) = 38 + 81 * u := by
  rw [show iter 8 (119 + 256 * u) = iter 7 (T (119 + 256 * u)) from rfl]
  have h0 : 119 + 256 * u = 2 * (59 + 128 * u) + 1 := by omega
  rw [h0, step_odd]
  have e0 : 3 * (59 + 128 * u) + 2 = 179 + 384 * u := by omega
  rw [e0]
  rw [show iter 7 (179 + 384 * u) = iter 6 (T (179 + 384 * u)) from rfl]
  have h1 : 179 + 384 * u = 2 * (89 + 192 * u) + 1 := by omega
  rw [h1, step_odd]
  have e1 : 3 * (89 + 192 * u) + 2 = 269 + 576 * u := by omega
  rw [e1]
  rw [show iter 6 (269 + 576 * u) = iter 5 (T (269 + 576 * u)) from rfl]
  have h2 : 269 + 576 * u = 2 * (134 + 288 * u) + 1 := by omega
  rw [h2, step_odd]
  have e2 : 3 * (134 + 288 * u) + 2 = 404 + 864 * u := by omega
  rw [e2]
  rw [show iter 5 (404 + 864 * u) = iter 4 (T (404 + 864 * u)) from rfl]
  have h3 : 404 + 864 * u = 2 * (202 + 432 * u) := by omega
  rw [h3, step_even]
  rw [show iter 4 (202 + 432 * u) = iter 3 (T (202 + 432 * u)) from rfl]
  have h4 : 202 + 432 * u = 2 * (101 + 216 * u) := by omega
  rw [h4, step_even]
  rw [show iter 3 (101 + 216 * u) = iter 2 (T (101 + 216 * u)) from rfl]
  have h5 : 101 + 216 * u = 2 * (50 + 108 * u) + 1 := by omega
  rw [h5, step_odd]
  have e5 : 3 * (50 + 108 * u) + 2 = 152 + 324 * u := by omega
  rw [e5]
  rw [show iter 2 (152 + 324 * u) = iter 1 (T (152 + 324 * u)) from rfl]
  have h6 : 152 + 324 * u = 2 * (76 + 162 * u) := by omega
  rw [h6, step_even]
  rw [show iter 1 (76 + 162 * u) = iter 0 (T (76 + 162 * u)) from rfl]
  have h7 : 76 + 162 * u = 2 * (38 + 81 * u) := by omega
  rw [h7, step_even]
  rfl

theorem exit1_upper (u : Nat) : iter 8 (1064 + 2304 * u) = 38 + 81 * u := by
  rw [show iter 8 (1064 + 2304 * u) = iter 7 (T (1064 + 2304 * u)) from rfl]
  have h0 : 1064 + 2304 * u = 2 * (532 + 1152 * u) := by omega
  rw [h0, step_even]
  rw [show iter 7 (532 + 1152 * u) = iter 6 (T (532 + 1152 * u)) from rfl]
  have h1 : 532 + 1152 * u = 2 * (266 + 576 * u) := by omega
  rw [h1, step_even]
  rw [show iter 6 (266 + 576 * u) = iter 5 (T (266 + 576 * u)) from rfl]
  have h2 : 266 + 576 * u = 2 * (133 + 288 * u) := by omega
  rw [h2, step_even]
  rw [show iter 5 (133 + 288 * u) = iter 4 (T (133 + 288 * u)) from rfl]
  have h3 : 133 + 288 * u = 2 * (66 + 144 * u) + 1 := by omega
  rw [h3, step_odd]
  have e3 : 3 * (66 + 144 * u) + 2 = 200 + 432 * u := by omega
  rw [e3]
  rw [show iter 4 (200 + 432 * u) = iter 3 (T (200 + 432 * u)) from rfl]
  have h4 : 200 + 432 * u = 2 * (100 + 216 * u) := by omega
  rw [h4, step_even]
  rw [show iter 3 (100 + 216 * u) = iter 2 (T (100 + 216 * u)) from rfl]
  have h5 : 100 + 216 * u = 2 * (50 + 108 * u) := by omega
  rw [h5, step_even]
  rw [show iter 2 (50 + 108 * u) = iter 1 (T (50 + 108 * u)) from rfl]
  have h6 : 50 + 108 * u = 2 * (25 + 54 * u) := by omega
  rw [h6, step_even]
  rw [show iter 1 (25 + 54 * u) = iter 0 (T (25 + 54 * u)) from rfl]
  have h7 : 25 + 54 * u = 2 * (12 + 27 * u) + 1 := by omega
  rw [h7, step_odd]
  have e7 : 3 * (12 + 27 * u) + 2 = 38 + 81 * u := by omega
  rw [e7]
  rfl

theorem exit2_lower (u : Nat) : iter 9 (67 + 512 * u) = 11 + 81 * u := by
  rw [show iter 9 (67 + 512 * u) = iter 8 (T (67 + 512 * u)) from rfl]
  have h0 : 67 + 512 * u = 2 * (33 + 256 * u) + 1 := by omega
  rw [h0, step_odd]
  have e0 : 3 * (33 + 256 * u) + 2 = 101 + 768 * u := by omega
  rw [e0]
  rw [show iter 8 (101 + 768 * u) = iter 7 (T (101 + 768 * u)) from rfl]
  have h1 : 101 + 768 * u = 2 * (50 + 384 * u) + 1 := by omega
  rw [h1, step_odd]
  have e1 : 3 * (50 + 384 * u) + 2 = 152 + 1152 * u := by omega
  rw [e1]
  rw [show iter 7 (152 + 1152 * u) = iter 6 (T (152 + 1152 * u)) from rfl]
  have h2 : 152 + 1152 * u = 2 * (76 + 576 * u) := by omega
  rw [h2, step_even]
  rw [show iter 6 (76 + 576 * u) = iter 5 (T (76 + 576 * u)) from rfl]
  have h3 : 76 + 576 * u = 2 * (38 + 288 * u) := by omega
  rw [h3, step_even]
  rw [show iter 5 (38 + 288 * u) = iter 4 (T (38 + 288 * u)) from rfl]
  have h4 : 38 + 288 * u = 2 * (19 + 144 * u) := by omega
  rw [h4, step_even]
  rw [show iter 4 (19 + 144 * u) = iter 3 (T (19 + 144 * u)) from rfl]
  have h5 : 19 + 144 * u = 2 * (9 + 72 * u) + 1 := by omega
  rw [h5, step_odd]
  have e5 : 3 * (9 + 72 * u) + 2 = 29 + 216 * u := by omega
  rw [e5]
  rw [show iter 3 (29 + 216 * u) = iter 2 (T (29 + 216 * u)) from rfl]
  have h6 : 29 + 216 * u = 2 * (14 + 108 * u) + 1 := by omega
  rw [h6, step_odd]
  have e6 : 3 * (14 + 108 * u) + 2 = 44 + 324 * u := by omega
  rw [e6]
  rw [show iter 2 (44 + 324 * u) = iter 1 (T (44 + 324 * u)) from rfl]
  have h7 : 44 + 324 * u = 2 * (22 + 162 * u) := by omega
  rw [h7, step_even]
  rw [show iter 1 (22 + 162 * u) = iter 0 (T (22 + 162 * u)) from rfl]
  have h8 : 22 + 162 * u = 2 * (11 + 81 * u) := by omega
  rw [h8, step_even]
  rfl

theorem exit2_upper (u : Nat) : iter 9 (596 + 4608 * u) = 11 + 81 * u := by
  rw [show iter 9 (596 + 4608 * u) = iter 8 (T (596 + 4608 * u)) from rfl]
  have h0 : 596 + 4608 * u = 2 * (298 + 2304 * u) := by omega
  rw [h0, step_even]
  rw [show iter 8 (298 + 2304 * u) = iter 7 (T (298 + 2304 * u)) from rfl]
  have h1 : 298 + 2304 * u = 2 * (149 + 1152 * u) := by omega
  rw [h1, step_even]
  rw [show iter 7 (149 + 1152 * u) = iter 6 (T (149 + 1152 * u)) from rfl]
  have h2 : 149 + 1152 * u = 2 * (74 + 576 * u) + 1 := by omega
  rw [h2, step_odd]
  have e2 : 3 * (74 + 576 * u) + 2 = 224 + 1728 * u := by omega
  rw [e2]
  rw [show iter 6 (224 + 1728 * u) = iter 5 (T (224 + 1728 * u)) from rfl]
  have h3 : 224 + 1728 * u = 2 * (112 + 864 * u) := by omega
  rw [h3, step_even]
  rw [show iter 5 (112 + 864 * u) = iter 4 (T (112 + 864 * u)) from rfl]
  have h4 : 112 + 864 * u = 2 * (56 + 432 * u) := by omega
  rw [h4, step_even]
  rw [show iter 4 (56 + 432 * u) = iter 3 (T (56 + 432 * u)) from rfl]
  have h5 : 56 + 432 * u = 2 * (28 + 216 * u) := by omega
  rw [h5, step_even]
  rw [show iter 3 (28 + 216 * u) = iter 2 (T (28 + 216 * u)) from rfl]
  have h6 : 28 + 216 * u = 2 * (14 + 108 * u) := by omega
  rw [h6, step_even]
  rw [show iter 2 (14 + 108 * u) = iter 1 (T (14 + 108 * u)) from rfl]
  have h7 : 14 + 108 * u = 2 * (7 + 54 * u) := by omega
  rw [h7, step_even]
  rw [show iter 1 (7 + 54 * u) = iter 0 (T (7 + 54 * u)) from rfl]
  have h8 : 7 + 54 * u = 2 * (3 + 27 * u) + 1 := by omega
  rw [h8, step_odd]
  have e8 : 3 * (3 + 27 * u) + 2 = 11 + 81 * u := by omega
  rw [e8]
  rfl

theorem exit3_lower (u : Nat) : iter 9 (439 + 512 * u) = 209 + 243 * u := by
  rw [show iter 9 (439 + 512 * u) = iter 8 (T (439 + 512 * u)) from rfl]
  have h0 : 439 + 512 * u = 2 * (219 + 256 * u) + 1 := by omega
  rw [h0, step_odd]
  have e0 : 3 * (219 + 256 * u) + 2 = 659 + 768 * u := by omega
  rw [e0]
  rw [show iter 8 (659 + 768 * u) = iter 7 (T (659 + 768 * u)) from rfl]
  have h1 : 659 + 768 * u = 2 * (329 + 384 * u) + 1 := by omega
  rw [h1, step_odd]
  have e1 : 3 * (329 + 384 * u) + 2 = 989 + 1152 * u := by omega
  rw [e1]
  rw [show iter 7 (989 + 1152 * u) = iter 6 (T (989 + 1152 * u)) from rfl]
  have h2 : 989 + 1152 * u = 2 * (494 + 576 * u) + 1 := by omega
  rw [h2, step_odd]
  have e2 : 3 * (494 + 576 * u) + 2 = 1484 + 1728 * u := by omega
  rw [e2]
  rw [show iter 6 (1484 + 1728 * u) = iter 5 (T (1484 + 1728 * u)) from rfl]
  have h3 : 1484 + 1728 * u = 2 * (742 + 864 * u) := by omega
  rw [h3, step_even]
  rw [show iter 5 (742 + 864 * u) = iter 4 (T (742 + 864 * u)) from rfl]
  have h4 : 742 + 864 * u = 2 * (371 + 432 * u) := by omega
  rw [h4, step_even]
  rw [show iter 4 (371 + 432 * u) = iter 3 (T (371 + 432 * u)) from rfl]
  have h5 : 371 + 432 * u = 2 * (185 + 216 * u) + 1 := by omega
  rw [h5, step_odd]
  have e5 : 3 * (185 + 216 * u) + 2 = 557 + 648 * u := by omega
  rw [e5]
  rw [show iter 3 (557 + 648 * u) = iter 2 (T (557 + 648 * u)) from rfl]
  have h6 : 557 + 648 * u = 2 * (278 + 324 * u) + 1 := by omega
  rw [h6, step_odd]
  have e6 : 3 * (278 + 324 * u) + 2 = 836 + 972 * u := by omega
  rw [e6]
  rw [show iter 2 (836 + 972 * u) = iter 1 (T (836 + 972 * u)) from rfl]
  have h7 : 836 + 972 * u = 2 * (418 + 486 * u) := by omega
  rw [h7, step_even]
  rw [show iter 1 (418 + 486 * u) = iter 0 (T (418 + 486 * u)) from rfl]
  have h8 : 418 + 486 * u = 2 * (209 + 243 * u) := by omega
  rw [h8, step_even]
  rfl

theorem exit3_upper (u : Nat) : iter 9 (3944 + 4608 * u) = 209 + 243 * u := by
  rw [show iter 9 (3944 + 4608 * u) = iter 8 (T (3944 + 4608 * u)) from rfl]
  have h0 : 3944 + 4608 * u = 2 * (1972 + 2304 * u) := by omega
  rw [h0, step_even]
  rw [show iter 8 (1972 + 2304 * u) = iter 7 (T (1972 + 2304 * u)) from rfl]
  have h1 : 1972 + 2304 * u = 2 * (986 + 1152 * u) := by omega
  rw [h1, step_even]
  rw [show iter 7 (986 + 1152 * u) = iter 6 (T (986 + 1152 * u)) from rfl]
  have h2 : 986 + 1152 * u = 2 * (493 + 576 * u) := by omega
  rw [h2, step_even]
  rw [show iter 6 (493 + 576 * u) = iter 5 (T (493 + 576 * u)) from rfl]
  have h3 : 493 + 576 * u = 2 * (246 + 288 * u) + 1 := by omega
  rw [h3, step_odd]
  have e3 : 3 * (246 + 288 * u) + 2 = 740 + 864 * u := by omega
  rw [e3]
  rw [show iter 5 (740 + 864 * u) = iter 4 (T (740 + 864 * u)) from rfl]
  have h4 : 740 + 864 * u = 2 * (370 + 432 * u) := by omega
  rw [h4, step_even]
  rw [show iter 4 (370 + 432 * u) = iter 3 (T (370 + 432 * u)) from rfl]
  have h5 : 370 + 432 * u = 2 * (185 + 216 * u) := by omega
  rw [h5, step_even]
  rw [show iter 3 (185 + 216 * u) = iter 2 (T (185 + 216 * u)) from rfl]
  have h6 : 185 + 216 * u = 2 * (92 + 108 * u) + 1 := by omega
  rw [h6, step_odd]
  have e6 : 3 * (92 + 108 * u) + 2 = 278 + 324 * u := by omega
  rw [e6]
  rw [show iter 2 (278 + 324 * u) = iter 1 (T (278 + 324 * u)) from rfl]
  have h7 : 278 + 324 * u = 2 * (139 + 162 * u) := by omega
  rw [h7, step_even]
  rw [show iter 1 (139 + 162 * u) = iter 0 (T (139 + 162 * u)) from rfl]
  have h8 : 139 + 162 * u = 2 * (69 + 81 * u) + 1 := by omega
  rw [h8, step_odd]
  have e8 : 3 * (69 + 81 * u) + 2 = 209 + 243 * u := by omega
  rw [e8]
  rfl
/-- First return, pair form: `x = 1 + 4u` restores `(x', 9x' - 7)`
with `x' = 1 + 3u` after 2 steps. -/
theorem return1_pair (u : Nat) :
    iter 2 (1 + 4 * u) = 1 + 3 * u ∧
    iter 2 (9 * (1 + 4 * u) - 7) = 9 * (1 + 3 * u) - 7 := by
  constructor
  · exact return1_lower u
  · have h : 9 * (1 + 4 * u) - 7 = 2 + 36 * u := by omega
    have h' : 9 * (1 + 3 * u) - 7 = 2 + 27 * u := by omega
    rw [h, h']
    exact return1_upper u

/-- Second return, pair form: `x = 4 + 8u` restores `(x', 9x' - 7)`
with `x' = 2 + 3u` after 3 steps. -/
theorem return2_pair (u : Nat) :
    iter 3 (4 + 8 * u) = 2 + 3 * u ∧
    iter 3 (9 * (4 + 8 * u) - 7) = 9 * (2 + 3 * u) - 7 := by
  constructor
  · exact return2_lower u
  · have h : 9 * (4 + 8 * u) - 7 = 29 + 72 * u := by omega
    have h' : 9 * (2 + 3 * u) - 7 = 11 + 27 * u := by omega
    rw [h, h']
    exact return2_upper u

/-- Exit 1: both arms from `x = 119 + 256u` meet at `38 + 81u`
after 8 steps. -/
theorem exit1_meet (u : Nat) :
    iter 8 (119 + 256 * u) = iter 8 (9 * (119 + 256 * u) - 7) := by
  have h : 9 * (119 + 256 * u) - 7 = 1064 + 2304 * u := by omega
  rw [h, exit1_lower u, exit1_upper u]

/-- Exit 2: both arms from `x = 67 + 512u` meet at `11 + 81u`
after 9 steps. -/
theorem exit2_meet (u : Nat) :
    iter 9 (67 + 512 * u) = iter 9 (9 * (67 + 512 * u) - 7) := by
  have h : 9 * (67 + 512 * u) - 7 = 596 + 4608 * u := by omega
  rw [h, exit2_lower u, exit2_upper u]

/-- Exit 3: both arms from `x = 439 + 512u` meet at `209 + 243u`
after 9 steps. -/
theorem exit3_meet (u : Nat) :
    iter 9 (439 + 512 * u) = iter 9 (9 * (439 + 512 * u) - 7) := by
  have h : 9 * (439 + 512 * u) - 7 = 3944 + 4608 * u := by omega
  rw [h, exit3_lower u, exit3_upper u]

/-- A finite return word followed by an exit, as a relation between
the starting pair parameter `x`, the total extra clock `k`, and the
meeting value `y`: both arms reach `y` after `k` steps. -/
inductive WordExit : Nat → Nat → Nat → Prop
  | exit1 (u : Nat) : WordExit (119 + 256 * u) 8 (38 + 81 * u)
  | exit2 (u : Nat) : WordExit (67 + 512 * u) 9 (11 + 81 * u)
  | exit3 (u : Nat) : WordExit (439 + 512 * u) 9 (209 + 243 * u)
  | return1 (u k y : Nat) (h : WordExit (1 + 3 * u) k y) :
      WordExit (1 + 4 * u) (2 + k) y
  | return2 (u k y : Nat) (h : WordExit (2 + 3 * u) k y) :
      WordExit (4 + 8 * u) (3 + k) y

/-- Every return word followed by an exit makes the two arms meet. -/
theorem wordExit_meet {x k y : Nat} (h : WordExit x k y) :
    iter k x = y ∧ iter k (9 * x - 7) = y := by
  induction h with
  | exit1 u =>
      constructor
      · exact exit1_lower u
      · have hh : 9 * (119 + 256 * u) - 7 = 1064 + 2304 * u := by omega
        rw [hh]
        exact exit1_upper u
  | exit2 u =>
      constructor
      · exact exit2_lower u
      · have hh : 9 * (67 + 512 * u) - 7 = 596 + 4608 * u := by omega
        rw [hh]
        exact exit2_upper u
  | exit3 u =>
      constructor
      · exact exit3_lower u
      · have hh : 9 * (439 + 512 * u) - 7 = 3944 + 4608 * u := by omega
        rw [hh]
        exact exit3_upper u
  | return1 u k y _ ih =>
      obtain ⟨h1, h2⟩ := ih
      obtain ⟨r1, r2⟩ := return1_pair u
      constructor
      · rw [iter_add, r1]
        exact h1
      · rw [iter_add, r2]
        exact h2
  | return2 u k y _ ih =>
      obtain ⟨h1, h2⟩ := ih
      obtain ⟨r1, r2⟩ := return2_pair u
      constructor
      · rw [iter_add, r1]
        exact h1
      · rw [iter_add, r2]
        exact h2

/-- Comparison consumer: if the raw arms at clock 141 are
`(x, 9x - 7)`, a return word plus exit from `x` gives
`P B ↔ P (9B - 1)` for every shortcut-invariant `P`.  The raw-arm
identification at actual depth-91 buyers is an explicit hypothesis. -/
theorem q_of_word_exit {P : Nat → Prop} {B x k y : Nat}
    (hP : ∀ n, P n ↔ P (T n))
    (hlo : iter 141 B = x)
    (hhi : iter 141 (9 * B - 1) = 9 * x - 7)
    (h : WordExit x k y) :
    P B ↔ P (9 * B - 1) := by
  have hinv : ∀ (j n : Nat), P n ↔ P (iter j n) := by
    intro j
    induction j with
    | zero => intro n; exact Iff.rfl
    | succ j ih =>
        intro n
        show P n ↔ P (iter j (T n))
        exact (hP n).trans (ih (T n))
  obtain ⟨m1, m2⟩ := wordExit_meet h
  have e1 : iter (141 + k) B = y := by rw [iter_add, hlo]; exact m1
  have e2 : iter (141 + k) (9 * B - 1) = y := by
    rw [iter_add, hhi]; exact m2
  exact (hinv (141 + k) B).trans (by rw [e1, ← e2]; exact (hinv (141 + k) (9 * B - 1)).symm)

/-- The five starting residue classes are pairwise disjoint modulo
512 (return classes lifted to modulus 512). -/
theorem starting_classes_disjoint :
    ∀ x < 512, ¬ ((x % 4 = 1 ∨ x % 8 = 4) ∧
      (x % 256 = 119 ∨ x % 512 = 67 ∨ x % 512 = 439)) ∧
    ¬ (x % 256 = 119 ∧ (x % 512 = 67 ∨ x % 512 = 439)) ∧
    ¬ (x % 512 = 67 ∧ x % 512 = 439) := by
  decide +kernel

/-- Density arithmetic of `n-fdc48f9bb1` in cross-multiplied form:
return mass `3/8`, exit mass `1/128`, union `1/80`, i.e.
`(1/128) * 80 = 1 - 3/8` scaled by `128 * 8`. -/
theorem density_arithmetic :
    1 * 80 * 8 = 128 * (8 - 3) ∧ 4 * 2 + 8 = 16 ∧ 256 * 2 = 512 := by
  decide

end Depth91ReturnWords
