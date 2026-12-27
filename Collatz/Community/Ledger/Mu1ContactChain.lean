/-!
# Mu=1 contact chain: `B(h)=82+288h`, `f(h)=46+162h`, `h=226 mod 512`

Standalone formalization of the explicit mu=1 contact chain
arithmetic for `B(h) = 82 + 288*h`, `f(h) = 46 + 162*h`,
`U = 9*B - 1`, on the cylinder `h = 226 + 512*r`. With
`T` the shortcut step (`x/2` if even, `(3*x+1)/2` if odd):

- `T^8 B = T^4 f = 20621 + 46656*r` (parity patterns
  `EOEOOOEE` for `B`, `EOEO` for `f`);
- `T^14 U = T^10 (9*f - 1) = 78293 + 177147*r` (patterns
  `OEOEOOEEEOOOEE` for `U`, `OEOEOEEOEO` for `9*f - 1`);
- `f < B`, `f % 9 = 1`, `f % 2304 = 2098` on the cylinder;
- gate containment: `f(10985698 + 16777216*t) =`
  `571723570 + 301989888 * (4 + 9*t)`, and
  `10985698 + 16777216*t = 226 [MOD 512]`;
- Raised avoidance at every translate (proved here by `omega`;
  the slope `82944` is divisible by `2304`, `4608`, `9216`, and
  the `9437184` congruence is unsolvable since
  `gcd(82944, 9437184) = 9216` does not divide the offset);
- under any `T`-invariant `P`, `P(B) <-> P(f)` and
  `P(9*f - 1) <-> P(9*B - 1)` on the cylinder (`q_chain`).

Uniformity is by constant parity patterns in `r` (every slope is
even at every step). Each orbit step is a separate small theorem
proved by `omega` from the explicit affine form `a + b*r`.
Iterates are written as nested applications of `T`. Goal data
from tcejvan19's task (source `n-c9e02504b9` via the part goal);
ryansandford formalized the same chain standalone with a local
PASS (`n-b50c0047b7`, never landed) and Ember H recomputed it
(`n-11eb6daa9a`); this file is an independent generated
formalization of the same statements. No row-314 callback is
discharged by this file alone.
-/

namespace CollatzConjecture.Mu1ContactChain

/-- Shortcut step: halve when even, else `(3*x+1)/2`. -/
def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- The buyer family `B(h) = 82 + 288*h`. -/
def Bh (h : Nat) : Nat := 82 + 288 * h

/-- The helper family `f(h) = 46 + 162*h`. -/
def Fh (h : Nat) : Nat := 46 + 162 * h

/-- `B` on the cylinder `h = 226 + 512*r`, as an affine form in `r`. -/
def Bm (r : Nat) : Nat := 65170 + 147456 * r

/-- `f` on the cylinder `h = 226 + 512*r`, as an affine form in `r`. -/
def Fm (r : Nat) : Nat := 36658 + 82944 * r

/-- `B (226 + 512*r) = Bm r`. -/
theorem Bh_at (r : Nat) : Bh (226 + 512 * r) = Bm r := by
  unfold Bh Bm; omega

/-- `f (226 + 512*r) = Fm r`. -/
theorem Fh_at (r : Nat) : Fh (226 + 512 * r) = Fm r := by
  unfold Fh Fm; omega

/-- `9*B(226 + 512*r) - 1` in affine form. -/
theorem Um_at (r : Nat) : 9 * Bh (226 + 512 * r) - 1 = 586529 + 1327104 * r := by
  unfold Bh; omega

/-- `9*f(226 + 512*r) - 1` in affine form. -/
theorem Nm_at (r : Nat) : 9 * Fh (226 + 512 * r) - 1 = 329921 + 746496 * r := by
  unfold Fh; omega

/-- Steps of `T^8 B` on the cylinder; pattern `EOEOOOEE`. -/
theorem sB_00 (r : Nat) :
    T (65170 + 147456 * r) = 32585 + 73728 * r := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem sB_01 (r : Nat) :
    T (32585 + 73728 * r) = 48878 + 110592 * r := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem sB_02 (r : Nat) :
    T (48878 + 110592 * r) = 24439 + 55296 * r := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem sB_03 (r : Nat) :
    T (24439 + 55296 * r) = 36659 + 82944 * r := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem sB_04 (r : Nat) :
    T (36659 + 82944 * r) = 54989 + 124416 * r := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem sB_05 (r : Nat) :
    T (54989 + 124416 * r) = 82484 + 186624 * r := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem sB_06 (r : Nat) :
    T (82484 + 186624 * r) = 41242 + 93312 * r := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem sB_07 (r : Nat) :
    T (41242 + 93312 * r) = 20621 + 46656 * r := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem cB_num (r : Nat) : T (T (T (T (T (T (T (T (65170 + 147456 * r)))))))) = 20621 + 46656 * r := by
  rw [sB_00, sB_01, sB_02, sB_03, sB_04, sB_05, sB_06, sB_07]

/-- Steps of `T^4 f` on the cylinder; pattern `EOEO`. -/
theorem sF_00 (r : Nat) :
    T (36658 + 82944 * r) = 18329 + 41472 * r := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem sF_01 (r : Nat) :
    T (18329 + 41472 * r) = 27494 + 62208 * r := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem sF_02 (r : Nat) :
    T (27494 + 62208 * r) = 13747 + 31104 * r := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem sF_03 (r : Nat) :
    T (13747 + 31104 * r) = 20621 + 46656 * r := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem cF_num (r : Nat) : T (T (T (T (36658 + 82944 * r)))) = 20621 + 46656 * r := by
  rw [sF_00, sF_01, sF_02, sF_03]

/-- Steps of `T^14 (9*B - 1)` on the cylinder; pattern `OEOEOOEEEOOOEE`. -/
theorem sU_00 (r : Nat) :
    T (586529 + 1327104 * r) = 879794 + 1990656 * r := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem sU_01 (r : Nat) :
    T (879794 + 1990656 * r) = 439897 + 995328 * r := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem sU_02 (r : Nat) :
    T (439897 + 995328 * r) = 659846 + 1492992 * r := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem sU_03 (r : Nat) :
    T (659846 + 1492992 * r) = 329923 + 746496 * r := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem sU_04 (r : Nat) :
    T (329923 + 746496 * r) = 494885 + 1119744 * r := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem sU_05 (r : Nat) :
    T (494885 + 1119744 * r) = 742328 + 1679616 * r := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem sU_06 (r : Nat) :
    T (742328 + 1679616 * r) = 371164 + 839808 * r := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem sU_07 (r : Nat) :
    T (371164 + 839808 * r) = 185582 + 419904 * r := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem sU_08 (r : Nat) :
    T (185582 + 419904 * r) = 92791 + 209952 * r := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem sU_09 (r : Nat) :
    T (92791 + 209952 * r) = 139187 + 314928 * r := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem sU_10 (r : Nat) :
    T (139187 + 314928 * r) = 208781 + 472392 * r := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem sU_11 (r : Nat) :
    T (208781 + 472392 * r) = 313172 + 708588 * r := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem sU_12 (r : Nat) :
    T (313172 + 708588 * r) = 156586 + 354294 * r := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem sU_13 (r : Nat) :
    T (156586 + 354294 * r) = 78293 + 177147 * r := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem cU_num (r : Nat) : T (T (T (T (T (T (T (T (T (T (T (T (T (T (586529 + 1327104 * r)))))))))))))) = 78293 + 177147 * r := by
  rw [sU_00, sU_01, sU_02, sU_03, sU_04, sU_05, sU_06, sU_07, sU_08, sU_09, sU_10, sU_11, sU_12, sU_13]

/-- Steps of `T^10 (9*f - 1)` on the cylinder; pattern `OEOEOEEOEO`. -/
theorem sN_00 (r : Nat) :
    T (329921 + 746496 * r) = 494882 + 1119744 * r := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem sN_01 (r : Nat) :
    T (494882 + 1119744 * r) = 247441 + 559872 * r := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem sN_02 (r : Nat) :
    T (247441 + 559872 * r) = 371162 + 839808 * r := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem sN_03 (r : Nat) :
    T (371162 + 839808 * r) = 185581 + 419904 * r := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem sN_04 (r : Nat) :
    T (185581 + 419904 * r) = 278372 + 629856 * r := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem sN_05 (r : Nat) :
    T (278372 + 629856 * r) = 139186 + 314928 * r := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem sN_06 (r : Nat) :
    T (139186 + 314928 * r) = 69593 + 157464 * r := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem sN_07 (r : Nat) :
    T (69593 + 157464 * r) = 104390 + 236196 * r := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem sN_08 (r : Nat) :
    T (104390 + 236196 * r) = 52195 + 118098 * r := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem sN_09 (r : Nat) :
    T (52195 + 118098 * r) = 78293 + 177147 * r := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem cN_num (r : Nat) : T (T (T (T (T (T (T (T (T (T (329921 + 746496 * r)))))))))) = 78293 + 177147 * r := by
  rw [sN_00, sN_01, sN_02, sN_03, sN_04, sN_05, sN_06, sN_07, sN_08, sN_09]

/-- `T^8 (B (226 + 512*r)) = 20621 + 46656*r`. -/
theorem contactB (r : Nat) : T (T (T (T (T (T (T (T (Bh (226 + 512 * r))))))))) = 20621 + 46656 * r := by
  rw [Bh_at]
  exact cB_num r

/-- `T^4 (f (226 + 512*r)) = 20621 + 46656*r`. -/
theorem contactF (r : Nat) : T (T (T (T (Fh (226 + 512 * r))))) = 20621 + 46656 * r := by
  rw [Fh_at]
  exact cF_num r

/-- `T^14 (9*B (226 + 512*r) - 1) = 78293 + 177147*r`. -/
theorem contactU (r : Nat) : T (T (T (T (T (T (T (T (T (T (T (T (T (T (9 * Bh (226 + 512 * r) - 1)))))))))))))) = 78293 + 177147 * r := by
  rw [Um_at]
  exact cU_num r

/-- `T^10 (9*f (226 + 512*r) - 1) = 78293 + 177147*r`. -/
theorem contactN (r : Nat) : T (T (T (T (T (T (T (T (T (T (9 * Fh (226 + 512 * r) - 1)))))))))) = 78293 + 177147 * r := by
  rw [Nm_at]
  exact cN_num r

/-- Lower contact as an equality of iterates: `T^8 B = T^4 f`. -/
theorem T8B_eq_T4F (r : Nat) : T (T (T (T (T (T (T (T (Bh (226 + 512 * r))))))))) = T (T (T (T (Fh (226 + 512 * r))))) :=
  (contactB r).trans (contactF r).symm

/-- Upper contact as an equality of iterates: `T^10 (9*f - 1) = T^14 (9*B - 1)`. -/
theorem T10N_eq_T14U (r : Nat) : T (T (T (T (T (T (T (T (T (T (9 * Fh (226 + 512 * r) - 1)))))))))) = T (T (T (T (T (T (T (T (T (T (T (T (T (T (9 * Bh (226 + 512 * r) - 1)))))))))))))) :=
  (contactN r).trans (contactU r).symm

/-- On the cylinder, `f < B` (for every `r`). -/
theorem fm_lt (r : Nat) : Fm r < Bm r := by unfold Fm Bm; omega

/-- On the cylinder, `f = 1 [MOD 9]`. -/
theorem f_mod9 (r : Nat) : Fm r % 9 = 1 := by unfold Fm; omega

/-- On the cylinder, `f = 2098 [MOD 2304]`. -/
theorem f_mod2304 (r : Nat) : Fm r % 2304 = 2098 := by unfold Fm; omega

/-- Raised avoidance at every translate on the cylinder: the four
residues of `f` avoid the Raised values `1522`, `370`, `2674`,
`6010930` at moduli `2304`, `4608`, `9216`, `9437184`. (The first
three hold because the residues are constant in `r`; the fourth
congruence is unsolvable since `gcd(82944, 9437184) = 9216` does
not divide `6010930 - 36658 = 5974272`.) -/
theorem raised_all (r : Nat) : Fm r % 2304 ≠ 1522 ∧ Fm r % 4608 ≠ 370 ∧
    Fm r % 9216 ≠ 2674 ∧ Fm r % 9437184 ≠ 6010930 := by
  unfold Fm
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Gate containment: on `h = 10985698 + 16777216*t`, `f(h)` lies in
the gate progression `571723570 + 301989888 * w` at `w = 4 + 9*t`. -/
theorem gate_contain (t : Nat) :
    Fh (10985698 + 16777216 * t) = 571723570 + 301989888 * (4 + 9 * t) := by
  unfold Fh; omega

/-- The deep cylinder refines the `226 [MOD 512]` cylinder. -/
theorem gate_cyl (t : Nat) : (10985698 + 16777216 * t) % 512 = 226 := by omega

/-- `T`-invariance iterated 4 times (nested form). -/
theorem inv4 {P : Nat → Prop} (hP : ∀ x : Nat, P x ↔ P (T x)) (x : Nat) :
    P x ↔ P (T (T (T (T (x))))) := by simp only [← hP]

/-- `T`-invariance iterated 8 times (nested form). -/
theorem inv8 {P : Nat → Prop} (hP : ∀ x : Nat, P x ↔ P (T x)) (x : Nat) :
    P x ↔ P (T (T (T (T (T (T (T (T (x))))))))) := by simp only [← hP]

/-- `T`-invariance iterated 10 times (nested form). -/
theorem inv10 {P : Nat → Prop} (hP : ∀ x : Nat, P x ↔ P (T x)) (x : Nat) :
    P x ↔ P (T (T (T (T (T (T (T (T (T (T (x))))))))))) := by simp only [← hP]

/-- `T`-invariance iterated 14 times (nested form). -/
theorem inv14 {P : Nat → Prop} (hP : ∀ x : Nat, P x ↔ P (T x)) (x : Nat) :
    P x ↔ P (T (T (T (T (T (T (T (T (T (T (T (T (T (T (x))))))))))))))) := by simp only [← hP]

/-- Under `T`-invariant `P`: `P(B) <-> P(f)` on the cylinder. -/
theorem q_contact {P : Nat → Prop} (hP : ∀ x : Nat, P x ↔ P (T x)) (r : Nat) :
    P (Bh (226 + 512 * r)) ↔ P (Fh (226 + 512 * r)) := by
  calc P (Bh (226 + 512 * r)) ↔ P (T (T (T (T (T (T (T (T (Bh (226 + 512 * r)))))))))) := inv8 hP _
    _ ↔ P (20621 + 46656 * r) := by rw [contactB]
    _ ↔ P (T (T (T (T (Fh (226 + 512 * r)))))) := by rw [contactF]
    _ ↔ P (Fh (226 + 512 * r)) := (inv4 hP _).symm

/-- Under `T`-invariant `P`: `P(9*f - 1) <-> P(9*B - 1)` on the cylinder. -/
theorem q_upper {P : Nat → Prop} (hP : ∀ x : Nat, P x ↔ P (T x)) (r : Nat) :
    P (9 * Fh (226 + 512 * r) - 1) ↔ P (9 * Bh (226 + 512 * r) - 1) := by
  calc P (9 * Fh (226 + 512 * r) - 1) ↔ P (T (T (T (T (T (T (T (T (T (T (9 * Fh (226 + 512 * r) - 1))))))))))) := inv10 hP _
    _ ↔ P (78293 + 177147 * r) := by rw [contactN]
    _ ↔ P (T (T (T (T (T (T (T (T (T (T (T (T (T (T (9 * Bh (226 + 512 * r) - 1))))))))))))))) := by rw [contactU]
    _ ↔ P (9 * Bh (226 + 512 * r) - 1) := (inv14 hP _).symm

/-- The full contact package on the cylinder at parameter `r`. -/
theorem mu1_contacts (r : Nat) :
    T (T (T (T (T (T (T (T (Bh (226 + 512 * r))))))))) = T (T (T (T (Fh (226 + 512 * r))))) ∧
    T (T (T (T (T (T (T (T (T (T (9 * Fh (226 + 512 * r) - 1)))))))))) = T (T (T (T (T (T (T (T (T (T (T (T (T (T (9 * Bh (226 + 512 * r) - 1)))))))))))))) ∧
    Fm r < Bm r ∧ Fm r % 9 = 1 ∧ Fm r % 2304 = 2098 ∧
    (Fm r % 2304 ≠ 1522 ∧ Fm r % 4608 ≠ 370 ∧
     Fm r % 9216 ≠ 2674 ∧ Fm r % 9437184 ≠ 6010930) :=
  ⟨T8B_eq_T4F r, T10N_eq_T14U r, fm_lt r, f_mod9 r, f_mod2304 r,
   raised_all r⟩

end CollatzConjecture.Mu1ContactChain
