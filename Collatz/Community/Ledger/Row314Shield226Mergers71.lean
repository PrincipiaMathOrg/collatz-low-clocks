import Mathlib.Tactic.Ring

/- 71 equal-clock retained Shield226 progressions
   (part lean-671806cd1a19, triage classification n-0b16f3c3b0,
   records kelvinleung n-8d6e9da852).

   B(w) = 595624135474 + 940369969152*w, stride = 2^16 * 3^15.
   Each of the 71 rows (d, r, k, e, s) has k = d + 16 and, for
   every z, with w = r + 2^d * z, both shortcut arms meet at the
   same clock: iter k (B w) = e + s*z = iter k (9*B w - 1).
   The 71 classes are pairwise disjoint and cover exactly 300
   residues mod 4096.

   Standalone affine arithmetic only.  The consumer conclusions
   OriginalPaidRayResidual.Merged / Row314CommonRank.Paid /
   exclusion from Row314FloorPrimePromotion.Remaining at landed
   definitions are NOT proved here; `merged_consumer` takes that
   consumer as an explicit hypothesis.  This is a finite union of
   progressions (300/4096 of w); it does not discharge either
   callback or prove Collatz. -/
namespace Row314Shield226Mergers71

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat -> Nat -> Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def oddCount : Nat -> Nat -> Nat
  | 0, _ => 0
  | n + 1, x => x % 2 + oddCount n (T x)

def B (w : Nat) : Nat := 595624135474 + 940369969152 * w

theorem stride_factor : 940369969152 = 2 ^ 16 * 3 ^ 15 := by decide

/-- Parent parametrization: t = 95159 + 177147*(40 + 64*w),
    B(w) = 36658 + 82944*t. -/
theorem B_parent (w : Nat) :
    B w = 36658 + 82944 * (95159 + 177147 * (40 + 64 * w)) := by
  unfold B; ring

theorem T_add_pow_succ (k x t : Nat) :
    T (x + 2 ^ (k + 1) * t) =
      T x + 2 ^ k * (if x % 2 = 0 then t else 3 * t) := by
  have hpar : (x + 2 ^ (k + 1) * t) % 2 = x % 2 := by
    have h : 2 ^ (k + 1) * t = 2 * (2 ^ k * t) := by
      rw [pow_succ]; ring
    omega
  unfold T
  rw [hpar]
  by_cases hx : x % 2 = 0 <;> simp only [hx, ite_true, ite_false] <;>
    · have h2 : 2 ^ (k + 1) * t = 2 * (2 ^ k * t) := by
        rw [pow_succ]; ring
      have h3 : 2 ^ k * (3 * t) = 3 * (2 ^ k * t) := by ring
      omega

/-- Affine iterate lemma: shifting the input by 2^n * t shifts the
    output by 3 ^ oddCount n x * t, parity pattern unchanged. -/
theorem iter_add_pow (n x t : Nat) :
    iter n (x + 2 ^ n * t) = iter n x + 3 ^ oddCount n x * t /\
    oddCount n (x + 2 ^ n * t) = oddCount n x := by
  induction n generalizing x t with
  | zero => exact ⟨by simp [iter, oddCount], rfl⟩
  | succ n ih =>
    have hstep := T_add_pow_succ n x t
    have hpar : (x + 2 ^ (n + 1) * t) % 2 = x % 2 := by
      have h : 2 ^ (n + 1) * t = 2 * (2 ^ n * t) := by
        rw [pow_succ]; ring
      omega
    by_cases hx : x % 2 = 0
    · have h1 : T (x + 2 ^ (n + 1) * t) = T x + 2 ^ n * t := by
        rw [hstep]; simp [hx]
      obtain ⟨hiter, hoc⟩ := ih (x := T x) (t := t)
      constructor
      · show iter n (T (x + 2 ^ (n + 1) * t)) =
          iter n (T x) + 3 ^ oddCount (n + 1) x * t
        rw [h1, hiter]
        have hocx : oddCount (n + 1) x = oddCount n (T x) := by
          show x % 2 + oddCount n (T x) = _; rw [hx]; simp
        rw [hocx]
      · show (x + 2 ^ (n + 1) * t) % 2 +
            oddCount n (T (x + 2 ^ (n + 1) * t)) =
          x % 2 + oddCount n (T x)
        rw [hpar, h1, hoc]
    · have hx1 : x % 2 = 1 := by omega
      have h1 : T (x + 2 ^ (n + 1) * t) = T x + 2 ^ n * (3 * t) := by
        rw [hstep]; simp [hx]
      obtain ⟨hiter, hoc⟩ := ih (x := T x) (t := 3 * t)
      constructor
      · show iter n (T (x + 2 ^ (n + 1) * t)) =
          iter n (T x) + 3 ^ oddCount (n + 1) x * t
        rw [h1, hiter]
        have hocx : oddCount (n + 1) x = oddCount n (T x) + 1 := by
          show x % 2 + oddCount n (T x) = _; rw [hx1]; omega
        rw [hocx, pow_succ]
        ring
      · show (x + 2 ^ (n + 1) * t) % 2 +
            oddCount n (T (x + 2 ^ (n + 1) * t)) =
          x % 2 + oddCount n (T x)
        rw [hpar, h1, hoc]

/-- Generic row contact: if the base arms meet at e with odd counts
    o1, o2 and s = 3^(15+o1) = 9*3^(15+o2), the whole class
    w = r + 2^d * z (k = d + 16) meets at e + s*z. -/
theorem row_contact (d r e s o1 o2 : Nat)
    (hbase1 : iter (d + 16) (B r) = e)
    (hbase2 : iter (d + 16) (9 * B r - 1) = e)
    (hoc1 : oddCount (d + 16) (B r) = o1)
    (hoc2 : oddCount (d + 16) (9 * B r - 1) = o2)
    (hs1 : s = 3 ^ (15 + o1)) (hs2 : s = 9 * 3 ^ (15 + o2)) (z : Nat) :
    iter (d + 16) (B (r + 2 ^ d * z)) = e + s * z /\
    iter (d + 16) (9 * B (r + 2 ^ d * z) - 1) = e + s * z := by
  have hB : B (r + 2 ^ d * z) = B r + 2 ^ (d + 16) * (3 ^ 15 * z) := by
    unfold B; ring
  have hshift : 2 ^ (d + 16) * (9 * 3 ^ 15 * z) =
      9 * (2 ^ (d + 16) * (3 ^ 15 * z)) := by ring
  have hU : 9 * B (r + 2 ^ d * z) - 1 =
      (9 * B r - 1) + 2 ^ (d + 16) * (9 * 3 ^ 15 * z) := by
    have hBr : 1 <= B r := by unfold B; omega
    rw [hB]; omega
  constructor
  · rw [hB, (iter_add_pow (d + 16) (B r) (3 ^ 15 * z)).1, hbase1, hoc1, hs1]
    ring
  · rw [hU, (iter_add_pow (d + 16) (9 * B r - 1) (9 * 3 ^ 15 * z)).1,
      hbase2, hoc2, hs2]
    ring

/-- Equal-clock merger predicate (standalone form). -/
def MergedAt (w : Nat) : Prop :=
  exists k, iter k (B w) = iter k (9 * B w - 1)


theorem row0 (z : Nat) :
    iter 28 (B (736 + 2 ^ 12 * z)) = 4114211244212 + 22876792454961 * z /\
    iter 28 (9 * B (736 + 2 ^ 12 * z) - 1) = 4114211244212 + 22876792454961 * z :=
  row_contact 12 736 4114211244212 22876792454961 13 11 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row1 (z : Nat) :
    iter 28 (B (3408 + 2 ^ 12 * z)) = 19037743822253 + 22876792454961 * z /\
    iter 28 (9 * B (3408 + 2 ^ 12 * z) - 1) = 19037743822253 + 22876792454961 * z :=
  row_contact 12 3408 19037743822253 22876792454961 13 11 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row2 (z : Nat) :
    iter 28 (B (1456 + 2 ^ 12 * z)) = 8135522417936 + 22876792454961 * z /\
    iter 28 (9 * B (1456 + 2 ^ 12 * z) - 1) = 8135522417936 + 22876792454961 * z :=
  row_contact 12 1456 8135522417936 22876792454961 13 11 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row3 (z : Nat) :
    iter 27 (B (1968 + 2 ^ 11 * z)) = 7330080983204 + 7625597484987 * z /\
    iter 27 (9 * B (1968 + 2 ^ 11 * z) - 1) = 7330080983204 + 7625597484987 * z :=
  row_contact 11 1968 7330080983204 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row4 (z : Nat) :
    iter 28 (B (112 + 2 ^ 12 * z)) = 1887224680955 + 68630377364883 * z /\
    iter 28 (9 * B (112 + 2 ^ 12 * z) - 1) = 1887224680955 + 68630377364883 * z :=
  row_contact 12 112 1887224680955 68630377364883 14 12 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row5 (z : Nat) :
    iter 27 (B (1648 + 2 ^ 11 * z)) = 18415744128524 + 22876792454961 * z /\
    iter 27 (9 * B (1648 + 2 ^ 11 * z) - 1) = 18415744128524 + 22876792454961 * z :=
  row_contact 11 1648 18415744128524 22876792454961 13 11 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row6 (z : Nat) :
    iter 26 (B (880 + 2 ^ 10 * z)) = 6557964638609 + 7625597484987 * z /\
    iter 26 (9 * B (880 + 2 ^ 10 * z) - 1) = 6557964638609 + 7625597484987 * z :=
  row_contact 10 880 6557964638609 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row7 (z : Nat) :
    iter 25 (B (240 + 2 ^ 9 * z)) = 1194644140328 + 2541865828329 * z /\
    iter 25 (9 * B (240 + 2 ^ 9 * z) - 1) = 1194644140328 + 2541865828329 * z :=
  row_contact 9 240 1194644140328 2541865828329 11 9 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row8 (z : Nat) :
    iter 28 (B (3880 + 2 ^ 12 * z)) = 7224645567602 + 7625597484987 * z /\
    iter 28 (9 * B (3880 + 2 ^ 12 * z) - 1) = 7224645567602 + 7625597484987 * z :=
  row_contact 12 3880 7224645567602 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row9 (z : Nat) :
    iter 28 (B (324 + 2 ^ 12 * z)) = 604375876046 + 7625597484987 * z /\
    iter 28 (9 * B (324 + 2 ^ 12 * z) - 1) = 604375876046 + 7625597484987 * z :=
  row_contact 12 324 604375876046 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row10 (z : Nat) :
    iter 27 (B (196 + 2 ^ 11 * z)) = 732151909280 + 7625597484987 * z /\
    iter 27 (9 * B (196 + 2 ^ 11 * z) - 1) = 732151909280 + 7625597484987 * z :=
  row_contact 11 196 732151909280 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row11 (z : Nat) :
    iter 28 (B (3780 + 2 ^ 12 * z)) = 21115421262011 + 22876792454961 * z /\
    iter 28 (9 * B (3780 + 2 ^ 12 * z) - 1) = 21115421262011 + 22876792454961 * z :=
  row_contact 12 3780 21115421262011 22876792454961 13 11 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row12 (z : Nat) :
    iter 26 (B (964 + 2 ^ 10 * z)) = 2394500644100 + 2541865828329 * z /\
    iter 26 (9 * B (964 + 2 ^ 10 * z) - 1) = 2394500644100 + 2541865828329 * z :=
  row_contact 10 964 2394500644100 2541865828329 11 9 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row13 (z : Nat) :
    iter 28 (B (676 + 2 ^ 12 * z)) = 1259700659912 + 7625597484987 * z /\
    iter 28 (9 * B (676 + 2 ^ 12 * z) - 1) = 1259700659912 + 7625597484987 * z :=
  row_contact 12 676 1259700659912 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row14 (z : Nat) :
    iter 27 (B (1076 + 2 ^ 11 * z)) = 4008775828610 + 7625597484987 * z /\
    iter 27 (9 * B (1076 + 2 ^ 11 * z) - 1) = 4008775828610 + 7625597484987 * z :=
  row_contact 11 1076 4008775828610 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row15 (z : Nat) :
    iter 28 (B (564 + 2 ^ 12 * z)) = 3153564686045 + 22876792454961 * z /\
    iter 28 (9 * B (564 + 2 ^ 12 * z) - 1) = 3153564686045 + 22876792454961 * z :=
  row_contact 12 564 3153564686045 22876792454961 13 11 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row16 (z : Nat) :
    iter 27 (B (364 + 2 ^ 11 * z)) = 452563067657 + 2541865828329 * z /\
    iter 27 (9 * B (364 + 2 ^ 11 * z) - 1) = 452563067657 + 2541865828329 * z :=
  row_contact 11 364 452563067657 2541865828329 11 9 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row17 (z : Nat) :
    iter 28 (B (876 + 2 ^ 12 * z)) = 1632044287109 + 7625597484987 * z /\
    iter 28 (9 * B (876 + 2 ^ 12 * z) - 1) = 1632044287109 + 7625597484987 * z :=
  row_contact 12 876 1632044287109 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row18 (z : Nat) :
    iter 24 (B (156 + 2 ^ 8 * z)) = 518412851912 + 847288609443 * z /\
    iter 24 (9 * B (156 + 2 ^ 8 * z) - 1) = 518412851912 + 847288609443 * z :=
  row_contact 8 156 518412851912 847288609443 10 8 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row19 (z : Nat) :
    iter 25 (B (92 + 2 ^ 9 * z)) = 459886049327 + 2541865828329 * z /\
    iter 25 (9 * B (92 + 2 ^ 9 * z) - 1) = 459886049327 + 2541865828329 * z :=
  row_contact 9 92 459886049327 2541865828329 11 9 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row20 (z : Nat) :
    iter 26 (B (220 + 2 ^ 10 * z)) = 1643028759614 + 7625597484987 * z /\
    iter 26 (9 * B (220 + 2 ^ 10 * z) - 1) = 1643028759614 + 7625597484987 * z :=
  row_contact 10 220 1643028759614 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row21 (z : Nat) :
    iter 28 (B (476 + 2 ^ 12 * z)) = 7986213294437 + 68630377364883 * z /\
    iter 28 (9 * B (476 + 2 ^ 12 * z) - 1) = 7986213294437 + 68630377364883 * z :=
  row_contact 12 476 7986213294437 68630377364883 14 12 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row22 (z : Nat) :
    iter 27 (B (2012 + 2 ^ 11 * z)) = 22481736537512 + 22876792454961 * z /\
    iter 27 (9 * B (2012 + 2 ^ 11 * z) - 1) = 22481736537512 + 22876792454961 * z :=
  row_contact 11 2012 22481736537512 22876792454961 13 11 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row23 (z : Nat) :
    iter 28 (B (2108 + 2 ^ 12 * z)) = 3925681030640 + 7625597484987 * z /\
    iter 28 (9 * B (2108 + 2 ^ 12 * z) - 1) = 3925681030640 + 7625597484987 * z :=
  row_contact 12 2108 3925681030640 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row24 (z : Nat) :
    iter 26 (B (700 + 2 ^ 10 * z)) = 1739175860234 + 2541865828329 * z /\
    iter 26 (9 * B (700 + 2 ^ 10 * z) - 1) = 1739175860234 + 2541865828329 * z :=
  row_contact 10 700 1739175860234 2541865828329 11 9 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row25 (z : Nat) :
    iter 28 (B (1468 + 2 ^ 12 * z)) = 8202544270832 + 22876792454961 * z /\
    iter 28 (9 * B (1468 + 2 ^ 12 * z) - 1) = 8202544270832 + 22876792454961 * z :=
  row_contact 12 1468 8202544270832 22876792454961 13 11 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row26 (z : Nat) :
    iter 27 (B (1980 + 2 ^ 11 * z)) = 7374762218468 + 7625597484987 * z /\
    iter 27 (9 * B (1980 + 2 ^ 11 * z) - 1) = 7374762218468 + 7625597484987 * z :=
  row_contact 11 1980 7374762218468 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row27 (z : Nat) :
    iter 28 (B (1922 + 2 ^ 12 * z)) = 1193133819116 + 2541865828329 * z /\
    iter 28 (9 * B (1922 + 2 ^ 12 * z) - 1) = 1193133819116 + 2541865828329 * z :=
  row_contact 12 1922 1193133819116 2541865828329 11 9 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row28 (z : Nat) :
    iter 28 (B (1034 + 2 ^ 12 * z)) = 1926195752594 + 7625597484987 * z /\
    iter 28 (9 * B (1034 + 2 ^ 12 * z) - 1) = 1926195752594 + 7625597484987 * z :=
  row_contact 12 1034 1926195752594 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row29 (z : Nat) :
    iter 28 (B (3370 + 2 ^ 12 * z)) = 6275169318251 + 7625597484987 * z /\
    iter 28 (9 * B (3370 + 2 ^ 12 * z) - 1) = 6275169318251 + 7625597484987 * z :=
  row_contact 12 3370 6275169318251 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row30 (z : Nat) :
    iter 27 (B (810 + 2 ^ 11 * z)) = 1006113926756 + 2541865828329 * z /\
    iter 27 (9 * B (810 + 2 ^ 11 * z) - 1) = 1006113926756 + 2541865828329 * z :=
  row_contact 11 810 1006113926756 2541865828329 11 9 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row31 (z : Nat) :
    iter 27 (B (282 + 2 ^ 11 * z)) = 350789142890 + 2541865828329 * z /\
    iter 27 (9 * B (282 + 2 ^ 11 * z) - 1) = 350789142890 + 2541865828329 * z :=
  row_contact 11 282 350789142890 2541865828329 11 9 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row32 (z : Nat) :
    iter 28 (B (2842 + 2 ^ 12 * z)) = 5292182142452 + 7625597484987 * z /\
    iter 28 (9 * B (2842 + 2 ^ 12 * z) - 1) = 5292182142452 + 7625597484987 * z :=
  row_contact 12 2842 5292182142452 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row33 (z : Nat) :
    iter 26 (B (90 + 2 ^ 10 * z)) = 224978442968 + 2541865828329 * z /\
    iter 26 (9 * B (90 + 2 ^ 10 * z) - 1) = 224978442968 + 2541865828329 * z :=
  row_contact 10 90 224978442968 2541865828329 11 9 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row34 (z : Nat) :
    iter 27 (B (1370 + 2 ^ 11 * z)) = 5103466092569 + 7625597484987 * z /\
    iter 27 (9 * B (1370 + 2 ^ 11 * z) - 1) = 5103466092569 + 7625597484987 * z :=
  row_contact 11 1370 5103466092569 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row35 (z : Nat) :
    iter 28 (B (2906 + 2 ^ 12 * z)) = 16233996309464 + 22876792454961 * z /\
    iter 28 (9 * B (2906 + 2 ^ 12 * z) - 1) = 16233996309464 + 22876792454961 * z :=
  row_contact 12 2906 16233996309464 22876792454961 13 11 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row36 (z : Nat) :
    iter 25 (B (218 + 2 ^ 9 * z)) = 361807781006 + 847288609443 * z /\
    iter 25 (9 * B (218 + 2 ^ 9 * z) - 1) = 361807781006 + 847288609443 * z :=
  row_contact 9 218 361807781006 847288609443 10 8 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row37 (z : Nat) :
    iter 28 (B (3706 + 2 ^ 12 * z)) = 2300235537314 + 2541865828329 * z /\
    iter 28 (9 * B (3706 + 2 ^ 12 * z) - 1) = 2300235537314 + 2541865828329 * z :=
  row_contact 12 3706 2300235537314 2541865828329 11 9 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row38 (z : Nat) :
    iter 28 (B (166 + 2 ^ 12 * z)) = 310224410561 + 7625597484987 * z /\
    iter 28 (9 * B (166 + 2 ^ 12 * z) - 1) = 310224410561 + 7625597484987 * z :=
  row_contact 12 166 310224410561 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row39 (z : Nat) :
    iter 27 (B (1702 + 2 ^ 11 * z)) = 2113215644954 + 2541865828329 * z /\
    iter 27 (9 * B (1702 + 2 ^ 11 * z) - 1) = 2113215644954 + 2541865828329 * z :=
  row_contact 11 1702 2113215644954 2541865828329 11 9 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row40 (z : Nat) :
    iter 26 (B (534 + 2 ^ 10 * z)) = 3981346738409 + 7625597484987 * z /\
    iter 26 (9 * B (534 + 2 ^ 10 * z) - 1) = 3981346738409 + 7625597484987 * z :=
  row_contact 10 534 3981346738409 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row41 (z : Nat) :
    iter 27 (B (1302 + 2 ^ 11 * z)) = 14550817278224 + 22876792454961 * z /\
    iter 27 (9 * B (1302 + 2 ^ 11 * z) - 1) = 14550817278224 + 22876792454961 * z :=
  row_contact 11 1302 14550817278224 22876792454961 13 11 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row42 (z : Nat) :
    iter 28 (B (3862 + 2 ^ 12 * z)) = 64720211770388 + 68630377364883 * z /\
    iter 28 (9 * B (3862 + 2 ^ 12 * z) - 1) = 64720211770388 + 68630377364883 * z :=
  row_contact 12 3862 64720211770388 68630377364883 14 12 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row43 (z : Nat) :
    iter 25 (B (406 + 2 ^ 9 * z)) = 2018764701857 + 2541865828329 * z /\
    iter 25 (9 * B (406 + 2 ^ 9 * z) - 1) = 2018764701857 + 2541865828329 * z :=
  row_contact 9 406 2018764701857 2541865828329 11 9 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row44 (z : Nat) :
    iter 24 (B (214 + 2 ^ 8 * z)) = 710376677489 + 847288609443 * z /\
    iter 24 (9 * B (214 + 2 ^ 8 * z) - 1) = 710376677489 + 847288609443 * z :=
  row_contact 8 214 710376677489 847288609443 10 8 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row45 (z : Nat) :
    iter 28 (B (1398 + 2 ^ 12 * z)) = 2603861154092 + 7625597484987 * z /\
    iter 28 (9 * B (1398 + 2 ^ 12 * z) - 1) = 2603861154092 + 7625597484987 * z :=
  row_contact 12 1398 2603861154092 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row46 (z : Nat) :
    iter 27 (B (1270 + 2 ^ 11 * z)) = 4731122465372 + 7625597484987 * z /\
    iter 27 (9 * B (1270 + 2 ^ 11 * z) - 1) = 4731122465372 + 7625597484987 * z :=
  row_contact 11 1270 4731122465372 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row47 (z : Nat) :
    iter 28 (B (758 + 2 ^ 12 * z)) = 4237084641188 + 22876792454961 * z /\
    iter 28 (9 * B (758 + 2 ^ 12 * z) - 1) = 4237084641188 + 22876792454961 * z :=
  row_contact 12 758 4237084641188 22876792454961 13 11 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row48 (z : Nat) :
    iter 26 (B (1014 + 2 ^ 10 * z)) = 2518615186499 + 2541865828329 * z /\
    iter 26 (9 * B (1014 + 2 ^ 10 * z) - 1) = 2518615186499 + 2541865828329 * z :=
  row_contact 10 1014 2518615186499 2541865828329 11 9 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row49 (z : Nat) :
    iter 23 (B (14 + 2 ^ 7 * z)) = 96864902723 + 847288609443 * z /\
    iter 23 (9 * B (14 + 2 ^ 7 * z) - 1) = 96864902723 + 847288609443 * z :=
  row_contact 7 14 96864902723 847288609443 10 8 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row50 (z : Nat) :
    iter 27 (B (1070 + 2 ^ 11 * z)) = 35877916898804 + 68630377364883 * z /\
    iter 27 (9 * B (1070 + 2 ^ 11 * z) - 1) = 35877916898804 + 68630377364883 * z :=
  row_contact 11 1070 35877916898804 68630377364883 14 12 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row51 (z : Nat) :
    iter 28 (B (558 + 2 ^ 12 * z)) = 28080483836375 + 205891132094649 * z /\
    iter 28 (9 * B (558 + 2 ^ 12 * z) - 1) = 28080483836375 + 205891132094649 * z :=
  row_contact 12 558 28080483836375 205891132094649 15 13 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row52 (z : Nat) :
    iter 26 (B (814 + 2 ^ 10 * z)) = 18199413152129 + 22876792454961 * z /\
    iter 26 (9 * B (814 + 2 ^ 10 * z) - 1) = 18199413152129 + 22876792454961 * z :=
  row_contact 10 814 18199413152129 22876792454961 13 11 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row53 (z : Nat) :
    iter 25 (B (430 + 2 ^ 9 * z)) = 6413743987679 + 7625597484987 * z /\
    iter 25 (9 * B (430 + 2 ^ 9 * z) - 1) = 6413743987679 + 7625597484987 * z :=
  row_contact 9 430 6413743987679 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row54 (z : Nat) :
    iter 24 (B (110 + 2 ^ 8 * z)) = 1098497039708 + 2541865828329 * z /\
    iter 24 (9 * B (110 + 2 ^ 8 * z) - 1) = 1098497039708 + 2541865828329 * z :=
  row_contact 8 110 1098497039708 2541865828329 11 9 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row55 (z : Nat) :
    iter 28 (B (1758 + 2 ^ 12 * z)) = 1091359894349 + 2541865828329 * z /\
    iter 28 (9 * B (1758 + 2 ^ 12 * z) - 1) = 1091359894349 + 2541865828329 * z :=
  row_contact 12 1758 1091359894349 2541865828329 11 9 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row56 (z : Nat) :
    iter 22 (B (62 + 2 ^ 6 * z)) = 276398754176 + 282429536481 * z /\
    iter 22 (9 * B (62 + 2 ^ 6 * z) - 1) = 276398754176 + 282429536481 * z :=
  row_contact 6 62 276398754176 282429536481 9 7 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row57 (z : Nat) :
    iter 28 (B (3173 + 2 ^ 12 * z)) = 5908410845462 + 7625597484987 * z /\
    iter 28 (9 * B (3173 + 2 ^ 12 * z) - 1) = 5908410845462 + 7625597484987 * z :=
  row_contact 12 3173 5908410845462 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row58 (z : Nat) :
    iter 26 (B (741 + 2 ^ 10 * z)) = 1840949785001 + 2541865828329 * z /\
    iter 26 (9 * B (741 + 2 ^ 10 * z) - 1) = 1840949785001 + 2541865828329 * z :=
  row_contact 10 741 1840949785001 2541865828329 11 9 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row59 (z : Nat) :
    iter 28 (B (2533 + 2 ^ 12 * z)) = 14150733715298 + 22876792454961 * z /\
    iter 28 (9 * B (2533 + 2 ^ 12 * z) - 1) = 14150733715298 + 22876792454961 * z :=
  row_contact 12 2533 14150733715298 22876792454961 13 11 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row60 (z : Nat) :
    iter 27 (B (997 + 2 ^ 11 * z)) = 3714624363125 + 7625597484987 * z /\
    iter 27 (9 * B (997 + 2 ^ 11 * z) - 1) = 3714624363125 + 7625597484987 * z :=
  row_contact 11 997 3714624363125 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row61 (z : Nat) :
    iter 27 (B (1165 + 2 ^ 11 * z)) = 1446720552272 + 2541865828329 * z /\
    iter 27 (9 * B (1165 + 2 ^ 11 * z) - 1) = 1446720552272 + 2541865828329 * z :=
  row_contact 11 1165 1446720552272 2541865828329 11 9 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row62 (z : Nat) :
    iter 28 (B (3725 + 2 ^ 12 * z)) = 6936079256525 + 7625597484987 * z /\
    iter 28 (9 * B (3725 + 2 ^ 12 * z) - 1) = 6936079256525 + 7625597484987 * z :=
  row_contact 12 3725 6936079256525 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row63 (z : Nat) :
    iter 28 (B (1389 + 2 ^ 12 * z)) = 2587105690868 + 7625597484987 * z /\
    iter 28 (9 * B (1389 + 2 ^ 12 * z) - 1) = 2587105690868 + 7625597484987 * z :=
  row_contact 12 1389 2587105690868 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row64 (z : Nat) :
    iter 28 (B (4061 + 2 ^ 12 * z)) = 2520538850072 + 2541865828329 * z /\
    iter 28 (9 * B (4061 + 2 ^ 12 * z) - 1) = 2520538850072 + 2541865828329 * z :=
  row_contact 12 4061 2520538850072 2541865828329 11 9 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row65 (z : Nat) :
    iter 25 (B (61 + 2 ^ 9 * z)) = 101994672251 + 847288609443 * z /\
    iter 25 (9 * B (61 + 2 ^ 9 * z) - 1) = 101994672251 + 847288609443 * z :=
  row_contact 9 61 101994672251 847288609443 10 8 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row66 (z : Nat) :
    iter 28 (B (3261 + 2 ^ 12 * z)) = 18216726124286 + 22876792454961 * z /\
    iter 28 (9 * B (3261 + 2 ^ 12 * z) - 1) = 18216726124286 + 22876792454961 * z :=
  row_contact 12 3261 18216726124286 22876792454961 13 11 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row67 (z : Nat) :
    iter 27 (B (1725 + 2 ^ 11 * z)) = 6425285969117 + 7625597484987 * z /\
    iter 27 (9 * B (1725 + 2 ^ 11 * z) - 1) = 6425285969117 + 7625597484987 * z :=
  row_contact 11 1725 6425285969117 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row68 (z : Nat) :
    iter 26 (B (445 + 2 ^ 10 * z)) = 1106191694000 + 2541865828329 * z /\
    iter 26 (9 * B (445 + 2 ^ 10 * z) - 1) = 1106191694000 + 2541865828329 * z :=
  row_contact 10 445 1106191694000 2541865828329 11 9 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row69 (z : Nat) :
    iter 28 (B (3197 + 2 ^ 12 * z)) = 5953092080726 + 7625597484987 * z /\
    iter 28 (9 * B (3197 + 2 ^ 12 * z) - 1) = 5953092080726 + 7625597484987 * z :=
  row_contact 12 3197 5953092080726 7625597484987 12 10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z

theorem row70 (z : Nat) :
    iter 27 (B (637 + 2 ^ 11 * z)) = 791395768406 + 2541865828329 * z /\
    iter 27 (9 * B (637 + 2 ^ 11 * z) - 1) = 791395768406 + 2541865828329 * z :=
  row_contact 11 637 791395768406 2541865828329 11 9 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) z


/-- Every row class is merged at its clock. -/
theorem merged_of_row (d r k e s : Nat)
    (h : forall z, iter k (B (r + 2 ^ d * z)) = e + s * z /\
      iter k (9 * B (r + 2 ^ d * z) - 1) = e + s * z) (z : Nat) :
    MergedAt (r + 2 ^ d * z) :=
  ⟨k, by rw [(h z).1, (h z).2]⟩

/-- Consumer interface: any predicate P supplied for every merged
    w (e.g. Paid at a landed rank, via Merged) holds on each row
    class.  Instantiating P at landed definitions is external. -/
theorem merged_consumer (P : Nat -> Prop)
    (hP : forall w, MergedAt w -> P w) (d r k e s : Nat)
    (h : forall z, iter k (B (r + 2 ^ d * z)) = e + s * z /\
      iter k (9 * B (r + 2 ^ d * z) - 1) = e + s * z) (z : Nat) :
    P (r + 2 ^ d * z) :=
  hP _ (merged_of_row d r k e s h z)


/-- Covered residues mod 4096, expanded from the 71 classes. -/
def covered : List Nat := [736, 3408, 1456, 1968, 4016, 112, 1648, 3696, 880, 1904, 2928, 3952, 240, 752, 1264, 1776, 2288, 2800, 3312, 3824, 3880, 324, 196, 2244, 3780, 964, 1988, 3012, 4036, 676, 1076, 3124, 564, 364, 2412, 876, 156, 412, 668, 924, 1180, 1436, 1692, 1948, 2204, 2460, 2716, 2972, 3228, 3484, 3740, 3996, 92, 604, 1116, 1628, 2140, 2652, 3164, 3676, 220, 1244, 2268, 3292, 476, 2012, 4060, 2108, 700, 1724, 2748, 3772, 1468, 1980, 4028, 1922, 1034, 3370, 810, 2858, 282, 2330, 2842, 90, 1114, 2138, 3162, 1370, 3418, 2906, 218, 730, 1242, 1754, 2266, 2778, 3290, 3802, 3706, 166, 1702, 3750, 534, 1558, 2582, 3606, 1302, 3350, 3862, 406, 918, 1430, 1942, 2454, 2966, 3478, 3990, 214, 470, 726, 982, 1238, 1494, 1750, 2006, 2262, 2518, 2774, 3030, 3286, 3542, 3798, 4054, 1398, 1270, 3318, 758, 1014, 2038, 3062, 4086, 14, 142, 270, 398, 526, 654, 782, 910, 1038, 1166, 1294, 1422, 1550, 1678, 1806, 1934, 2062, 2190, 2318, 2446, 2574, 2702, 2830, 2958, 3086, 3214, 3342, 3470, 3598, 3726, 3854, 3982, 1070, 3118, 558, 814, 1838, 2862, 3886, 430, 942, 1454, 1966, 2478, 2990, 3502, 4014, 110, 366, 622, 878, 1134, 1390, 1646, 1902, 2158, 2414, 2670, 2926, 3182, 3438, 3694, 3950, 1758, 62, 126, 190, 254, 318, 382, 446, 510, 574, 638, 702, 766, 830, 894, 958, 1022, 1086, 1150, 1214, 1278, 1342, 1406, 1470, 1534, 1598, 1662, 1726, 1790, 1854, 1918, 1982, 2046, 2110, 2174, 2238, 2302, 2366, 2430, 2494, 2558, 2622, 2686, 2750, 2814, 2878, 2942, 3006, 3070, 3134, 3198, 3262, 3326, 3390, 3454, 3518, 3582, 3646, 3710, 3774, 3838, 3902, 3966, 4030, 4094, 3173, 741, 1765, 2789, 3813, 2533, 997, 3045, 1165, 3213, 3725, 1389, 4061, 61, 573, 1085, 1597, 2109, 2621, 3133, 3645, 3261, 1725, 3773, 445, 1469, 2493, 3517, 3197, 637, 2685]

set_option maxRecDepth 16384 in
theorem covered_length : covered.length = 300 := by decide +kernel

set_option maxRecDepth 16384 in
theorem covered_nodup : covered.Nodup := by decide +kernel

set_option maxRecDepth 16384 in
theorem covered_lt (m : Nat) (hm : List.Mem m covered) : m < 4096 := by
  have h : forall m, List.Mem m covered -> m < 4096 := by decide +kernel
  exact h m hm

#print axioms row0
#print axioms row70
#print axioms covered_nodup
#print axioms merged_consumer

end Row314Shield226Mergers71
