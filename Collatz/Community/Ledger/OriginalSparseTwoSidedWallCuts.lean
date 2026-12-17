import Collatz.Community.Ledger.OriginalSparseWallTransfer

/-!
The earlier `OriginalSparseWallTransfer.DocumentedCut` quantifies over
offsets below the raw upper grade. This file allows either order of the
two tower grades and includes the physical shell digits modulo 2187.
-/
namespace CollatzConjecture.OriginalSparseTwoSidedWallCuts

open OriginalSparseWallTransfer (raw224 rayIndex t_class_two)
open TriplingProfile214MersenneTower (kt kt_spec)

set_option maxRecDepth 30000
set_option maxHeartbeats 1600000

/-- Physical rows enlarged by retaining all row-303 heights at least six.
The documented tables have no crossing at heights four or five. The
indices record row, physical height, raw mass, and shifted upper grade. -/
inductive RawWall : ℕ → ℕ → ℕ → ℕ → Prop where
  | row224 (r : Fin 18) (n k : ℕ)
      (physical : 2^(raw224 r).height*n=56+72*k) :
      RawWall 224 (raw224 r).height
        (3^(raw224 r).exponent*n+(raw224 r).theta) (raw224 r).gradeShift
  | row303 (h n k : ℕ) (lower : 6 ≤ h)
      (physical : 2^h*n=272+432*k) :
      RawWall 303 h (3^(h/2)*n+1) (2-h%2)
  | row314 (h n k : ℕ) (lower : 1 ≤ h)
      (physical : 2^h*n=46+162*k) :
      RawWall 314 h (3^(h/2+1+h%2)*n+1) (1+h%2)

/-- With shifted grade `g = δ+1`, the cut offset is `g+j-12`,
interpreted as an integer. The interval is `δ-11 ≤ u < δ+11`. -/
def CutAt (mass row height g : ℕ) (j : Fin 22) : Prop :=
  ∃ X, RawWall row height X g ∧ 2^12*mass ≡ 2^(g+j.val)*X [MOD 2187]

def DocumentedCut (mass : ℕ) : Prop :=
  ∃ (row height g : ℕ) (j : Fin 22), CutAt mass row height g j

private abbrev Hit (X g : ℕ) (j : Fin 22) (a : Fin 4) : Prop :=
  2^(g+j.val)*X ≡ 2^12*(2^a.val*17) [MOD 243]

private abbrev CutIndex (r g j a : ℕ) : Prop :=
  (r=1 ∧ g+j=a+16) ∨ (r=5 ∧ a≤2 ∧ g+j=a+22) ∨
    ((r=10 ∨ r=15) ∧ a=0 ∧ g+j=22)

private theorem reduce_mass {n e theta keep level : ℕ} (bound : level ≤ e+keep) :
    3^e*(n%3^keep)+theta ≡ 3^e*n+theta [MOD 3^level] := by
  have div : 3^level∣3^e*3^keep := by
    rw [←pow_add]
    exact Nat.pow_dvd_pow 3 bound
  exact (((Nat.mod_modEq n (3^keep)).mul_left' (3^e)).of_dvd div).add_right theta

private theorem reduce_shell {h n keep x s k : ℕ} (physical : 2^h*n=x+s*k)
    (div : 3^keep∣s) : (2^h*(n%3^keep))%(3^keep)=x%(3^keep) := by
  have congr := (Nat.mod_modEq n (3^keep)).mul_left (2^h)
  rw [physical] at congr
  change (2^h*(n%3^keep))%(3^keep)=(x+s*k)%(3^keep) at congr
  have zero := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd div k)
  rw [Nat.add_mod,zero,add_zero,Nat.mod_mod] at congr
  exact congr

private theorem move_hit {X Y g : ℕ} {j : Fin 22} {a : Fin 4}
    (same : X ≡ Y [MOD 243]) (hit : Hit Y g j a) : Hit X g j a :=
  (same.mul_left (2^(g+j.val))).trans hit

private theorem check224 : ∀ (r : Fin 18) (n : Fin 9) (j : Fin 22) (a : Fin 4),
    (2^(raw224 r).height*n.val)%9=56%9 →
    Hit (3^(raw224 r).exponent*n.val+(raw224 r).theta) (raw224 r).gradeShift j a →
    CutIndex r.val (raw224 r).gradeShift j.val a.val := by
  decide +kernel

private theorem check303 : ∀ (h : Fin 10) (n : Fin 27) (j : Fin 22) (a : Fin 4),
    6 ≤ h.val → (2^h.val*n.val)%27=272%27 →
    ¬ Hit (3^(h.val/2)*n.val+1) (2-h.val%2) j a := by
  decide +kernel

private theorem check314 : ∀ (h : Fin 7) (n : Fin 81) (j : Fin 22) (a : Fin 4),
    1 ≤ h.val → (2^h.val*n.val)%81=46%81 →
    ¬ Hit (3^(h.val/2+1+h.val%2)*n.val+1) (1+h.val%2) j a := by
  decide +kernel

private theorem check_one : ∀ (j : Fin 22) (a : Fin 4),
    ¬ Hit 1 1 j a ∧ ¬ Hit 1 2 j a := by
  decide +kernel

private theorem reject_divisible {e n g : ℕ} {j : Fin 22} {a : Fin 4}
    (large : 5 ≤ e) (grades : g=1 ∨ g=2) : ¬ Hit (3^e*n+1) g j a := by
  intro hit
  have div : 243∣3^e*n := Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 large) _
  have atOne := move_hit (div.zero_modEq_nat.add_right 1) hit
  rcases grades with rfl|rfl
  · exact (check_one j a).1 atOne
  · exact (check_one j a).2 atOne

private theorem scale_mass {X g j a s t : ℕ} (offset : g+j=a+s+12)
    (hit : 2^12*(2^a*t) ≡ 2^(g+j)*X [MOD 2187]) :
    t ≡ 2^s*X [MOD 2187] := by
  rw [show g+j=(12+a)+s by omega, pow_add 2 (12+a) s,
    show (2:ℕ)^12*(2^a*t)=2^(12+a)*t by rw [pow_add]; ring,
    mul_assoc] at hit
  exact Nat.ModEq.cancel_left_of_coprime
    ((by decide : Nat.Coprime 2187 2).pow_right _) hit

private theorem class_four {n k : ℕ} (physical : 2^4*n=56+72*k) :
    2^4*(3^5*n+77) ≡ 1718 [MOD 2187] := by
  have residue := reduce_shell (keep:=2) physical (by decide)
  change (16*(n%9))%9=2 at residue
  have nr : n%9=8 := by omega
  have shell := reduce_mass (n:=n) (e:=5) (theta:=77) (keep:=2) (level:=7) (by decide)
  change 3^5*(n%9)+77 ≡ 3^5*n+77 [MOD 2187] at shell
  rw [nr] at shell
  have fixed : 2^4*(3^5*8+77) ≡ 1718 [MOD 2187] := by decide
  exact (shell.symm.mul_left (2^4)).trans fixed

private theorem class_eight {n k : ℕ} (physical : 2^8*n=56+72*k) :
    2^10*(3^5*n+5) ≡ 503 [MOD 2187] := by
  have residue := reduce_shell (keep:=2) physical (by decide)
  change (256*(n%9))%9=2 at residue
  have nr : n%9=5 := by omega
  have shell := reduce_mass (n:=n) (e:=5) (theta:=5) (keep:=2) (level:=7) (by decide)
  change 3^5*(n%9)+5 ≡ 3^5*n+5 [MOD 2187] at shell
  rw [nr] at shell
  have fixed : 2^10*(3^5*5+5) ≡ 503 [MOD 2187] := by decide
  exact (shell.symm.mul_left (2^10)).trans fixed

private theorem class_deep {n e : ℕ} (depth : 7 ≤ e) :
    2^10*(3^e*n+5) ≡ 746 [MOD 2187] := by
  have div : 2187∣3^e*n := Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 depth) _
  have fixed : 2^10*5 ≡ 746 [MOD 2187] := by decide
  exact ((div.zero_modEq_nat.add_right 5).symm.mul_left (2^10)).trans fixed

private theorem exact_residue {t r : ℕ} (bound : r<2187)
    (h : t ≡ r [MOD 2187]) : t%2187=r := by
  change t%2187=r%2187 at h
  simpa only [Nat.mod_eq_of_lt bound] using h

/-- Necessary physical classes for all four masses and both directions
of the documented comparison. The grade sums use the shifted offset. -/
theorem cut_cases {i row height g : ℕ} {j : Fin 22} {a : Fin 4}
    (cut : CutAt (2^a.val*(17+243*i)) row height g j) :
    row=224 ∧
      ((height=4 ∧ g+j.val=a.val+16 ∧ (17+243*i)%2187=1718) ∨
       (height=8 ∧ a.val≤2 ∧ g+j.val=a.val+22 ∧ (17+243*i)%2187=503) ∨
       ((height=13 ∨ height=18) ∧ a.val=0 ∧ g+j.val=22 ∧ (17+243*i)%2187=746)) := by
  obtain ⟨X,raw,wall⟩ := cut
  have tMod : 17+243*i ≡ 17 [MOD 243] := by
    change (17+243*i)%243=17%243
    rw [Nat.add_mul_mod_self_left]
  have hit : Hit X g j a :=
    ((wall.of_dvd (by decide : 243∣2187)).symm.trans ((tMod.mul_left (2^a.val)).mul_left (2^12)))
  cases raw with
  | row224 r n k physical =>
    let s := raw224 r
    let nr : Fin 9 := ⟨n%9, Nat.mod_lt _ (by decide)⟩
    have shell := reduce_shell (keep:=2) physical (by decide)
    have range : 3 ≤ s.exponent :=
      (show ∀ r : Fin 18, 3 ≤ (raw224 r).exponent by decide +kernel) r
    have same := reduce_mass (n:=n) (e:=s.exponent) (theta:=s.theta)
      (keep:=2) (level:=5) (by omega)
    have which := check224 r nr j a shell (move_hit same hit)
    refine ⟨rfl, ?_⟩
    rcases which with ⟨r4,off⟩ | ⟨r8,ab,off⟩ | ⟨rHigh,az,off⟩
    · have eq : r=(1 : Fin 18) := Fin.ext r4
      subst r
      exact Or.inl ⟨rfl,off,exact_residue (by decide)
        ((scale_mass (s:=4) (by omega) wall).trans (class_four physical))⟩
    · have eq : r=(5 : Fin 18) := Fin.ext r8
      subst r
      exact Or.inr (Or.inl ⟨rfl,ab,off,exact_residue (by decide)
        ((scale_mass (s:=10) (by omega) wall).trans (class_eight physical))⟩)
    · have physicalHigh : (s.height=13 ∨ s.height=18) ∧ 7 ≤ s.exponent ∧ s.theta=5 := by
        rcases rHigh with r13|r18
        · have eq : r=(10 : Fin 18) := Fin.ext r13
          subst r
          exact ⟨Or.inl rfl,by decide,rfl⟩
        · have eq : r=(15 : Fin 18) := Fin.ext r18
          subst r
          exact ⟨Or.inr rfl,by decide,rfl⟩
      have high : 2^10*(3^s.exponent*n+s.theta) ≡ 746 [MOD 2187] := by
        rw [physicalHigh.2.2]
        exact class_deep physicalHigh.2.1
      exact Or.inr (Or.inr ⟨physicalHigh.1,az,off,exact_residue (by decide)
        ((scale_mass (s:=10) (by omega) wall).trans high)⟩)
  | row303 h n k lower physical =>
    exfalso
    by_cases small : height < 10
    · let age : Fin 10 := ⟨height,small⟩
      let nr : Fin 27 := ⟨n%27,Nat.mod_lt _ (by decide)⟩
      have shell := reduce_shell (keep:=3) physical (by decide)
      have same := reduce_mass (n:=n) (e:=height/2) (theta:=1) (keep:=3) (level:=5) (by omega)
      exact check303 age nr j a lower shell (move_hit same hit)
    · exact reject_divisible (by omega : 5 ≤ height/2) (by omega) hit
  | row314 h n k lower physical =>
    exfalso
    by_cases small : height < 7
    · let age : Fin 7 := ⟨height,small⟩
      let nr : Fin 81 := ⟨n%81,Nat.mod_lt _ (by decide)⟩
      have shell := reduce_shell (keep:=4) physical (by decide)
      have same := reduce_mass (n:=n) (e:=height/2+1+height%2) (theta:=1)
        (keep:=4) (level:=5) (by omega)
      exact check314 age nr j a lower shell (move_hit same hit)
    · exact reject_divisible (by omega : 5 ≤ height/2+1+height%2) (by omega) hit

/-- The two intervening same-column cuts for the full admissible
`k = 2` branch are absent from the two-sided enlargement. -/
theorem class_two_no_cut (i : ℕ) (phase : 17+243*i ≡ 51047 [MOD 59049])
    (a : Fin 4) (upper : 2 ≤ a.val) : ¬ DocumentedCut (2^a.val*(17+243*i)) := by
  rintro ⟨row,height,g,j,cut⟩
  have tMod : (17+243*i)%2187=746 :=
    exact_residue (by decide) ((phase.of_dvd (by decide : 2187∣59049)).trans (by decide))
  rcases (cut_cases cut).2 with ⟨_,_,four⟩|⟨_,_,_,eight⟩|⟨_,zero,_,_⟩ <;> omega

theorem k_two_no_cuts (i : ℕ) (h : 2*4^2*(5+72*i) ≡ 673 [MOD 2187]) :
    (¬ DocumentedCut (4*(17+243*i))) ∧ (¬ DocumentedCut (8*(17+243*i))) :=
  ⟨class_two_no_cut i (t_class_two i h) 2 (by decide),
   class_two_no_cut i (t_class_two i h) 3 (by decide)⟩

theorem mersenne_no_cut (s : ℕ) : ¬ DocumentedCut (2^(36+162*rayIndex s)) := by
  let d := 33+162*rayIndex s
  let i := kt (rayIndex s)
  have exactT : 17+243*i=2^d := by dsimp [i,d]; rw [Nat.add_comm,kt_spec]
  have phase : 17+243*i ≡ 51047 [MOD 59049] := by
    rw [exactT,show d=37455+39366*s by dsimp [d,rayIndex]; omega,pow_add,pow_mul]
    have start : 2^37455 ≡ 51047 [MOD 59049] := by
      change (2:ℕ)^37455%59049=51047%59049
      rw [←Mathlib.Tactic.Primality.powMod_def]
      decide +kernel
    have period : 2^39366 ≡ 1 [MOD 59049] := by
      change (2:ℕ)^39366%59049=1%59049
      rw [←Mathlib.Tactic.Primality.powMod_def]
      decide +kernel
    simpa only [one_pow,mul_one] using start.mul (period.pow s)
  rw [show 36+162*rayIndex s=3+d by dsimp [d]; omega,pow_add,←exactT]
  exact class_two_no_cut i phase 3 (by decide)

#print axioms cut_cases
#print axioms class_two_no_cut
#print axioms k_two_no_cuts
#print axioms mersenne_no_cut

end CollatzConjecture.OriginalSparseTwoSidedWallCuts
