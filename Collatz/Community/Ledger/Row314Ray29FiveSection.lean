import Collatz.Community.Ledger.Row314RayFirstFailureCriteria

namespace CollatzConjecture.Row314Ray29FiveSection
open Function
open Row314Ray29Ordinary (ray29)

/-- The physical lower ray on the diagonal 9 + 10k. -/
theorem head (k : ℕ) :
    shortcutStep^[25] (ray29 (9+10*k)) = 5*(905218955144+3^25*k) := by
  have addr : ray29 (9+10*k) = 31752357035410+2^25*(885735*k) := by
    unfold ray29
    norm_num
    omega
  have hit : shortcutStep^[25] 31752357035410 = 4526094775720 := by decide +kernel
  have gain : shortcutSlope 25 31752357035410 * 885735 = 5*3^25 := by decide +kernel
  rw [addr,shortcutIterate_add_pow,hit,← Nat.mul_assoc,gain]
  ring

/-- The omitted valuation class is the same before and after the 25 clocks. -/
theorem valuation (k : ℕ) :
    (25 ∣ ray29 (9+10*k) ↔ k%5=2) ∧
    (25 ∣ shortcutStep^[25] (ray29 (9+10*k)) ↔ k%5=2) := by
  have red (u v : ℕ) : (25 ∣ u+25*v) ↔ 25 ∣ u := by omega
  constructor
  · have eq : ray29 (9+10*k) =
        (10+20*k)+25*(1270094281416+1188813393100*k) := by unfold ray29; ring
    rw [eq,red]
    omega
  · have eq : 5*(905218955144+3^25*k) =
        (20+15*k)+25*(181043791028+169457721888*k) := by norm_num; ring
    rw [head k,eq,red]
    omega

private structure Entry where
  clock : ℕ
  base : ℕ
  slope : ℕ
  lift : ℕ

/-- The columns describe w=base+slope*j and the argument 2^clock*lift*j
in the affine iteration formula for 5w. -/
private def entry : ℕ → Entry
  | 0 => ⟨7, 14233758408937, 211344603217920, 8255648563200⟩
  | 1 => ⟨9, 10083352238957, 93930934763520, 917294284800⟩
  | 2 => ⟨4, 11677997499889, 79254226206720, 24766945689600⟩
  | 3 => ⟨7, 13198370265029, 70448201072640, 2751882854400⟩
  | 4 => ⟨5, 12012223730951, 52836150804480, 8255648563200⟩
  | 5 => ⟨7, 56502679052521, 211344603217920, 8255648563200⟩
  | 6 => ⟨2, 6089668423241, 19813556551680, 24766945689600⟩
  | 7 => ⟨4, 27528842741233, 79254226206720, 24766945689600⟩
  | 8 => ⟨7, 27288010479557, 70448201072640, 2751882854400⟩
  | 9 => ⟨0, 6350471407082, 14860167413760, 74300837068800⟩
  | 10 => ⟨8, 197543199392209, 422689206435840, 8255648563200⟩
  | 11 => ⟨2, 10052379733577, 19813556551680, 24766945689600⟩
  | 12 => ⟨4, 43379687982577, 79254226206720, 24766945689600⟩
  | 13 => ⟨10, 331021205552681, 563585608581120, 2751882854400⟩
  | 14 => ⟨0, 9322504889834, 14860167413760, 74300837068800⟩
  | 15 => ⟨7, 141040520339689, 211344603217920, 8255648563200⟩
  | 16 => ⟨2, 14015091043913, 19813556551680, 24766945689600⟩
  | 17 => ⟨4, 59230533223921, 79254226206720, 24766945689600⟩
  | 18 => ⟨7, 55467290908613, 70448201072640, 2751882854400⟩
  | 19 => ⟨0, 12294538372586, 14860167413760, 74300837068800⟩
  | 20 => ⟨7, 183309440983273, 211344603217920, 8255648563200⟩
  | 21 => ⟨2, 17977802354249, 19813556551680, 24766945689600⟩
  | 22 => ⟨6, 100108504620353, 105672301608960, 8255648563200⟩
  | 23 => ⟨7, 69556931123141, 70448201072640, 2751882854400⟩
  | 24 => ⟨0, 15266571855338, 14860167413760, 74300837068800⟩
  | _ => ⟨0,0,0,0⟩

private def Checked (r : ℕ) : Prop :=
  let a := entry r
  a.clock ≤ 10 ∧ a.base%3 ≠ 0 ∧ a.base%5 ≠ 0 ∧ a.slope%15 = 0 ∧
  5*a.slope = 2^a.clock*a.lift ∧
  shortcutStep^[a.clock] (5*a.base) = ray29 r ∧
  shortcutSlope a.clock (5*a.base)*a.lift = 25*2972033482752

private theorem checked (r : Fin 25) : Checked r := by
  have table : ∀ i : Fin 25, Checked i := by
    unfold Checked
    decide +kernel
  exact table r

/-- A genuine ancestor exists on every congruence class of the entire lower ray.
The physical bound of ten steps is uniform, including index zero. -/
theorem ancestor (t : ℕ) : ∃ w h : ℕ, w%3 ≠ 0 ∧ w%5 ≠ 0 ∧ h ≤ 10 ∧
    shortcutStep^[h] (5*w) = ray29 t := by
  let r : ℕ := t%25
  let j : ℕ := t/25
  have hj : t = r+25*j := by dsimp [r,j]; omega
  have hr : r<25 := Nat.mod_lt _ (by decide)
  let a := entry r
  obtain ⟨hc,h3,h5,hs,hl,hb,hg⟩ := checked ⟨r,hr⟩
  change a.clock ≤ 10 at hc
  change a.base%3 ≠ 0 at h3
  change a.base%5 ≠ 0 at h5
  change a.slope%15 = 0 at hs
  change 5*a.slope = 2^a.clock*a.lift at hl
  change shortcutStep^[a.clock] (5*a.base) = ray29 r at hb
  change shortcutSlope a.clock (5*a.base)*a.lift = 25*2972033482752 at hg
  have s3 : a.slope%3=0 := by omega
  have s5 : a.slope%5=0 := by omega
  refine ⟨a.base+a.slope*j,a.clock,?_,?_,hc,?_⟩
  · simpa only [Nat.add_mod _ _ 3, Nat.mul_mod a.slope j 3, s3, zero_mul,
      Nat.zero_mod, Nat.add_zero, Nat.mod_mod] using h3
  · simpa only [Nat.add_mod _ _ 5, Nat.mul_mod a.slope j 5, s5, zero_mul,
      Nat.zero_mod, Nat.add_zero, Nat.mod_mod] using h5
  · rw [show 5*(a.base+a.slope*j) = 5*a.base+2^a.clock*(a.lift*j) by
          rw [← Nat.mul_assoc,←hl]; ring,shortcutIterate_add_pow,hb,← Nat.mul_assoc,hg,hj]
    unfold ray29
    ring

private theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (h n : ℕ) :
    P n ↔ P (shortcutStep^[h] n) := by
  induction h generalizing n with
  | zero => exact Iff.rfl
  | succ h ih => rw [Function.iterate_succ_apply]; exact (inv n).trans (ih _)

private theorem halve (s y : ℕ) : shortcutStep^[s] (2^s*y) = y := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply, pow_succ,
      show 2^s * 2 * y = 2 * (2^s * y) by ring]
    simpa [shortcutStep, even_two_mul] using ih

private theorem preserveFive (s w : ℕ) (hu : w%5 ≠ 0) : (2^s*w)%5 ≠ 0 := by
  induction s with
  | zero => simpa using hu
  | succ e ih =>
    rw [pow_succ, show 2^e*2*w = 2*(2^e*w) by ring]
    exact (show ∀ x : ℕ, x%5 ≠ 0 → (2*x)%5 ≠ 0 from by omega) _ ih

private theorem exactFive (u : ℕ) (h : u%5 ≠ 0) : ¬25 ∣ 5*u := by omega

/-- Every lower buyer has a later permitted representative which reaches it
by an ordinary forward path. The middle point 5w and its final ten clocks
are supplied uniformly by the 25-class table. -/
theorem represents (t R : ℕ) : ∃ k m, R < k ∧ ¬25 ∣ ray29 (9+10*k) ∧
    shortcutStep^[m] (ray29 (9+10*k)) = ray29 t := by
  obtain ⟨w,h,h3,h5,_,hw⟩ := ancestor t
  obtain ⟨s,k,hk,he⟩ := Row314FourPortComponent.place 905218955144 w 25 R (by decide) h3
  have meet : shortcutStep^[25] (ray29 (9+10*k)) = 2^s*(5*w) := by rw [head k,he]; ring
  have unit := preserveFive s w h5
  have allowed : ¬25 ∣ ray29 (9+10*k) := by
    intro bad
    have badHead := (valuation k).2.mpr ((valuation k).1.mp bad)
    rw [head k,he] at badHead
    exact (exactFive _ unit) badHead
  refine ⟨k,h+(s+25),hk,allowed,?_⟩
  rw [Function.iterate_add_apply,Function.iterate_add_apply,meet,halve,hw]

/-- One tail of the exact five-adic section suffices for every positive input. -/
theorem labels (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) (R : ℕ) :
    (∀ k, R<k → ¬25 ∣ ray29 (9+10*k) → P (ray29 (9+10*k))) ↔
    ∀ n, 0<n → P n := by
  rw [←Row314Ray29Ordinary.ray29_iff P inv]
  constructor
  · intro all t
    obtain ⟨k,m,hk,hu,eq⟩ := represents t R
    have p := (along inv m _).mp (all k hk hu)
    rwa [eq] at p
  · intro all k _ _
    exact all _

/-- Both original interfaces with their own predicates and ranks. -/
theorem goals (R : ℕ) :
    Row314RayFirstFailureCriteria.Goals ↔
    ∀ k, R<k → ¬25 ∣ ray29 (9+10*k) → ReachesOne (ray29 (9+10*k)) :=
  Row314RayFirstFailureCriteria.goals_iff.trans
    (labels ReachesOne OneFamilyChainEndToEnd.reachesOne_shortcut_invariant R).symm

end CollatzConjecture.Row314Ray29FiveSection
