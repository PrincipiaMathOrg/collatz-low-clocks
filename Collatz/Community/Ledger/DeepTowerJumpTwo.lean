import Collatz.Community.Ledger.TowerJumpIsCollatz

/-!
# Tower jumps at levels at least two

Write `F x = P (x - 1)`. The shortcut edges are
`F (2u) ↔ F (3u)` for positive `u`, and `F (2u+1) ↔ F (u+1)`.
The forward crest hypothesis at positive multiples of nine lifts along these
edges to `F x → F (3x)` whenever `4 ∣ x`, `6 ∣ x`, or `9 ∣ x`. The last
edge also holds unconditionally at `x ≡ 3 (mod 4)`.

Thirty-three residue progressions cover every `x ≥ 3`. On each one the path
recorded below leads to a strictly smaller index at least two. This is a
reduction for the full positive level-two family, without a rank hypothesis.
-/

namespace CollatzConjecture.DeepTowerJumpTwo

open TowerJumpIsCollatz

/-- The forward tower jump on positive crests divisible by the specified power of three. -/
def LevelAt (G : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ c : ℕ, 5 ≤ c → 3^G ∣ c → c%4=1 → P (c-1) → P (3*c-1)

/-- The forward jump at all positive crests divisible by nine. -/
abbrev LevelTwo (P : ℕ → Prop) : Prop := LevelAt 2 P

private abbrev F (P : ℕ → Prop) (x : ℕ) := P (x - 1)

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))

include hp

private theorem oddEdge {x y : ℕ} (eqn : x+1 = 2*y) : F P x ↔ F P y := by
  have e : shortcutStep (x-1) = y-1 := by rw [ss_even _ (by omega)]; omega
  simpa only [F,e] using hp (x-1)

private theorem evenEdge {x y : ℕ} (hx : 0 < x) (eqn : 3*x = 2*y) :
    F P x ↔ F P y := by
  have e : shortcutStep (x-1) = y-1 := by rw [ss_odd _ (by omega)]; omega
  simpa only [F,e] using hp (x-1)

/-- At an odd point of residue three both labels meet after two steps. -/
private theorem freeJump {x : ℕ} (hx : x % 4 = 3) : F P x ↔ F P (3*x) := by
  let q := x/4
  have ex : x = 4*q+3 := by dsimp [q]; omega
  exact (oddEdge hp (y:=2*q+2) (by omega)).trans
    ((evenEdge hp (y:=3*q+3) (by omega) (by omega)).trans
    (((oddEdge hp (x:=6*q+5) (by omega)).symm).trans
    (oddEdge hp (x:=3*x) (by omega)).symm))

private theorem timesThreePower (G : ℕ) (hG : 1 ≤ G) (h : LevelAt G P)
    (u : ℕ) : 0<u → ∀ a : ℕ, a%2=1 → 3^G ∣ a →
      (F P (a*u) → F P (3*(a*u))) := by
  induction u using Nat.strongRecOn with
  | _ u ih =>
    intro hu a ha hd
    rcases Nat.mod_two_eq_zero_or_one u with he | ho
    · let v := u/2
      have hv : 0<v := by dsimp [v]; omega
      have hlt : v<u := by dsimp [v]; omega
      have eu : u=2*v := by dsimp [v]; omega
      have hmid := ih v hlt hv (3*a) (by omega) (Nat.dvd_trans hd ⟨3, Nat.mul_comm _ _⟩)
      have hav := Nat.mul_pos (show 0<a by omega) hv
      rw [Nat.mul_assoc] at hmid
      rw [eu, show a*(2*v) = 2*(a*v) by rw [← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]]
      intro hyp
      exact (evenEdge hp (x:=3*(2*(a*v))) (by omega) (by omega)).mpr
        (hmid ((evenEdge hp (y:=3*(a*v)) (by omega) (by omega)).mp hyp))
    · have odd : (a*u)%2=1 := by rw [Nat.mul_mod,ha,ho]
      by_cases near : (a*u)%4=1
      · have d : 3^G ∣ a*u := Nat.dvd_trans hd ⟨u,rfl⟩
        have size := Nat.le_of_dvd (Nat.mul_pos (show 0<a by omega) hu) d
        have pow3 : 3^1 ≤ (3:ℕ)^G := Nat.pow_le_pow_right (by decide) hG
        exact h _ (by omega) d near
      · exact (freeJump hp (by omega)).mp

private theorem swapFactors (j u : ℕ) (hu : 0<u) : F P (2^j*u) ↔ F P (3^j*u) := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc]
    have a := ih (2*u) (by omega)
    have b := evenEdge hp (x:=2*(3^j*u)) (y:=3*(3^j*u))
      (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) hu)) (by omega)
    rw [show 3^j*(2*u) = 2*(3^j*u) by rw [← Nat.mul_assoc, Nat.mul_comm (3^j) 2, Nat.mul_assoc]] at a
    rw [show 3^j*(3*u) = 3*(3^j*u) by rw [← Nat.mul_assoc, Nat.mul_comm (3^j) 3, Nat.mul_assoc]]
    exact a.trans b

/-- For each positive depth, the crest hypothesis is equivalent to the directed comparison
from `2^G*u - 1` to `2^(G+1)*u - 1` for every positive cofactor. -/
theorem levelAt_iff_binary_compression (G : ℕ) (hG : 1≤G) :
    LevelAt G P ↔ (∀ u : ℕ, 0<u → P (2^G*u-1) → P (2^(G+1)*u-1)) := by
  have odd3 (j : ℕ) : (3^j)%2=1 := by
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have factor (u : ℕ) : 3^(G+1)*u = 3*(3^G*u) := by
    rw [Nat.pow_succ, Nat.mul_comm (3^G) 3, Nat.mul_assoc]
  constructor
  · intro h u hu p
    have lower := (swapFactors hp G u hu).mp p
    have upper := timesThreePower hp G hG h u hu (3^G) (odd3 G) (Nat.dvd_refl _) lower
    apply (swapFactors hp (G+1) u hu).mpr
    rwa [factor]
  · intro compress c hc hd _ p
    obtain ⟨u,rfl⟩ := hd
    have hu : 0<u := by
      cases u with
      | zero => simp at hc
      | succ u => exact Nat.succ_pos _
    have lower := (swapFactors hp G u hu).mpr p
    have upper := (swapFactors hp (G+1) u hu).mp (compress u hu lower)
    rw [factor] at upper
    exact upper

private theorem tripleEdge (h : LevelTwo P) {x y : ℕ} (hx : 0 < x) (ey : y = 3*x)
    (hg : x % 4 = 3 ∨ x % 9 = 0 ∨ x % 6 = 0 ∨ x % 4 = 0) : F P x → F P y := by
  subst y
  have nine (a : ℕ) (ha : 0 < a) : F P (9*a) → F P (3*(9*a)) :=
    timesThreePower hp 2 (by decide) h a ha 9 (by decide) (by decide)
  have six (a : ℕ) (ha : 0 < a) : F P (6*a) → F P (3*(6*a)) :=
    fun hyp => (evenEdge hp (x:=3*(6*a)) (by omega) (by omega)).mpr
      (nine a ha ((evenEdge hp (y:=9*a) (by omega) (by omega)).mp hyp))
  rcases hg with free | n | s | f
  · exact (freeJump hp free).mp
  · obtain ⟨a, rfl⟩ : 9 ∣ x := Nat.dvd_of_mod_eq_zero n
    exact nine a (by omega)
  · obtain ⟨a, rfl⟩ : 6 ∣ x := Nat.dvd_of_mod_eq_zero s
    exact six a (by omega)
  · obtain ⟨a, rfl⟩ : 4 ∣ x := Nat.dvd_of_mod_eq_zero f
    intro hyp
    exact (evenEdge hp (x:=3*(4*a)) (by omega) (by omega)).mpr
      (six a (by omega) ((evenEdge hp (y:=6*a) (by omega) (by omega)).mp hyp))

/-- A descent for every member of one affine progression. -/
private def Descent (P : ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ t : ℕ, ∃ y, 2 ≤ y ∧ y < a*t+b ∧ (F P y → F P (a*t+b))

omit hp in
private theorem splitTwo {a b : ℕ} (h0 : Descent P (2*a) b)
    (h1 : Descent P (2*a) (b+a)) : Descent P a b := by
  intro t
  rcases Nat.mod_two_eq_zero_or_one t with e | o
  · have et : t = 2*(t/2) := by omega
    simpa only [show a*t+b = (2*a)*(t/2)+b by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h0 (t/2)
  · have et : t = 2*(t/2)+1 := by omega
    simpa only [show a*t+b = (2*a)*(t/2)+(b+a) by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h1 (t/2)

omit hp in
private theorem splitThree {a b : ℕ} (h0 : Descent P (3*a) b)
    (h1 : Descent P (3*a) (b+a)) (h2 : Descent P (3*a) (b+2*a)) : Descent P a b := by
  intro t
  have rem : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases rem with r | r | r
  · have et : t = 3*(t/3) := by omega
    simpa only [show a*t+b = (3*a)*(t/3)+b by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h0 (t/3)
  · have et : t = 3*(t/3)+1 := by omega
    simpa only [show a*t+b = (3*a)*(t/3)+(b+a) by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h1 (t/3)
  · have et : t = 3*(t/3)+2 := by omega
    simpa only [show a*t+b = (3*a)*(t/3)+(b+2*a) by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h2 (t/3)


private abbrev Aff := ℕ × ℕ

private def atIndex (p : Aff) (t : ℕ) := p.1*t + p.2

/-- Check that L*x+s = R*y holds throughout two progressions. -/
private def aligns (L : ℕ) (x : Aff) (s R : ℕ) (y : Aff) : Bool :=
  decide (L*x.1 = R*y.1 ∧ L*x.2+s = R*y.2)

omit hp in
private theorem aligns_sound {L s R : ℕ} {x y : Aff} (h : aligns L x s R y = true) (t : ℕ) :
    L*atIndex x t+s = R*atIndex y t := by
  obtain ⟨h1,h2⟩ := of_decide_eq_true h
  unfold atIndex
  calc L*(x.1*t+x.2)+s = (L*x.1)*t+(L*x.2+s) := by ring
       _ = R*(y.1*t+y.2) := by rw [h1,h2]; ring

private def residue (p : Aff) (m r : ℕ) : Bool := decide (p.1 % m = 0 ∧ p.2 % m = r)

omit hp in
private theorem residue_sound {p : Aff} {m r : ℕ} (h : residue p m r = true) (t : ℕ) :
    atIndex p t % m = r := by
  obtain ⟨h0,hr⟩ := of_decide_eq_true h
  unfold atIndex
  rw [Nat.add_mod, Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod, hr]

/-- A path is followed from the proposed parent toward its cheaper predecessor.
Only the free move J may expand an index by three in this direction. -/
private inductive Move where
  | halfOdd | invHalfOdd | toThree | toTwo | freeUp | paidDown

private def parseMove : Char → Option Move
  | 'A' => some .halfOdd
  | 'a' => some .invHalfOdd
  | 'B' => some .toThree
  | 'b' => some .toTwo
  | 'J' => some .freeUp
  | 'j' => some .paidDown
  | _ => none

private def next (m : Move) (x : Aff) : Aff :=
  match m with
  | .halfOdd => (x.1/2, (x.2+1)/2)
  | .invHalfOdd => (2*x.1, 2*x.2-1)
  | .toThree => (3*x.1/2, 3*x.2/2)
  | .toTwo => (2*x.1/3, 2*x.2/3)
  | .freeUp => (3*x.1,3*x.2)
  | .paidDown => (x.1/3,x.2/3)

private def permitted (m : Move) (x y : Aff) : Bool :=
  match m with
  | .halfOdd => aligns 1 x 1 2 y
  | .invHalfOdd => aligns 1 y 1 2 x
  | .toThree => decide (0 < x.2) && aligns 3 x 0 2 y
  | .toTwo => decide (0 < y.2) && aligns 3 y 0 2 x
  | .freeUp => residue x 4 3 && aligns 3 x 0 1 y
  | .paidDown => decide (0 < y.2) && aligns 3 y 0 1 x &&
      (residue y 4 3 || residue y 9 0 || residue y 6 0 || residue y 4 0)

private theorem permitted_sound (h : LevelTwo P) {x y : Aff} (m : Move)
    (hm : permitted m x y = true) (t : ℕ) : F P (atIndex y t) → F P (atIndex x t) := by
  have pos (p : Aff) (h0 : 0 < p.2) : 0 < atIndex p t := by unfold atIndex; omega
  cases m with
  | halfOdd =>
    exact (oddEdge hp (by simpa using aligns_sound hm t)).mpr
  | invHalfOdd =>
    exact (oddEdge hp (by simpa using aligns_sound hm t)).mp
  | toThree =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp hm
    exact (evenEdge hp (pos x (of_decide_eq_true p)) (by simpa using aligns_sound e t)).mpr
  | toTwo =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp hm
    exact (evenEdge hp (pos y (of_decide_eq_true p)) (by simpa using aligns_sound e t)).mp
  | freeUp =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp hm
    have eqv : 3*atIndex x t = atIndex y t := by simpa using aligns_sound e t
    rw [← eqv]
    exact (freeJump hp (residue_sound p t)).mpr
  | paidDown =>
    obtain ⟨pe,r⟩ := Bool.and_eq_true_iff.mp hm
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp pe
    apply tripleEdge hp h (pos y (of_decide_eq_true p)) (by simpa using (aligns_sound e t).symm)
    simp only [Bool.or_eq_true] at r
    rcases r with ((r | r) | r) | r
    · exact Or.inl (residue_sound r t)
    · exact Or.inr (Or.inl (residue_sound r t))
    · exact Or.inr (Or.inr (Or.inl (residue_sound r t)))
    · exact Or.inr (Or.inr (Or.inr (residue_sound r t)))

private def replay (x : Aff) : List Char → Option Aff
  | [] => some x
  | c :: w => do
    let m ← parseMove c
    let y := next m x
    if permitted m x y then replay y w else none

private theorem replay_sound (h : LevelTwo P) (w : List Char) (x z : Aff)
    (hw : replay x w = some z) (t : ℕ) : F P (atIndex z t) → F P (atIndex x t) := by
  induction w generalizing x with
  | nil =>
    have e : x = z := Option.some.inj hw
    rw [e]; exact id
  | cons c w ih =>
    cases e : parseMove c with
    | none => simp [replay, e] at hw
    | some m =>
      by_cases ok : permitted m x (next m x) = true
      · have hx : replay (next m x) w = some z := by simpa [replay,e,ok] using hw
        exact fun hz => permitted_sound hp h m ok t (ih _ hx hz)
      · simp [replay,e,ok] at hw

private def validLeaf (x : Aff) (word : String) : Bool :=
  match replay x word.toList with
  | some y => decide (2 ≤ y.2 ∧ y.1 ≤ x.1 ∧ y.2 < x.2)
  | none => false

private theorem validLeaf_sound (h : LevelTwo P) (a b : ℕ) (w : String)
    (v : validLeaf (a,b) w = true) : Descent P a b := by
  cases e : replay (a,b) w.toList with
  | none => simp [validLeaf,e] at v
  | some z =>
    have ⟨lo,sl,base⟩ : 2 ≤ z.2 ∧ z.1 ≤ a ∧ z.2 < b := by simpa [validLeaf,e] using v
    intro t
    refine ⟨atIndex z t, ?_, ?_, replay_sound hp h _ _ _ e t⟩
    · unfold atIndex; omega
    · unfold atIndex; exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t sl) base

private inductive Tree where
  | leaf : String → Tree
  | two : Tree → Tree → Tree
  | three : Tree → Tree → Tree → Tree

private def validTree : Tree → ℕ → ℕ → Bool
  | .leaf w, a, b => validLeaf (a,b) w
  | .two s t, a, b => validTree s (2*a) b && validTree t (2*a) (b+a)
  | .three r s t, a, b =>
    validTree r (3*a) b && validTree s (3*a) (b+a) && validTree t (3*a) (b+2*a)

private theorem validTree_sound (h : LevelTwo P) (tr : Tree) (a b : ℕ)
    (ht : validTree tr a b = true) : Descent P a b := by
  induction tr generalizing a b with
  | leaf w => exact validLeaf_sound hp h a b w ht
  | two s t ihs iht =>
    have ⟨hs,ht'⟩ := Bool.and_eq_true_iff.mp ht
    exact splitTwo (ihs _ _ hs) (iht _ _ ht')
  | three r s t ihr ihs iht =>
    have ⟨hrs,ht'⟩ := Bool.and_eq_true_iff.mp ht
    have ⟨hr,hs⟩ := Bool.and_eq_true_iff.mp hrs
    exact splitThree (ihr _ _ hr) (ihs _ _ hs) (iht _ _ ht')

/-- Each leaf covers one progression of positive indices. The letters are the
six elementary moves defined in `parseMove`. -/
private def certificate : Tree :=
  (.two
  (.leaf "A")
  (.two
    (.two
      (.three
        (.two
          (.leaf "BBj")
          (.two
            (.three
              (.two
                (.leaf "BBABj")
                (.two
                  (.leaf "BBABBj")
                  (.leaf "BBABBJbbaababajAAj")))
              (.leaf "BBJAJaabababajAAAAj")
              (.two
                (.leaf "BBABj")
                (.two
                  (.three
                    (.leaf "BBABBJbbaaaaaaaabajjjAAAAj")
                    (.two
                      (.leaf "BBABBABA")
                      (.two
                        (.three
                          (.leaf "BBJbbaabbajAA")
                          (.leaf "BBABBJbbaabababbajAAj")
                          (.two
                            (.leaf "aJaabaaaabajAAABBBBABABBAAABAAj")
                            (.leaf "BBABBABBj")))
                        (.leaf "BBABBABj")))
                    (.leaf "aJbajj"))
                  (.leaf "BBABBj"))))
            (.leaf "BBABA")))
        (.leaf "b")
        (.two
          (.leaf "BBj")
          (.two
            (.leaf "BBABA")
            (.three
              (.two
                (.leaf "BBABj")
                (.two
                  (.leaf "BBABBJbaaaabajjjjA")
                  (.leaf "BBABBj")))
              (.two
                (.two
                  (.leaf "BBABBj")
                  (.three
                    (.two
                      (.leaf "BBABBJAJaaaabaababbajAABjjajjA")
                      (.leaf "BBABBABA"))
                    (.two
                      (.leaf "BBABBABA")
                      (.leaf "BBABBJAJaaaabaababbajAABBBjjAAjA"))
                    (.leaf "BBABBJaaaaaabbajjbajAAjA")))
                (.leaf "BBABj"))
              (.leaf "abb")))))
      (.leaf "Bj"))
    (.leaf "BA")))

private theorem cover (h : LevelTwo P) : Descent P 1 3 :=
  validTree_sound hp h certificate 1 3 (by decide +kernel)

/-- The certificate gives strong descent for any shortcut-invariant label. -/
theorem label_of_level_two (h : LevelTwo P) (h1 : P 1) (n : ℕ) (hn : 0 < n) : P n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases one : n = 1
    · simpa only [one] using h1
    · obtain ⟨y, lo, hi, eqv⟩ := cover hp h (n-2)
      have e : 1*(n-2)+3 = n+1 := by omega
      rw [e] at eqv hi
      have lower : P (y-1) := ih (y-1) (by omega) (by omega)
      simpa only [F, Nat.add_sub_cancel] using eqv lower

omit hp in
private theorem reaches_invariant (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

omit hp in
/-- The Collatz conjecture is equivalent to the forward jump at crests divisible by nine. -/
theorem collatz_iff_level_two : (∀ n, 0 < n → ReachesOne n) ↔ LevelTwo ReachesOne := by
  constructor
  · intro H c hc _ _ _
    exact H _ (by omega)
  · intro h
    exact label_of_level_two reaches_invariant h ((reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩)

/-- The positive crests divisible by nine have the form `36t+9`. Two shortcut
steps on each side take the labels to `9t+2` and `81t+20`. -/
theorem level_two_iff_progression : LevelTwo P ↔ ∀ t : ℕ, P (9*t+2) → P (81*t+20) := by
  have leftArm (t : ℕ) : F P (36*t+9) ↔ P (9*t+2) := by
    have l := (oddEdge hp (x:=36*t+9) (y:=18*t+5) (by omega)).trans
      (oddEdge hp (y:=9*t+3) (by omega))
    simpa only [F, show 9*t+3-1 = 9*t+2 by omega] using l
  have rightArm (t : ℕ) : F P (3*(36*t+9)) ↔ P (81*t+20) := by
    have l := (oddEdge hp (x:=3*(36*t+9)) (y:=54*t+14) (by omega)).trans
      (evenEdge hp (y:=81*t+21) (by omega) (by omega))
    simpa only [F, show 81*t+21-1 = 81*t+20 by omega] using l
  constructor
  · intro h t ht
    exact (rightArm t).mp (h (36*t+9) (by omega) (by omega) (by omega) ((leftArm t).mpr ht))
  · intro h c hc d e
    obtain ⟨t,rfl⟩ : ∃ t, c = 36*t+9 := ⟨c/36, by omega⟩
    exact fun hx => (rightArm t).mpr (h t ((leftArm t).mp hx))

omit hp in
theorem collatz_iff_nine_progression :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ t : ℕ, ReachesOne (9*t+2) → ReachesOne (81*t+20) := by
  exact collatz_iff_level_two.trans (level_two_iff_progression reaches_invariant)

omit hp in
/-- Appending one binary one to every positive integer ending in two ones suffices. -/
theorem collatz_iff_append_one :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ u : ℕ, 0 < u → ReachesOne (4*u - 1) → ReachesOne (8*u - 1) :=
  collatz_iff_level_two.trans (levelAt_iff_binary_compression reaches_invariant 2 (by decide))

#print axioms collatz_iff_append_one
#print axioms levelAt_iff_binary_compression
#print axioms collatz_iff_nine_progression
#print axioms label_of_level_two
#print axioms collatz_iff_level_two

end CollatzConjecture.DeepTowerJumpTwo
