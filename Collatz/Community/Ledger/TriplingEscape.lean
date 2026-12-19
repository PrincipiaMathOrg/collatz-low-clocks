import Collatz.Community.Ledger.TriplingCycle
import Collatz.Community.Ledger.CommonContinuation

/- Finite escape in logarithmic time. The two branches act in
   circular order within [s,3s]. A weighted count separates the
   realized parity words and takes at most h+1 values. -/
namespace CollatzConjecture.TriplingEscape
open Function Finset TriplingCycle CommonContinuation
set_option autoImplicit false
set_option maxHeartbeats 1400000

def Stays (s h x : ℕ) : Prop :=
  ∀ i, i≤h → s ≤ shortcutStep^[i] x ∧ shortcutStep^[i] x ≤ 3*s

theorem Stays.part {s h x : ℕ} (hs : Stays s h x) (j k : ℕ) (hj : j+k≤h) :
    Stays s k (shortcutStep^[j] x) := by
  intro i hi
  rw [←iterate_add_apply]
  exact hs _ (by omega)

def score : ℕ → ℕ → ℕ
  | 0,_ => 0
  | h+1,x => (h+1)*(x%2)+score h (shortcutStep x)

/-- The smaller start has a weakly larger score. If tied, the first
    h parities agree, so the difference is divisible by 2^h. -/
theorem order {s h x y : ℕ} (hx : Stays s h x) (hy : Stays s h y) (hxy : x<y) :
    score h y ≤ score h x ∧ score h x ≤ score h y+h ∧
      (score h x=score h y → 2^h ∣ y-x) := by
  induction h generalizing x y with
  | zero => simp [score]
  | succ h ih =>
    have ax := hx 1 (by omega)
    have ay := hy 1 (by omega)
    have bx := hx 0 (by omega)
    have by' := hy 0 (by omega)
    simp only [iterate_one,iterate_zero_apply] at ax ay bx by'
    have tx : Stays s h (shortcutStep x) := hx.part 1 h (by omega)
    have ty : Stays s h (shortcutStep y) := hy.part 1 h (by omega)
    have dx := branch x
    have dy := branch y
    rw [score,score]
    by_cases he : x%2=y%2
    · have hlt : shortcutStep x < shortcutStep y := by omega
      obtain ⟨a,b,c⟩ := ih tx ty hlt
      rw [he]
      refine ⟨by omega,by omega,?_⟩
      intro ht
      have d := Nat.mul_dvd_mul_left 2 (c (by omega))
      rw [←pow_succ'] at d
      have hgap : 2*(shortcutStep y-shortcutStep x)=y-x ∨
          2*(shortcutStep y-shortcutStep x)=3*(y-x) := by omega
      rcases hgap with hg|hg
      · rwa [hg] at d
      rw [hg] at d
      exact ((show Nat.Coprime 2 3 by decide).pow_left _).dvd_of_dvd_mul_left d
    · obtain ⟨a,b,_⟩ := ih ty tx (by omega)
      rw [show x%2=1 by omega,show y%2=0 by omega,mul_zero,mul_one]
      exact ⟨by omega,by omega,by omega⟩

theorem separate {s h x y : ℕ} (hx : Stays s h x) (hy : Stays s h y)
    (hw : 2*s<2^h) (hx' : x<y) : score h y < score h x := by
  obtain ⟨a,_,c⟩ := order hx hy hx'
  have bx := hx 0 (by omega)
  have by' := hy 0 (by omega)
  simp only [iterate_zero_apply] at bx by'
  by_contra! h
  have := Nat.le_of_dvd (by omega : 0<y-x) (c (by omega))
  omega

theorem spread {s h x y : ℕ} (hx : Stays s h x) (hy : Stays s h y) :
    score h x ≤ score h y+h := by
  rcases lt_trichotomy x y with hl|rfl|hl
  · exact (order hx hy hl).2.1
  · omega
  · have := (order hy hx hl).1
    omega

theorem distinct {s L x i j : ℕ} (hs : 1<s) (hb : Stays s L x)
    (hij : i<j) (hj : j≤L) : shortcutStep^[i] x ≠ shortcutStep^[j] x := by
  intro he
  apply no_cycle (x:=shortcutStep^[i] x) (p:=j-i) hs (by omega)
    (fun k hk => hb.part i (j-i) (by omega) k (by omega))
  rw [←iterate_add_apply,Nat.sub_add_cancel hij.le,←he]

/-- At most h+1 distinct starts of h-step segments can fit. -/
theorem short {s h L x : ℕ} (hs : 1<s) (hw : 2*s<2^h)
    (hb : Stays s L x) : L≤2*h := by
  by_contra! ht
  let F := range (h+2)
  let f (i : ℕ) := score h (shortcutStep^[i] x)
  let W := F.image f
  have seg : ∀ i∈F, Stays s h (shortcutStep^[i] x) := by
    intro i hi
    have := mem_range.mp hi
    exact hb.part i h (by omega)
  have inj : Set.InjOn f ↑F := by
    intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    unfold f at he
    have eq : shortcutStep^[i] x = shortcutStep^[j] x := by
      rcases lt_trichotomy (shortcutStep^[i] x) (shortcutStep^[j] x) with hl|e|hl
      · exact ((separate (seg _ hi) (seg _ hj) hw hl).ne he.symm).elim
      · exact e
      · exact ((separate (seg _ hj) (seg _ hi) hw hl).ne he).elim
    rcases lt_trichotomy i j with hl|e|hl
    · exact (distinct hs hb hl (by omega) eq).elim
    · exact e
    · exact (distinct hs hb hl (by omega) eq.symm).elim
  have ne : W.Nonempty := ⟨f 0,mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩⟩
  let m := W.min' ne
  have hm : m∈W := W.min'_mem ne
  have sub : W ⊆ Icc m (m+h) := by
    intro z hz
    refine mem_Icc.mpr ⟨W.min'_le z hz,?_⟩
    obtain ⟨i,hi,hei⟩ := mem_image.mp hz
    obtain ⟨j,hj,hej⟩ := mem_image.mp hm
    rw [←hei,←hej]
    exact spread (seg _ hi) (seg _ hj)
  have card := card_le_card sub
  rw [Nat.card_Icc,card_image_of_injOn inj,card_range] at card
  omega

/-- This also applies to a segment beginning arbitrarily far along
    the orbit. The smaller start obtained here is the actual low value. -/
theorem escape {s h x : ℕ} (hs : 1<s) (hw : 2*s<2^h) :
    ∃ i≤2*h+1, shortcutStep^[i] x < s ∨ 3*s < shortcutStep^[i] x := by
  by_contra! ha
  have hb : Stays s (2*h+1) x := ha
  have := short hs hw hb
  omega

theorem meeting_or_high {n h : ℕ} (hn : 1<n) (hw : 2*n<2^h) (j : ℕ) :
    MeetsSmaller n ∨ ∃ i≤2*h+1, 3*n < shortcutStep^[j+i] n := by
  obtain ⟨i,hi,lo|high⟩ := escape (x:=shortcutStep^[j] n) hn hw
  · left
    by_contra hno
    have := (((self (n:=n) (by omega)).future j).future i).floor hno
    omega
  · right
    exact ⟨i,hi,by rw [add_comm,iterate_add_apply];exact high⟩

theorem window71 {n : ℕ} (hn : 1<n) (h71 : n<2^71) (j : ℕ) :
    MeetsSmaller n ∨ ∃ i≤145, 3*n < shortcutStep^[j+i] n :=
  meeting_or_high (h:=72) hn (by omega) j

#print axioms short
#print axioms window71

end CollatzConjecture.TriplingEscape
