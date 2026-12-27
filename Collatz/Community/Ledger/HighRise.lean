import Collatz.Community.Ledger.SparseWords
import Collatz.Community.Ledger.CommonContinuation

/- There is no longer a ceiling on the whole path. Mark only odd
   steps landing above 16s/5. At the first different parity between
   two paths with identical marks, the odd output must be low. -/
namespace CollatzConjecture.HighRise
open Function CommonContinuation
set_option autoImplicit false
set_option maxHeartbeats 1500000

def Survives (s h x : ℕ) : Prop := ∀ i, i≤ h → s ≤ shortcutStep^[i] x

def Mark (s x i : ℕ) : Prop :=
  shortcutStep^[i] x % 2=1 ∧ 16*s<5*shortcutStep^[i+1] x

theorem ceiling_power {s h x : ℕ} (hx : Survives s h x) (i : ℕ) (hi : i≤ h) :
    (s-i)*(2^i*shortcutStep^[i] x) ≤ s*(3^shortcutOddCount i x*x) := by
  induction i with
  | zero => simp [shortcutOddCount]
  | succ i ih =>
    let t := shortcutStep^[i] x
    have ht : s≤ t := hx i (by omega)
    have hu := ih (by omega)
    have help : (s-(i+1))*(t+1) ≤ (s-i)*t := by
      by_cases a : s≤ i
      · simp [Nat.sub_eq_zero_of_le a,Nat.sub_eq_zero_of_le (by omega : s≤ i+1)]
      have he := congrArg (fun b => b*t) (show s-i=s-(i+1)+1 by omega)
      have hd : s-(i+1)≤ t := by omega
      linarith only [he,hd]
    have step : 2*shortcutStep t ≤ 3^(t%2)*(t+1) := by
      by_cases e : t%2=0
      · rw [shortcutStep_of_mod_two_eq_zero e,e,pow_zero];omega
      have e' : t%2=1 := by omega
      rw [shortcutStep_of_mod_two_eq_one e',e',pow_one]
      omega
    rw [iterate_succ_apply',shortcutOddCount_succ_last,pow_add (3:ℕ),pow_succ]
    change (s-(i+1))*(2^i*2*shortcutStep t) ≤ s*(3^shortcutOddCount i x*3^(t%2)*x)
    have h1 := Nat.mul_le_mul_left ((s-(i+1))*2^i) step
    have h2 := Nat.mul_le_mul_left (2^i*3^(t%2)) help
    have h3 := Nat.mul_le_mul_left (3^(t%2)) hu
    change 3^(t%2)*((s-i)*(2^i*t)) ≤ _ at h3
    linarith only [h1,h2,h3]

theorem narrow {s h x : ℕ} (hx : Survives s h x) (hs : 1001*h≤ s) {i : ℕ} (hi : i≤ h) :
    1000*2^i*s ≤ 1001*3^shortcutOddCount i x*x := by
  have h1 := Nat.mul_le_mul_left 1001 (ceiling_power hx i hi)
  have h2 := Nat.mul_le_mul_right (2^i*shortcutStep^[i] x)
    (show 1000*s≤1001*(s-i) by omega)
  have h3 := Nat.mul_le_mul_left (1000*s*2^i) (hx i hi)
  by_cases hz : s=0
  · simp [hz]
  apply Nat.le_of_mul_le_mul_left _ (show 0<s by omega)
  linarith only [h1,h2,h3]

/-- It suffices to bound the single higher-count output from above. -/
theorem compare {s h x y i j a b : ℕ} (hs : 0<s) (hh : 1001*h≤ s)
    (hx : Survives s h x) (hy : 5*shortcutStep^[j] y ≤ 16*s) (hc : 20*x ≤ 21*y)
    (hi : i≤ h) (ha : shortcutOddCount i x=a)
    (hb : b<shortcutOddCount j y) :
    8*3^b*2^i < 9*3^a*2^j := by
  have lo := narrow hx hh hi
  rw [ha] at lo
  have hh' := SparseSplit.floor_power j y
  have hu := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<3) hb)
  rw [pow_succ] at hu
  have u := Nat.mul_le_mul_left (2^j) hy
  have up : 15*3^b*y ≤ 16*2^j*s := by linarith only [hh',hu,u]
  have h1 := Nat.mul_le_mul_left (20*15*3^b) lo
  have h2 := Nat.mul_le_mul_left (1001*15*3^b*3^a) hc
  have h3 := Nat.mul_le_mul_left (1001*21*3^a) up
  apply Nat.lt_of_mul_lt_mul_right (a:=37500*s)
  have h4 : 0<3^a*2^j*s := by positivity
  linarith only [h1,h2,h3,h4]

def Split (s h r i : ℕ) : Prop :=
  ∃ x y, Survives s h x ∧ Survives s h y ∧ 20*x/s=r ∧ 20*y/s=r ∧
    shortcutOddCount i x < shortcutOddCount i y ∧ 5*shortcutStep^[i] y ≤ 16*s

theorem close {s h r x y : ℕ} (hx : Survives s h x)
    (he : 20*x/s=r) (hf : 20*y/s=r) (hs : 0<s) : 20*y ≤ 21*x := by
  have := hx 0 (by omega)
  rw [iterate_zero_apply] at this
  have hi := (Nat.div_lt_iff_lt_mul hs).mp (show 20*y/s < r+1 by omega)
  have hj := (Nat.le_div_iff_mul_le hs).mp he.ge
  rw [add_mul,one_mul] at hi
  omega

theorem apart {s h r i j : ℕ} (hs : 0<s) (hh : 1001*h≤ s) (hi : i≤ h) (hj : j≤ h)
    (hij : i<j) (ha : Split s h r i) (hb : Split s h r j) : i+8≤ j := by
  obtain ⟨x,y,hx,hy,ex,ey,a,u⟩ := ha
  obtain ⟨z,w,hz,hw,ez,ew,b,v⟩ := hb
  exact SparseSplit.spacing hij (compare hs hh hz u (close hy ey ez hs) hj rfl a)
    (compare hs hh hx v (close hw ew ex hs) hi rfl b)

/-- An arbitrary varying date in the block, or zero if none exists. -/
noncomputable def pos (s q r b : ℕ) : ℕ := by
  classical
  exact if h : ∃ i, 8*b< i ∧ i≤8*b+8 ∧ Split s (8*q) r i then h.choose else 0

theorem unique {s q r b i : ℕ} (hs : 0<s) (hh : 1001*(8*q)≤ s)
    (hb : b<q) (ha : 8*b< i) (hu : i≤8*b+8) (h : Split s (8*q) r i) :
    pos s q r b=i := by
  have hex : ∃ j, 8*b<j ∧ j≤8*b+8 ∧ Split s (8*q) r j := ⟨i,ha,hu,h⟩
  rw [pos,dif_pos hex]
  obtain ⟨a,c,d⟩ := hex.choose_spec
  rcases lt_trichotomy hex.choose i with hl|he|hl
  · have := apart hs hh (by omega) (by omega) hl d h
    omega
  · exact he
  · have := apart hs hh (by omega) (by omega) hl h d
    omega

noncomputable def bits (s q x : ℕ) : Fin q → Fin 2 :=
  fun b => ⟨shortcutOddCount (pos s q (20*x/s) b.val) x%2,by omega⟩


theorem branch {s q x y r i : ℕ} (hs : 0<s) (hh : 1001*(8*q)≤ s)
    (hx : Survives s (8*q) x) (hy : Survives s (8*q) y)
    (ex : 20*x/s=r) (ey : 20*y/s=r) (he : bits s q x=bits s q y)
    (hi : i<8*q) (hm : Mark s x i ↔ Mark s y i)
    (hc : shortcutOddCount i x=shortcutOddCount i y) :
    shortcutOddCount (i+1) x ≤ shortcutOddCount (i+1) y := by
  by_contra! hn
  have hl := hn
  rw [shortcutOddCount_succ_last,shortcutOddCount_succ_last,hc] at hl
  have hu : 5*shortcutStep^[i+1] x ≤ 16*s := by
    by_contra! h
    have := (hm.mp ⟨by omega,h⟩).1
    omega
  let b : Fin q := ⟨i/8,by omega⟩
  have hb := unique (b:=b.val) (r:=r) (i:=i+1) hs hh b.isLt
    (by unfold b;simp;omega) (by unfold b;simp;omega) ⟨y,x,hy,hx,ey,ex,hn,hu⟩
  have heq := congrArg Fin.val (congrFun he b)
  simp only [bits,ex,ey,hb] at heq
  rw [shortcutOddCount_succ_last,shortcutOddCount_succ_last,hc] at heq
  omega

theorem recover {s q x y r : ℕ} (hs : 0<s) (hh : 1001*(8*q)≤ s)
    (hx : Survives s (8*q) x) (hy : Survives s (8*q) y)
    (ex : 20*x/s=r) (ey : 20*y/s=r) (he : bits s q x=bits s q y)
    (hm : ∀ i, i<8*q → (Mark s x i ↔ Mark s y i)) (i : ℕ) (hi : i≤8*q) :
    shortcutOddCount i x = shortcutOddCount i y := by
  induction i with
  | zero => simp [shortcutOddCount]
  | succ i ih =>
    have hc := ih (by omega)
    exact le_antisymm (branch hs hh hx hy ex ey he hi (hm i hi) hc)
      (branch hs hh hy hx ey ex he.symm hi (hm i hi).symm hc.symm)

theorem bin {s h x : ℕ} (hs : 0<s) (hx : Survives s h x) (cap : 5*x≤16*s) : 20≤20*x/s ∧ 20*x/s<65 := by
  have ht := hx 0 (by omega)
  rw [iterate_zero_apply] at ht
  rw [Nat.le_div_iff_mul_le hs,Nat.div_lt_iff_lt_mul hs]
  omega


/-- A label can encode the marked dates in any way. All heights after
    the initial point are unrestricted. -/
theorem count {s q : ℕ} (hs : 0<s) (hh : 1001*(8*q)≤ s) (hw : s≤20*2^(8*q))
    {α β : Type} [Fintype α] [Fintype β] {X : α → ℕ} (hin : Injective X)
    (hx : ∀ a, Survives s (8*q) (X a)) (cap : ∀ a, 5*X a≤16*s)
    (label : α → β) (hm : ∀ a b, label a=label b → ∀ i, i<8*q →
      (Mark s (X a) i ↔ Mark s (X b) i)) :
    Fintype.card α ≤ 45*2^q*Fintype.card β := by
  let code (a : α) : (Fin 45 × (Fin q → Fin 2)) × β :=
    ((⟨20*X a/s-20,by have := bin hs (hx a) (cap a);omega⟩,bits s q (X a)),label a)
  have hc : Injective code := by
    intro a b hab
    have ha := bin hs (hx a) (cap a)
    have hb := bin hs (hx b) (cap b)
    have he := congrArg (fun z => z.1.1.val) hab
    have hf : bits s q (X a)=bits s q (X b) := congrArg (fun z => z.1.2) hab
    have hg : label a=label b := congrArg Prod.snd hab
    simp only [code] at he
    have hr : 20*X a/s=20*X b/s := by omega
    apply hin
    have eq := recover hs hh (hx a) (hx b) hr rfl hf (hm a b hg)
    rcases le_total (X a) (X b) with hl|hl
    · exact SparseWords.small_gap hs hw hl hr (SparseWords.gap hl eq)
    · exact (SparseWords.small_gap hs hw hl hr.symm
        (SparseWords.gap hl (fun i hi => (eq i hi).symm))).symm
  simpa using Fintype.card_le_of_injective _ hc

theorem force {n q : ℕ} (hn : 0<n) (hh : 1001*(8*q)≤ n) (hw : n≤20*2^(8*q))
    {α β : Type} [Fintype α] [Fintype β] {X : α → ℕ} (hin : Injective X)
    (cap : ∀ a, 5*X a≤16*n)
    (label : α → β) (hm : ∀ a b, label a=label b → ∀ i, i<8*q →
      (Mark n (X a) i ↔ Mark n (X b) i))
    (hsize : 45*2^q*Fintype.card β < Fintype.card α) :
    ∃ a, ∃ i≤8*q, shortcutStep^[i] (X a)<n := by
  by_contra! h
  exact hsize.not_ge (count hn hh hw hin h cap label hm)

theorem merge {n q : ℕ} (hn : 0<n) (hh : 1001*(8*q)≤ n) (hw : n≤20*2^(8*q))
    {α β : Type} [Fintype α] [Fintype β] {X : α → ℕ} (hin : Injective X)
    (hx : ∀ a, Linked n (X a)) (cap : ∀ a, 5*X a≤16*n)
    (label : α → β) (hm : ∀ a b, label a=label b → ∀ i, i<8*q →
      (Mark n (X a) i ↔ Mark n (X b) i))
    (hsize : 45*2^q*Fintype.card β < Fintype.card α) : MeetsSmaller n := by
  obtain ⟨a,i,_,hl⟩ := force hn hh hw hin cap label hm hsize
  by_contra hno
  exact hl.not_ge (((hx a).future i).floor hno)

#print axioms force
#print axioms merge

end CollatzConjecture.HighRise
