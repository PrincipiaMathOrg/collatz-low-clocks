import Collatz.Community.Ledger.SparseSplit

/- At most one position in each block of eight can have different
   cumulative odd counts in a fixed initial interval. One bit at that
   position therefore suffices. No words or residue lists are built. -/
namespace CollatzConjecture.SparseWords
open Function SparseSplit
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem gap {h x y : ℕ} (hxy : x≤ y)
    (hc : ∀ i, i≤ h → shortcutOddCount i x=shortcutOddCount i y) : 2^h ∣ y-x := by
  induction h generalizing x y with
  | zero => simp
  | succ h ih =>
    have he := hc 1 (by omega)
    rw [show (1:ℕ)=0+1 by rfl,shortcutOddCount_succ_mod,shortcutOddCount_succ_mod] at he
    simp only [shortcutOddCount,zero_add] at he
    have ht : shortcutStep x≤ shortcutStep y ∧
        (2*(shortcutStep y-shortcutStep x)=y-x ∨ 2*(shortcutStep y-shortcutStep x)=3*(y-x)) := by
      rw [shortcutStep_eq_ite_mod,shortcutStep_eq_ite_mod]
      split_ifs <;> omega
    have hd := ih ht.1 (by
      intro i hi
      have := hc (i+1) (by omega)
      rw [shortcutOddCount_succ_mod,shortcutOddCount_succ_mod,he] at this
      omega)
    have d := Nat.mul_dvd_mul_left 2 hd
    rw [←pow_succ'] at d
    rcases ht.2 with hg|hg
    · rwa [hg] at d
    rw [hg] at d
    exact ((show Nat.Coprime 2 3 by decide).pow_left _).dvd_of_dvd_mul_left d

theorem step_size {s h x y i r : ℕ} (hs : 0<s) (hh : 1001*h≤ s)
    (hx : Inside s h x) (hy : Inside s h y) (ex : 20*x/s=r) (ey : 20*y/s=r)
    (hi : i≤ h) : shortcutOddCount i y ≤ shortcutOddCount i x + 1 := by
  by_contra! hc
  have hu := SparseSplit.compare hs hh hx hy (close hy ey ex hs) hi hi rfl hc
  rw [pow_succ] at hu
  linarith only [hu,Nat.zero_le (3^shortcutOddCount i x*2^i)]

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

theorem recover {s q x y r : ℕ} (hs : 0<s) (hh : 1001*(8*q)≤ s)
    (hx : Inside s (8*q) x) (hy : Inside s (8*q) y) (ex : 20*x/s=r) (ey : 20*y/s=r)
    (he : bits s q x=bits s q y) (i : ℕ) (hi : i≤8*q) :
    shortcutOddCount i x ≤ shortcutOddCount i y := by
  by_contra! hn
  have h0 : 0< i := by
    by_contra! h0
    rw [show i=0 by omega] at hn
    simp [shortcutOddCount] at hn
  let b : Fin q := ⟨(i-1)/8,by omega⟩
  have hb := unique (b:=b.val) (r:=r) (i:=i) hs hh b.isLt
    (by unfold b;simp;omega) (by unfold b;simp;omega) ⟨y,x,hy,hx,ey,ex,hn⟩
  have heq := congrArg Fin.val (congrFun he b)
  simp only [bits,ex,ey,hb] at heq
  have := step_size hs hh hy hx ey ex hi
  omega

theorem bin {s h x : ℕ} (hs : 0<s) (hx : Inside s h x) : 20≤20*x/s ∧ 20*x/s<65 := by
  have ht := hx 0 (by omega)
  rw [iterate_zero_apply] at ht
  rw [Nat.le_div_iff_mul_le hs,Nat.div_lt_iff_lt_mul hs]
  omega

theorem small_gap {s q x y : ℕ} (hs : 0<s) (hw : s≤20*2^(8*q))
    (hxy : x≤ y) (hr : 20*x/s=20*y/s) (hd : 2^(8*q) ∣ y-x) : x=y := by
  have h1 := (Nat.div_lt_iff_lt_mul hs).mp (show 20*y/s < 20*x/s+1 by omega)
  have h2 := Nat.div_mul_le_self (20*x) s
  rw [add_mul,one_mul] at h1
  by_contra h
  have := Nat.le_of_dvd (by omega : 0<y-x) hd
  omega

/-- Works for any finite collection of different starting values. -/
theorem count {s q : ℕ} (hs : 0<s) (hh : 1001*(8*q)≤ s) (hw : s≤20*2^(8*q))
    {α : Type} [Fintype α] {X : α → ℕ} (hin : Injective X)
    (hx : ∀ a, Inside s (8*q) (X a)) : Fintype.card α ≤ 45*2^q := by
  let code (a : α) : Fin 45 × (Fin q → Fin 2) :=
    (⟨20*X a/s-20,by have := bin hs (hx a);omega⟩,bits s q (X a))
  have hc : Injective code := by
    intro a b hab
    have ha := bin hs (hx a)
    have hb := bin hs (hx b)
    have he := congrArg (fun z => z.1.val) hab
    have hf : bits s q (X a)=bits s q (X b) := congrArg Prod.snd hab
    simp only [code] at he
    have hr : 20*X a/s=20*X b/s := by omega
    apply hin
    have eq : ∀ i, i≤8*q → shortcutOddCount i (X a)=shortcutOddCount i (X b) :=
      fun i hi => le_antisymm (recover hs hh (hx a) (hx b) hr rfl hf i hi)
        (recover hs hh (hx b) (hx a) rfl hr hf.symm i hi)
    rcases le_total (X a) (X b) with hl|hl
    · exact small_gap hs hw hl hr (gap hl eq)
    · exact (small_gap hs hw hl hr.symm (gap hl (fun i hi => (eq i hi).symm))).symm
  simpa using Fintype.card_le_of_injective _ hc

#print axioms count

end CollatzConjecture.SparseWords
