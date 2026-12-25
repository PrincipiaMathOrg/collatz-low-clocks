import Collatz.Community.Ledger.BankOriginalPurchases
import Collatz.Community.Ledger.BankTernarySeparation

namespace CollatzConjecture.BankCRTKeys
open BankOriginalPurchases BankExitWords
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

abbrev Slot := Bool × Fin 3
def n (s : Slot) : ℕ := if s.1 then 14 else 15
def k (i : Fin 5) (s : Slot) := phase (families i) (n s) s.2.val
def idx (i : Fin 5) (s : Slot) : Fin 7 :=
  if s.1 then
    if (families i).gap = 2 then ⟨3+s.2.val,by omega⟩
    else ⟨4+s.2.val,by omega⟩
  else ⟨s.2.val,by omega⟩

def factor (f : Family) : ℕ := 1024*3^(f.w+f.base)
def common (f : Family) : ℕ := 2^(f.base+42)*(f.a-3^f.w)
def mult (i : Fin 5) (s : Slot) : ℕ := 2^(5-BankTernarySeparation.q (idx i s))
def raw (i : Fin 5) (s : Slot) (a : ℕ) :=
  BankTernarySeparation.base (idx i s) + BankTernarySeparation.scale (idx i s)*8*a

def correct (i : Fin 5) (s : Slot) : Prop :=
  let f := families i
  let j := k i s
  let m := mult i s
  m*num f j = 2^(f.h+f.base+42) ∧
  m*(lo f j (n s) 0 + den f j (n s)*C) =
    common f + factor f*(2*BankTernarySeparation.base (idx i s)) ∧
  m*slope f j = factor f*(2*(BankTernarySeparation.scale (idx i s)*8)) ∧
  factor f * BankTernarySeparation.M ∣ m*(den f j (n s)*M)

instance (i : Fin 5) (s : Slot) : Decidable (correct i s) := by
  unfold correct
  dsimp only
  infer_instance

theorem coeffs : ∀ i s, correct i s := by decide +kernel
theorem inj : ∀ i s t, idx i s = idx i t → s=t := by decide +kernel

def Hit (i : Fin 5) (s : Slot) (a z : ℕ) :=
  CRT (families i) (k i s) (n s) a z

theorem transfer {i s a z} (h : Hit i s a z) :
    let f := families i
    2^(f.h+f.base+42)*buyer f z ≡ common f + factor f*(2*raw i s a)
      [MOD factor f*BankTernarySeparation.M] := by
  let f := families i
  obtain ⟨e,b,c,d⟩ := coeffs i s
  have H := (Nat.ModEq.mul_left' (mult i s) h).of_dvd d
  rw [← mul_assoc, e] at H
  have E : mult i s*(lo f (k i s) (n s) a + den f (k i s) (n s)*C) =
      common f + factor f*(2*raw i s a) := by
    rw [lo_eq,add_right_comm,mul_add, b,← mul_assoc (mult i s) (slope f (k i s)),c]
    unfold raw
    ring
  rw [E] at H
  exact H

private theorem unscale {c g m x y : ℕ} (hg : 0 < g)
    (h : c+g*x ≡ c+g*y [MOD g*m]) : x ≡ y [MOD m] := by
  have h' : g*x ≡ g*y [MOD g*m] := by
    rw [← ZMod.natCast_eq_natCast_iff] at h ⊢
    simpa only [Nat.cast_add,add_right_inj] using h
  unfold Nat.ModEq at h'
  rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at h'
  exact Nat.eq_of_mul_eq_mul_left hg h'

private theorem halve {m u x y : ℕ} (j : u*2 ≡ 1 [MOD m])
    (e : 2*x ≡ 2*y [MOD m]) : x ≡ y [MOD m] := by
  have E := e.mul_left u
  rw [← mul_assoc,← mul_assoc] at E
  simpa only [one_mul] using ((j.mul_right x).symm.trans E).trans (j.mul_right y)

private theorem inv_two : 25015772549499854*2 ≡ 1 [MOD BankTernarySeparation.M] := by
  decide +kernel

theorem cancel {f : Family} {x y : ℕ}
    (h : common f + factor f*(2*x) ≡ common f + factor f*(2*y)
      [MOD factor f*BankTernarySeparation.M]) :
    x ≡ y [MOD BankTernarySeparation.M] := by
  exact halve inv_two (unscale (show 0 < factor f by unfold factor; positivity) h)

def words (s : Slot) := if s.1 then words14 else words15

theorem member {s : Slot} {a : ℕ} (h : a ∈ words s) :
    (n s=15 ∧ a ∈ words15) ∨ (n s=14 ∧ a ∈ words14) := by
  unfold words at h
  split at h
  · exact .inr ⟨by simp [n, *],h⟩
  · exact .inl ⟨by simp [n, *],h⟩

theorem disjoint {i s t a b z} (ha : a ∈ words s) (hb : b ∈ words t)
    (x : Hit i s a z) (y : Hit i t b z) : s=t ∧ a=b := by
  have eq := cancel ((transfer x).symm.trans (transfer y))
  have A := (BankWordTransport.exits (member ha)).1
  have B := (BankWordTransport.exits (member hb)).1
  obtain ⟨h,e⟩ := BankTernarySeparation.separate (idx i s) (idx i t) a b A B eq
  exact ⟨inj i s t h,e⟩

/-- Injectivity in the original purchase parameters. -/
theorem unique {i : Fin 5} {p q a b z : ℕ} {u v : Fin 3}
    (ha : (p=15 ∧ a ∈ words15) ∨ (p=14 ∧ a ∈ words14))
    (hb : (q=15 ∧ b ∈ words15) ∨ (q=14 ∧ b ∈ words14))
    (x : CRT (families i) (phase (families i) p u.val) p a z)
    (y : CRT (families i) (phase (families i) q v.val) q b z) :
    p=q ∧ a=b ∧ u=v := by
  have pack : ∀ {r c : ℕ} (t : Fin 3),
      (r=15 ∧ c ∈ words15) ∨ (r=14 ∧ c ∈ words14) →
      ∃ s : Slot, n s = r ∧ s.2 = t ∧ c ∈ words s := by
    intro r c t mem
    rcases mem with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact ⟨(false,t),rfl,rfl,h⟩
    · exact ⟨(true,t),rfl,rfl,h⟩
  obtain ⟨s,rfl,rfl,hs⟩ := pack u ha
  obtain ⟨t,rfl,rfl,ht⟩ := pack v hb
  obtain ⟨rfl,e⟩ := disjoint (i:=i) (z:=z) hs ht x y
  exact ⟨rfl,e,rfl⟩

#print axioms disjoint
#print axioms unique
end CollatzConjecture.BankCRTKeys
