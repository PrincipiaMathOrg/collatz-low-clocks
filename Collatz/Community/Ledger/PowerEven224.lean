import Collatz.Community.Ledger.PowerReprice224
/-!
# Price at the 1108 residue modulo 2304
The odd half of the fourth-height table is never needed here.
-/
namespace CollatzConjecture.PowerEven224
open Row314CriticalTransfer (Inv)
open Row314PositiveFloor (Pool)
open PowerReprice224 (coin rate Fits spend)
open Row224HeightFourCover (cap deny)
open LowRowAffineCover (Leaf)
open ThreeHeightSixGateCertificates (Form Gate value connects Avoids Safe safe_at)
open ThreeLowPairRank (Q)
open private book checked accepts covers from Collatz.Community.Ledger.Row224HeightFourCover
open private endpoints_labels mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxHeartbeats 100000000
set_option maxRecDepth 105000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {R d b : ℕ} {f g x y : Form} {gs : List Gate} {a : Gate}

def Third (f g : Form) (d : ℕ) : Prop :=
  g.constant%576=244 ∧ g.slope%576=0 ∧
    (List.range 16).all (fun k => decide (Fits f g (rate k) d ∨
      Avoids g.constant g.slope 9216 (244+576*k)))=true

instance (f g : Form) (d : ℕ) : Decidable (Third f g d) := by
  unfold Third
  infer_instance

theorem third (inv : Inv P) (pool : Pool P R) (ok : Third f g d)
    (u : ℕ) (cash : coin*(d*value f u) < R) : Q P (value g u) := by
  obtain ⟨row,stride,h⟩:=ok
  have entry:=mod_val g u _ _ row stride
  obtain ⟨t,e⟩ : ∃ t, value g u=244+576*t := ⟨value g u/576,by omega⟩
  have a:=of_decide_eq_true (List.all_eq_true.mp h (t%16)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  have fit : Fits f g (rate (t%16)) d := by
    rcases a with v|skip
    · exact v
    have eq : (value g u)%9216=244+576*(t%16) := by omega
    exact (avoids_at skip u eq).elim
  have bound:=spend fit u cash
  rw [e] at bound ⊢
  exact PowerReprice224.three inv pool bound

def Physical (f g : Form) (d : ℕ) : Prop :=
  g.constant%288=82 ∧ g.slope%288=0 ∧ Safe g ∧ Fits f g (2^32) d

instance (f g : Form) (d : ℕ) : Decidable (Physical f g d) := by
  unfold Physical
  infer_instance

theorem physical (inv : Inv P) (pool : Pool P R) (ok : Physical f g d)
    (u : ℕ) (cash : coin*(d*value f u) < R) : Q P (value g u) := by
  obtain ⟨r,m,s,h⟩:=ok
  have tag:=mod_val g u _ _ r m
  have live:=ThreeRow224Price.live_of_cheap (safe_at s u).1 (.inr tag)
  apply Row314PhysicalTariff.pay inv pool live tag
  apply lt_of_le_of_lt _ (spend h u cash)
  unfold coin
  rw [Nat.mul_assoc Row314CostedPointed.K,←Nat.mul_assoc (2^519),
    show (2:ℕ)^519*2^32=2^551 by decide +kernel]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Row314PhysicalTariff.high _))

abbrev cost : ℕ := 7*2^108

def Rated (f : Form) (a : Gate) : Prop :=
  0 < a.form.constant ∧ 2^a.clocks ∣ a.form.slope ∧
    (Third f a.form cost ∨ Physical f a.form cost)

instance (f : Form) (a : Gate) : Decidable (Rated f a) := by
  unfold Rated
  infer_instance

def Good (l : Leaf) :=
  let s:=l.source 1108 1152
  decide (Avoids s.constant s.slope 2304 1108) ||
    l.gates.all (fun a => decide (Rated s a))

theorem valid : book.all Good=true := by decide +kernel

theorem gate (inv : Inv P) (pool : Pool P R) (ok : Rated f a) (u : ℕ)
    (cash : coin*(cost*value f u) < R) : P (value a.entry u) ↔ P (value a.exit u) := by
  obtain ⟨pos,dvd,p⟩:=ok
  have pay : Q P (value a.form u) := p.elim
    (fun t => third inv pool t u cash) (fun t => physical inv pool t u cash)
  obtain ⟨l,h⟩:=endpoints_labels inv (k:=u) pos dvd
  have j:=l.symm.trans (pay.trans h)
  cases r : a.backwards
  · simpa [Gate.entry,Gate.exit,r] using j
  · simpa [Gate.entry,Gate.exit,r] using j.symm

theorem path (inv : Inv P) (pool : Pool P R)
    (costs : gs.all (fun g => decide (Rated f g))=true)
    (wire : connects x gs y=true) (u : ℕ) (cash : coin*(cost*value f u) < R) :
    P (value x u) ↔ P (value y u) := by
  induction gs generalizing x with
  | nil => rw [show x=y from of_decide_eq_true wire]
  | cons g gs ih =>
    obtain ⟨price,tail⟩:=Bool.and_eq_true_iff.mp costs
    obtain ⟨left,rest⟩:=Bool.and_eq_true_iff.mp wire
    rw [show x=g.entry from of_decide_eq_true left]
    exact (gate inv pool (of_decide_eq_true price) u cash).trans (ih tail rest)

theorem four (inv : Inv P) (pool : Pool P R) (row : b%2304=1108)
    (room : coin*(cost*b) < R) : Q P b := by
  obtain ⟨t,rfl⟩ : ∃ t, b=1108+1152*t := ⟨b/1152,by omega⟩
  have mem : t%1296 ∈ List.range 1296 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hit : accepts (t%1296)=true := List.all_eq_true.mp covers _ mem
  obtain ⟨l,inBook,phase⟩:=List.any_eq_true.mp hit
  obtain ⟨ok,dvd⟩:=of_decide_eq_true (List.all_eq_true.mp checked l inBook)
  have good:=Bool.or_eq_true_iff.mp (show decide (Avoids (l.source 1108 1152).constant
    (l.source 1108 1152).slope 2304 1108) ||
      l.gates.all (fun a => decide (Rated (l.source 1108 1152) a)) = true
    from List.all_eq_true.mp valid l inBook)
  have ph : (t%1296)%l.period=l.seed := of_decide_eq_true phase
  rw [Nat.mod_mod_of_dvd t dvd] at ph
  let u:=t/l.period
  have sum : l.seed+l.period*u=t := by simpa only [u,ph] using Nat.mod_add_div t l.period
  have formula : value (l.source 1108 1152) u=1108+1152*t := by
    change 1108+1152*l.seed+(1152*l.period)*u=_
    rw [←sum]
    ring
  have costs : l.gates.all (fun a => decide (Rated (l.source 1108 1152) a))=true := by
    rcases good with skip|yes
    · exact (avoids_at (of_decide_eq_true skip) u (show
        value (l.source 1108 1152) u%2304=1108 by rw [formula];exact row)).elim
    exact yes
  obtain ⟨p,k,_,wire⟩:=ok
  rw [←formula] at room ⊢
  obtain ⟨low,high⟩:=endpoints_labels inv (k:=u) p k
  exact low.trans ((path inv pool costs wire u room).trans high.symm)

#print axioms third
#print axioms physical
#print axioms valid
#print axioms gate
#print axioms path
#print axioms four
end CollatzConjecture.PowerEven224
