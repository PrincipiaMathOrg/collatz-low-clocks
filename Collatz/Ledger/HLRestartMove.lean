import Collatz.Ledger.HLRestartPads

/-!
# Moving a 2 across unit gaps

Any positive centered mass admits a right buffer of prescribed
minimum length. Moving the leading 2 across that many units yields
a common ratio with a denominator supported on 2 and 3.
-/

namespace CollatzConjecture.HLRestartMove

open HLScopeFilter HLPriority HLGridBound HLBlockRestart HLRestartAffine
open HLRestartPalette

variable {e f w : Seq} {a b m n p r t H i j : ℕ} {P : ℤ}

/-- No factorization or prime order estimate is needed. -/
theorem multiple (hp : 0<P) (H : ℕ) :
    ∃ r ≥ H, ∃ u v : ℕ, P ∣ (2:ℤ)^u*3^v*(3^r-2^r) := by
  let M := P.toNat
  have pos : 0<M := by unfold M; omega
  let h := H+1
  let L := M*h
  let X (j : ℕ) := (2:ℕ)^(L-j*h)*3^(j*h)
  let f (j : Fin (M+1)) : Fin M := ⟨X j % M,Nat.mod_lt _ pos⟩
  obtain ⟨i,j,ne,q⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simp)
  obtain ⟨a,b,lt,e⟩ : ∃ a b : Fin (M+1), a.val < b.val ∧ f a=f b := by
    rcases lt_or_gt_of_ne ne with u|u
    · exact ⟨i,j,u,q⟩
    exact ⟨j,i,u,q.symm⟩
  have l : a.val*h+h ≤ b.val*h := by
    rw [←Nat.succ_mul]
    exact Nat.mul_le_mul_right _ lt
  have hi : b.val*h ≤ L := Nat.mul_le_mul_right _ (by omega : b.val ≤ M)
  let r := b.val*h-a.val*h
  have z : X a ≡ X b [MOD M] := congrArg Fin.val e
  have t := Nat.modEq_iff_dvd.mp z
  rw [show (M:ℤ)=P by unfold M; omega] at t
  refine ⟨r,by unfold r h at *; omega,L-b.val*h,a.val*h,?_⟩
  unfold X at t
  push_cast at t
  convert t using 1
  have d : L-a.val*h=(L-b.val*h)+r := by unfold r; omega
  have y : b.val*h=a.val*h+r := by unfold r; omega
  rw [d,pow_add,show (3:ℤ)^(b.val*h)=3^(a.val*h)*3^r by rw [←pow_add,←y]]
  ring

theorem ratio (hp : 0<P) (H m : ℕ) :
    ∃ r ≥ H, ∃ a s t : ℕ, 0<a ∧
      ((2^s*3^t:ℕ):ℤ)*(2^r*P+2*3^m*(3^r-2^r)) = (a:ℤ)*(2^r*P) := by
  obtain ⟨r,lo,u,v,k,w⟩ := multiple hp H
  have kp : 0≤k := by
    have z : (2:ℤ)^r ≤ 3^r := pow_le_pow_left₀ (by decide) (by decide) _
    have nonneg : 0≤P*k := by rw [←w]; exact mul_nonneg (by positivity) (sub_nonneg.mpr z)
    exact nonneg_of_mul_nonneg_right nonneg hp
  refine ⟨r,lo,2^(u+r)*3^v+2*3^m*k.toNat,u+r,v,by positivity,?_⟩
  push_cast
  rw [Int.toNat_of_nonneg kp,pow_add]
  linear_combination (2*(3:ℤ)^m*2^r)*w

#print axioms multiple
#print axioms ratio

def tile (w : Seq) (L t : ℕ) : Seq :=
  fun i => if i<L then (if i=t then 2 else 1) else w (i-L)

theorem pulse_add (e : Seq) (i n : ℕ) :
    pulse e (i+n) = 3^n*pulse e i+2^date e i*pulse (drop e i) n := by
  unfold pulse
  rw [offset_add,date_add]
  push_cast
  rw [pow_add,pow_add]
  ring

theorem zeros (z : ∀ i<n, e i=1) : date e n=n ∧ pulse e n=0 := by
  induction n with
  | zero => simp [pulse,date,offset]
  | succ n ih =>
    obtain ⟨u,v⟩ := ih (fun i t => z i (by omega))
    rw [date,pulse_next,z n (by omega),u,v]
    simp

theorem single (p : ∀ i<n, e i=if i=t then 2 else 1) (l : t<n) :
    date e n=n+1 ∧ pulse e n=2^(t+1)*3^(n-(t+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [date,pulse_next,p n (by omega)]
    by_cases q : n=t
    · subst t
      obtain ⟨u,v⟩ := zeros (e:=e) (n:=n) (fun i h => by rw [p i (by omega),ite_eq_right (by omega)])
      rw [u,v]
      simp
      ring
    obtain ⟨u,v⟩ := ih (fun i h => p i (by omega)) (by omega)
    rw [u,v,ite_eq_right q,show n+1-(t+1)=n-(t+1)+1 by omega,pow_succ _ (n-(t+1))]
    constructor
    · omega
    ring

theorem value (w : Seq) (n : ℕ) (l : t < i) :
    date (tile w i t) (i+n) = i+1+date w n ∧
    pulse (tile w i t) (i+n) =
      3^n*(2^(t+1)*3^(i-(t+1)))+2^(i+1)*pulse w n := by
  obtain ⟨u,v⟩ := single (e:=tile w i t) (fun j h => by simp [tile,h]) l
  have s : drop (tile w i t) i=w := by funext j; simp [drop,tile]
  rw [date_add,pulse_add,s,u,v]
  exact ⟨rfl,rfl⟩

def base (w : Seq) (n : ℕ) := 2*(3:ℤ)^n+4*pulse w n

theorem base_pos (w : Seq) (n : ℕ) (u : ∀ i, 0<w i) : 0<base w n := by
  have p := pulse_nonneg u n
  unfold base
  positivity

theorem shift (p : ℕ)
    (z : (b:ℤ)*(2^r*base w n+2*3^n*(3^r-2^r))=(a:ℤ)*(2^r*base w n)) :
    Cut (center a b) (tile w (p+r+1) (p+r)) (tile w (p+r+1) p) (p+r+1+n) := by
  rw [center_cut]
  obtain ⟨t₁,v₁⟩ := value w n (by omega : p+r < p+r+1)
  obtain ⟨t₂,v₂⟩ := value w n (by omega : p < p+r+1)
  refine ⟨t₂.trans t₁.symm,?_⟩
  rw [v₁,v₂,show p+r+1-(p+1)=r by omega,Nat.sub_self]
  unfold base at z
  simp only [pow_add,pow_zero,pow_one]
  linear_combination (2:ℤ)^p*z

#print axioms single
#print axioms value
#print axioms base_pos
#print axioms shift

end CollatzConjecture.HLRestartMove
