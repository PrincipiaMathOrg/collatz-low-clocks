import Collatz.Community.Ledger.ThreeHeightSixGateCertificates
namespace CollatzConjecture.WalletTernaryBranch
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048

def owner (v : ℕ) := 2098+2304*v
def clock : Fin 3 → ℕ | 0 => 43 | 1 => 41 | _ => 42
def start : Fin 3 → ℕ | 0 => 4981936895614 | 1 => 952854918782 | _ => 3206129006206
def finish : Fin 3 → ℕ | 0 => 12956972612379 | 1 => 9912702906460 | _ => 16676937743528
abbrev block := 3^28
def input (i : Fin 3) (k : ℕ) := start i+2^(clock i)*k
def output (i : Fin 3) (k : ℕ) := finish i+block*k
def form (a s : ℕ) : Form := ⟨owner a,2304*s⟩
def old (i : Fin 3) := form (start i) (2^(clock i))
def newForm (i : Fin 3) := form (finish i) block

def Valid (i : Fin 3) : Prop :=
  start i<2^(clock i) ∧ finish i<block ∧ finish i%3=i.val ∧
  2*owner (start i)≤owner (finish i) ∧ 2*2^(clock i)≤block ∧
  2^(8+clock i)∣(old i).slope ∧ 2^(8+clock i)∣(upper (old i)).slope ∧
  2^8∣(newForm i).slope ∧ 2^8∣(upper (newForm i)).slope ∧
  endpoint (old i) (8+clock i)=endpoint (newForm i) 8 ∧
  endpoint (upper (old i)) (8+clock i)=endpoint (upper (newForm i)) 8
instance (i : Fin 3) : Decidable (Valid i) := by unfold Valid;infer_instance
theorem valid (i : Fin 3) : Valid i := by fin_cases i <;> decide +kernel

private theorem eval_form (a s k : ℕ) : value (form a s) k=owner (a+s*k) := by
  unfold value form owner; dsimp;ring

theorem transfer (i : Fin 3) (k : ℕ) :
    2*owner (input i k)≤owner (output i k) ∧
    shortcutStep^[8+clock i] (owner (input i k))=shortcutStep^[8] (owner (output i k)) ∧
    shortcutStep^[8+clock i] (9*owner (input i k)-1)=shortcutStep^[8] (9*owner (output i k)-1) := by
  obtain ⟨_,_,_,p,q,l,h,l',h',a,b⟩ := valid i
  have lo := congrArg (fun f => value f k) a
  have hi := congrArg (fun f => value f k) b
  rw [←endpoint_value _ _ _ l,←endpoint_value _ _ _ l'] at lo
  rw [←endpoint_value _ _ _ h,←endpoint_value _ _ _ h',
    upper_value _ _ (by unfold old form owner;dsimp;omega),
    upper_value _ _ (by unfold newForm form owner;dsimp;omega)] at hi
  refine ⟨?_,?_,?_⟩
  · unfold input output owner at *
    nlinarith [Nat.mul_le_mul_right (2304*k) q]
  · simpa only [old,newForm,eval_form,input,output] using lo
  · simpa only [old,newForm,eval_form,input,output] using hi

inductive Path : List (Fin 3) → ℕ → ℕ → Prop
| nil (v) : Path [] v v
| step {w v} (i : Fin 3) (k : ℕ) (prior : Path w v (input i k)) : Path (i::w) v (output i k)

def clocks (w : List (Fin 3)) := (w.map clock).sum

theorem follows {w v y} (path : Path w v y) :
    2^w.length*owner v ≤ owner y ∧
    shortcutStep^[8+clocks w] (owner v)=shortcutStep^[8] (owner y) ∧
    shortcutStep^[8+clocks w] (9*owner v-1)=shortcutStep^[8] (9*owner y-1) := by
  induction path with
  | nil v => simp [clocks]
  | @step w v i k _ ih =>
    obtain ⟨P,L,H⟩ := ih
    obtain ⟨p,l,h⟩ := transfer i k
    have C : 8+clocks (i::w)=clock i+(8+clocks w) := by simp [clocks];omega
    have K : 8+clock i=clock i+8 := by omega
    rw [K,Function.iterate_add_apply] at l h
    rw [C]
    refine ⟨by simpa [List.length_cons,pow_succ,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using (Nat.mul_le_mul_left 2 P).trans p,?_,?_⟩
    · rw [Function.iterate_add_apply,L];exact l
    · rw [Function.iterate_add_apply,H];exact h

theorem place (i : Fin 3) {t a : ℕ} (ha : a<3^t) :
    ∃ b<3^(28+t), ∀ z,∃ k, input i k%3^t=a ∧ output i k=b+3^(28+t)*z := by
  let n := 2^(clock i)
  let M := 3^t
  have cp : Nat.Coprime n M := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  let u := Nat.chineseRemainder cp (start i) a
  have lim := Nat.chineseRemainder_lt_mul cp (start i) a (by dsimp [n];positivity) (by dsimp [M];positivity)
  have r : u.val%n=start i := Eq.trans u.property.1 (Nat.mod_eq_of_lt (valid i).1)
  have s : u.val%M=a := Eq.trans u.property.2 (Nat.mod_eq_of_lt ha)
  let j := u.val/n
  have f : start i+n*j=u.val := by simpa only [j,r] using Nat.mod_add_div u.val n
  have bound : j<M := (Nat.div_lt_iff_lt_mul (by dsimp [n];positivity)).2 (by simpa [u,Nat.mul_comm] using lim)
  refine ⟨finish i+block*j,?_,fun z => ⟨j+M*z,?_,?_⟩⟩
  · rw [pow_add]
    exact (Nat.add_lt_add_right (valid i).2.1 _).trans_le (by
      calc
        block+block*j = block*(j+1) := by ring
        _ ≤ block*M := Nat.mul_le_mul_left block (Nat.succ_le_of_lt bound))
  · change (start i+n*(j+M*z))%M=a
    rw [show start i+n*(j+M*z)=u.val+(n*z)*M by rw [←f];ring]
    simpa using s
  · unfold output;rw [pow_add];dsimp [M];ring

theorem family (w : List (Fin 3)) {a t : ℕ} (ha : a<3^t) :
    ∃ b<3^(28*w.length+t), ∀ z, ∃ v, v%3^t=a ∧ Path w v (b+3^(28*w.length+t)*z) := by
  induction w with
  | nil =>
    refine ⟨a,by simpa using ha,fun z=>⟨a+3^t*z,by simp [Nat.add_mod,Nat.mod_eq_of_lt ha],by simp [Path.nil]⟩⟩
  | cons i w ih =>
    obtain ⟨b,hb,all⟩ := ih
    obtain ⟨e,he,each⟩ := place i hb
    have E : 28*(i::w).length+t=28+(28*w.length+t) := by simp;omega
    rw [E];refine ⟨e,he,fun z=>?_⟩
    obtain ⟨k,md,eq⟩ := each z
    obtain ⟨v,r,p⟩ := all (input i k/3^(28*w.length+t))
    have atK := Nat.mod_add_div (input i k) (3^(28*w.length+t))
    rw [md] at atK;rw [atK] at p
    exact ⟨v,r,eq ▸ Path.step i k p⟩

private theorem unique_word {w h : List (Fin 3)} {v u y z} (p : Path w v y) (q : Path h u z)
    (len : w.length=h.length) (last : y=z) : w=h := by
  induction p generalizing h u z with
  | nil v =>
    have empty : h=[] := List.length_eq_zero_iff.mp (by simpa using len.symm)
    exact empty.symm
  | @step w v i k p ih =>
    cases q with
    | nil => simp at len
    | @step s _ j k' q =>
      have color (a : Fin 3) (n : ℕ) : output a n%3=a.val := by
        unfold output
        rw [Nat.add_mod,Nat.mul_mod,show block%3=0 by decide,zero_mul,Nat.zero_mod,Nat.add_zero,(valid a).2.2.1,Nat.mod_eq_of_lt a.isLt]
      have same : i=j := Fin.ext (by rw [←color i k,←color j k',last])
      subst j
      have inj : k=k' := by exact Nat.eq_of_mul_eq_mul_left (show 0<block by decide) (Nat.add_left_cancel last)
      subst k'
      exact congrArg (i::·) (ih q (by simpa using len) rfl)

theorem distinct {w h : List (Fin 3)} {v u y} (p : Path w v y) (q : Path h u y)
    (len : w.length=h.length) : w=h := unique_word p q len rfl

#print axioms transfer
#print axioms follows
#print axioms family
#print axioms distinct
end CollatzConjecture.WalletTernaryBranch
