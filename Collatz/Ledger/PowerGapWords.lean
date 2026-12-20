import Collatz.Ledger.PowerGapMass

/-!
# Reading an output prefix from two word identities

All entries are halving counts between successive odd terms. We never assume
that an output word describes a genuine orbit. The longer identity supplies
the divisibility needed for the shorter word, with one bit to spare.
-/

namespace CollatzConjecture.PowerGapWords
open PowerGapClocks PowerGapMass
open CatalanDimerPartner (Bad Least price)
set_option maxHeartbeats 4200000
set_option maxRecDepth 60000

def C : List ℕ → ℕ
  | [] => 0
  | e::w => 3^w.length + 2^e * C w

def num (w : List ℕ) (m : ℕ) := 3^w.length * m + C w

def Valid (w : List ℕ) := ∀ e ∈ w, 0 < e
instance (w : List ℕ) : Decidable (Valid w) := by unfold Valid; infer_instance

/-- The constant identity for input w and output z. The two totals can differ. -/
def Pair (A B : ℕ) (w z : List ℕ) :=
  w.length = z.length ∧ Valid z ∧
    A * num w 1 + B * 2^z.sum = B * num z 1 + A * 2^w.sum

instance (A B : ℕ) (w z : List ℕ) : Decidable (Pair A B w z) := by
  unfold Pair
  infer_instance

variable {A B e m n x y u v : ℕ} {w z t s : List ℕ} {K : Prop → Prop}

theorem Valid.length_le (h : Valid w) : w.length ≤ w.sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have p := h a (by simp)
    have k := ih (fun b l => h b (List.mem_cons_of_mem _ l))
    simp only [List.length_cons,List.sum_cons]
    omega

theorem valid (p : Walk x w u) : Valid w := by
  induction p with
  | nil => simp [Valid]
  | cons h _ ih =>
    intro e l
    rcases List.mem_cons.mp l with rfl|g
    · exact h.2.1
    exact ih e g

theorem num_cons (w : List ℕ) (m e : ℕ) :
    num (e::w) m = 3^w.length * (3*m+1) + 2^e * C w := by
  simp only [num,List.length_cons,pow_succ,C]
  ring

theorem num_append (w t : List ℕ) (x : ℕ) :
    num (w++t) x = 3^t.length * num w x + 2^w.sum * C t := by
  induction w with
  | nil => simp [num,C]
  | cons e w ih =>
    have h := ih
    unfold num at h
    rw [List.length_append,pow_add] at h
    have l : C (w++t) = 3^t.length * C w + 2^w.sum * C t := by linarith only [h]
    rw [List.cons_append,num_cons,num_cons,List.length_append,pow_add,List.sum_cons,pow_add,l]
    ring

theorem num_step (w : List ℕ) (h : 3*m+1=2^e*n) :
    num (e::w) m = 2^e * num w n := by
  rw [num_cons,h,num]
  ring

theorem num_walk (p : Walk x w u) : num w x = mass w u := by
  induction p with
  | nil => simp [num,C,mass]
  | cons h _ ih =>
    rw [num_step _ h.2.2.1,ih]
    simp only [mass,List.sum_cons,pow_add,mul_assoc]

private theorem head (h : 0 < e) (b : 2^e ∣ num (e::w) m) :
    m%2=1 ∧ ∃ n, 3*m+1 = 2^e*n := by
  rw [num_cons] at b
  have cop : Nat.Coprime (2^e) (3^w.length) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have d : 2^e ∣ 3*m+1 :=
    cop.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr b)
  have a : 2 ∣ 3*m+1 := dvd_trans (dvd_pow_self _ h.ne') d
  exact ⟨by omega,d⟩

/-- Read all of z and the parity of its endpoint. No gap from the tail is needed. -/
theorem read (l : Valid (z++t)) (g : t ≠ [])
    (h : 2^(z.sum+1) ∣ num (z++t) n) : ∃ v, Walk n z v ∧ v%2 = 1 := by
  induction z generalizing n with
  | nil =>
    cases t with
    | nil => contradiction
    | cons a t =>
      simp only [List.nil_append,List.sum_nil,zero_add,pow_one] at l h
      have p := l a (by simp)
      have co : Nat.Coprime 2 (3^t.length) :=
        (by decide : Nat.Coprime 2 3).pow_right _
      rw [num_cons] at h
      have d : 2 ∣ 2^a * C t := dvd_mul_of_dvd_left (dvd_pow_self _ p.ne') _
      have b : 2 ∣ 3*n+1 := co.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_left d).mpr h)
      exact ⟨n,.nil _,by omega⟩
  | cons a z ih =>
    rw [List.cons_append,List.sum_cons,add_assoc,pow_add] at h
    rw [List.cons_append] at l
    have p := l a (by simp)
    obtain ⟨o,b,r⟩ := head p (dvd_trans (dvd_mul_right _ _) h)
    rw [num_step _ r] at h
    obtain ⟨v,d,f⟩ := ih (fun e he => l e (List.mem_cons_of_mem a he))
      (Nat.dvd_of_mul_dvd_mul_left (by positivity) h)
    have ob : b%2 = 1 := by
      cases d with
      | nil => exact f
      | cons y _ => exact y.1
    exact ⟨v,.cons ⟨o,p,r,ob⟩ d,f⟩

/-- A positive numerator form of the centered relation at the next cut. -/
theorem Pair.shift (p : Pair A B w z) (h : A*m+B=B*n+A)
    (d : Walk m w u) :
    A * mass w u + B * 2^z.sum = B * num z n + A * 2^w.sum := by
  rw [← num_walk d]
  have l := p.2.2
  unfold num at l ⊢
  rw [p.1] at l ⊢
  linarith only [l,congrArg (3^z.length * ·) h]

theorem Pair.divides (p : Pair A B w z) (h : A*m+B=B*n+A)
    (co : Nat.Coprime 2 B) (d : Walk m w u) (l : e ≤ w.length) :
    2^e ∣ num z n := by
  have i := p.shift h d
  have r : 2^e ∣ 2^w.sum := pow_dvd_pow _ (l.trans (valid d).length_le)
  have b : 2^e ∣ 2^z.sum := pow_dvd_pow _ ((l.trans_eq p.1).trans p.2.1.length_le)
  apply (co.pow_left e).dvd_of_dvd_mul_left
  apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right r A)).mpr
  rw [← i]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left r u) A) (dvd_mul_of_dvd_right b B)

/-- The extended match need not use the same input cutting times. -/
def Extended (A B m : ℕ) (z : List ℕ) :=
  ∃ (w t : List ℕ) (u : ℕ), z.sum < w.length ∧ Walk m w u ∧ Pair A B w (z++t)

theorem read_long (h : A*m+B=B*n+A) (co : Nat.Coprime 2 B)
    (l : Extended A B m z) : ∃ v, Walk n z v ∧ v%2 = 1 := by
  obtain ⟨w,t,u,i,r,p⟩ := l
  have g : t ≠ [] := by
    rintro rfl
    have k := p.2.1.length_le
    have j := p.1
    simp only [List.append_nil] at k j
    omega
  exact read p.2.1 g (p.divides h co r i)

#print axioms num_append
#print axioms num_walk
#print axioms read
#print axioms Pair.shift
#print axioms Pair.divides
#print axioms read_long

end CollatzConjecture.PowerGapWords
