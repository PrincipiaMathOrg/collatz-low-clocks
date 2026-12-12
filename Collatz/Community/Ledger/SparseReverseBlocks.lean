import Collatz.Community.Ledger.Row314ReverseTernary

namespace CollatzConjecture.SparseReverseBlocks
open Row314ReverseTernary
set_option maxRecDepth 20000
set_option maxHeartbeats 750000

def width (N : ℕ) := 2^(4*N+100)
def tower (k : ℕ) := 17+243*k
def buyer (k : ℕ) := 10+144*k

def Fits (N k : ℕ) : Prop :=
  width N ∣ tower k ∧ width N ≤ tower k ∧ tower k < width N*3^(N+5)

/-- Keep a whole ternary progression while imposing the binary depth and the size test. -/
theorem impose {M A N : ℕ} (small : A<3^M) (room : M≤N) :
    ∃ r : ℕ, ∀ j<3^(N-M), Fits N (A+3^M*(r+width N*j)) := by
  let p:=width N
  let d:=3^(M+5)
  have pp : 0<p := Nat.two_pow_pos _
  have dp : 0<d := by unfold d;positivity
  have eqd : d=243*3^M := by unfold d;rw [pow_add,Nat.mul_comm];rfl
  have top : tower A<d := by rw [eqd];unfold tower;omega
  have cop : Nat.Coprime p d := ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  let a:=Nat.chineseRemainder cop 0 (tower A)
  have bin : p ∣ a.val := Nat.modEq_zero_iff_dvd.mp a.property.1
  have lt : a.val < p*d := Nat.chineseRemainder_lt_mul cop _ _ pp.ne' dp.ne'
  have tern : a.val%d=tower A := (show a.val%d=tower A%d from a.property.2).trans (Nat.mod_eq_of_lt top)
  have decomp:=Nat.mod_add_div a.val d
  rw [tern] at decomp
  refine ⟨a.val/d,?_⟩
  intro j hj
  have expansion : tower (A+3^M*(a.val/d+p*j))=a.val+p*d*j := by
    calc
      _ = tower A+d*(a.val/d)+p*d*j := by generalize a.val/d=v;unfold tower;rw [eqd];ring
      _ = _ := by rw [decomp]
  have div : p ∣ tower (A+3^M*(a.val/d+p*j)) := by
    rw [expansion];exact dvd_add bin (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  refine ⟨div,Nat.le_of_dvd (by unfold tower;omega) div,?_⟩
  change tower (A+3^M*(a.val/d+p*j))<p*3^(N+5)
  rw [expansion]
  calc
    _ < p*d*(j+1) := by rw [Nat.mul_add,Nat.mul_one];omega
    _ ≤ p*d*3^(N-M) := Nat.mul_le_mul_left _ hj
    _ = _ := by unfold d;rw [Nat.mul_assoc,←pow_add,show M+5+(N-M)=N+5 by omega]

def Prefix (H a b k : ℕ) := ∃ n, k=3^H*(a+3^b*n)

theorem reserve (H a b D : ℕ) :
    ∃ M A, H+b≤M ∧ A<3^M ∧
      ∀ j, Prefix H a b (A+3^M*j) ∧ PairSmall D (buyer (A+3^M*j)) := by
  let base := 10+144*(3^H*a)
  let stride := 144*3^(H+b)
  have unit : ¬3 ∣ base := by unfold base;omega
  obtain ⟨m,r,all⟩:=pair (by unfold stride;positivity : 0<stride) unit D
  let A:=3^H*(a+3^b*r)
  let M:=H+b+m+A
  have small : A<3^M := by
    apply lt_of_lt_of_le (Nat.lt_two_pow_self (n:=A))
    exact (Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) A).trans (Nat.pow_le_pow_right (by decide) (by unfold M;omega))
  refine ⟨M,A,by unfold M;omega,small,?_⟩
  intro j
  let v:=r+3^m*(3^A*j)
  have form : A+3^M*j=3^H*(a+3^b*v) := by
    unfold M v
    rw [pow_add,pow_add,pow_add]
    unfold A;ring
  refine ⟨⟨v,form⟩,?_⟩
  have q : buyer (A+3^M*j)=base+stride*v := by
    rw [form];unfold buyer base stride;rw [pow_add];ring
  rw [q];exact all (3^A*j)

theorem blocks (H a b D : ℕ) :
    ∃ M, H+b≤M ∧ ∀ N≥M, ∃ k₀, ∀ j<3^(N-M),
      let k:=k₀+width N*3^M*j
      Prefix H a b k ∧ Fits N k ∧ PairSmall D (buyer k) := by
  obtain ⟨M,A,large,small,all⟩:=reserve H a b D
  refine ⟨M,large,?_⟩
  intro N room
  obtain ⟨r,hits⟩:=impose small room
  refine ⟨A+3^M*r,?_⟩
  intro j hj
  have eq : A+3^M*r+width N*3^M*j=A+3^M*(r+width N*j) := by ring
  dsimp only
  rw [eq]
  exact ⟨(all _).1,hits _ hj,(all _).2⟩

#print axioms impose
#print axioms reserve
#print axioms blocks
end CollatzConjecture.SparseReverseBlocks
