import Mathlib
namespace CollatzConjecture.WalletTwoPlaceScreen
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
structure Row where
  z : ℕ
  g : ℕ
  p : ℕ
  q : ℕ
  entry : ℕ
  odds : ℕ
deriving Repr, DecidableEq
def A : ℕ:=615426759683765174224081259
def numerator (z : ℕ) := A+2^78*z
def rows : List Row :=
[⟨68,17,11,7,2,0⟩,⟨112,5,3,2,6,1⟩,⟨182,17,11,7,5,1⟩,⟨196,17,11,7,13,6⟩,⟨272,17,11,7,4,0⟩,⟨368,17,11,7,6,1⟩,⟨496,17,11,7,8,2⟩]

/-- False exactly when the finite first-hit table encounters a compatible signed label or exhausts its time budget. -/
def avoids (r : Row) (Q D E : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
| 0,_,_,_ => false
| k+1,x,i,o =>
  if x=0 then true else if x=Q ∨ x=5*Q ∨ x=17*Q then
    decide (x≠r.g*Q ∨ r.p*o+r.q*(r.entry+78+D) ≠ r.q*i+r.p*(r.odds+E))
  else if x%2=0 then avoids r Q D E k (x/2) (i+1) o
  else avoids r Q D E k ((3*x-Q)/2) (i+1) (o+1)

def exponents (r : Row) (n D sum : ℕ) : ℕ → ℕ → ℕ → Bool
| 0,_,_ =>true
| k+1,E,Q =>
  if sum≤n*Q then true else
    (decide (2^(78+D)*3^21>2^28*Q) || avoids r Q D E 140 (sum-n*Q) 0 0) &&
      exponents r n D sum k (E+1) (3*Q)

def parities (r : Row) (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
| 0,_,_,_ =>false
| k+1,D,x,o =>
  if 2^(78+D)*x*3^21 ≥ 2^28*3^o*numerator r.z then true else
    exponents r n D (2^D*numerator r.z) 49 57 (3^57) &&
      if x%2=0 then parities r n k (D+1) (x/2) o
      else parities r n k (D+1) ((3*x+1)/2) (o+1)

def checked (r : Row) (n : ℕ) : Bool :=
  decide (n=0 ∨ n*2^78*3^21 ≥ 2^28*numerator r.z) || parities r n 76 0 n 0

def valid (r : Row) : Bool :=
  decide (numerator r.z < 3^57 ∧ 2^74*numerator r.z < 3^106 ∧
    65*2^78*3^21≥2^28*numerator r.z) && (List.range 65).all (checked r)

private theorem v0_0 : ((List.range 8).map (fun x=>0+x)).all (checked ⟨68,17,11,7,2,0⟩)=true :=by decide +kernel
private theorem v0_8 : ((List.range 8).map (fun x=>8+x)).all (checked ⟨68,17,11,7,2,0⟩)=true :=by decide +kernel
private theorem v0_16 : ((List.range 8).map (fun x=>16+x)).all (checked ⟨68,17,11,7,2,0⟩)=true :=by decide +kernel
private theorem v0_24 : ((List.range 8).map (fun x=>24+x)).all (checked ⟨68,17,11,7,2,0⟩)=true :=by decide +kernel
private theorem v0_32 : ((List.range 8).map (fun x=>32+x)).all (checked ⟨68,17,11,7,2,0⟩)=true :=by decide +kernel
private theorem v0_40 : ((List.range 8).map (fun x=>40+x)).all (checked ⟨68,17,11,7,2,0⟩)=true :=by decide +kernel
private theorem v0_48 : ((List.range 8).map (fun x=>48+x)).all (checked ⟨68,17,11,7,2,0⟩)=true :=by decide +kernel
private theorem v0_56 : ((List.range 8).map (fun x=>56+x)).all (checked ⟨68,17,11,7,2,0⟩)=true :=by decide +kernel
private theorem v0_64 : ((List.range 1).map (fun x=>64+x)).all (checked ⟨68,17,11,7,2,0⟩)=true :=by decide +kernel
private theorem r0 : valid ⟨68,17,11,7,2,0⟩=true :=by
  unfold valid
  apply Bool.and_eq_true_iff.mpr; refine ⟨by decide +kernel,?_⟩
  have split : List.range 65=((List.range 8).map (fun x=>0+x)) ++ ((List.range 8).map (fun x=>8+x)) ++ ((List.range 8).map (fun x=>16+x)) ++ ((List.range 8).map (fun x=>24+x)) ++ ((List.range 8).map (fun x=>32+x)) ++ ((List.range 8).map (fun x=>40+x)) ++ ((List.range 8).map (fun x=>48+x)) ++ ((List.range 8).map (fun x=>56+x)) ++ ((List.range 1).map (fun x=>64+x)) :=by decide +kernel
  rw [split]
  simp only [List.all_append,v0_0,v0_8,v0_16,v0_24,v0_32,v0_40,v0_48,v0_56,v0_64,Bool.and_self]
private theorem v1_0 : ((List.range 8).map (fun x=>0+x)).all (checked ⟨112,5,3,2,6,1⟩)=true :=by decide +kernel
private theorem v1_8 : ((List.range 8).map (fun x=>8+x)).all (checked ⟨112,5,3,2,6,1⟩)=true :=by decide +kernel
private theorem v1_16 : ((List.range 8).map (fun x=>16+x)).all (checked ⟨112,5,3,2,6,1⟩)=true :=by decide +kernel
private theorem v1_24 : ((List.range 8).map (fun x=>24+x)).all (checked ⟨112,5,3,2,6,1⟩)=true :=by decide +kernel
private theorem v1_32 : ((List.range 8).map (fun x=>32+x)).all (checked ⟨112,5,3,2,6,1⟩)=true :=by decide +kernel
private theorem v1_40 : ((List.range 8).map (fun x=>40+x)).all (checked ⟨112,5,3,2,6,1⟩)=true :=by decide +kernel
private theorem v1_48 : ((List.range 8).map (fun x=>48+x)).all (checked ⟨112,5,3,2,6,1⟩)=true :=by decide +kernel
private theorem v1_56 : ((List.range 8).map (fun x=>56+x)).all (checked ⟨112,5,3,2,6,1⟩)=true :=by decide +kernel
private theorem v1_64 : ((List.range 1).map (fun x=>64+x)).all (checked ⟨112,5,3,2,6,1⟩)=true :=by decide +kernel
private theorem r1 : valid ⟨112,5,3,2,6,1⟩=true :=by
  unfold valid
  apply Bool.and_eq_true_iff.mpr; refine ⟨by decide +kernel,?_⟩
  have split : List.range 65=((List.range 8).map (fun x=>0+x)) ++ ((List.range 8).map (fun x=>8+x)) ++ ((List.range 8).map (fun x=>16+x)) ++ ((List.range 8).map (fun x=>24+x)) ++ ((List.range 8).map (fun x=>32+x)) ++ ((List.range 8).map (fun x=>40+x)) ++ ((List.range 8).map (fun x=>48+x)) ++ ((List.range 8).map (fun x=>56+x)) ++ ((List.range 1).map (fun x=>64+x)) :=by decide +kernel
  rw [split]
  simp only [List.all_append,v1_0,v1_8,v1_16,v1_24,v1_32,v1_40,v1_48,v1_56,v1_64,Bool.and_self]
private theorem v2_0 : ((List.range 8).map (fun x=>0+x)).all (checked ⟨182,17,11,7,5,1⟩)=true :=by decide +kernel
private theorem v2_8 : ((List.range 8).map (fun x=>8+x)).all (checked ⟨182,17,11,7,5,1⟩)=true :=by decide +kernel
private theorem v2_16 : ((List.range 8).map (fun x=>16+x)).all (checked ⟨182,17,11,7,5,1⟩)=true :=by decide +kernel
private theorem v2_24 : ((List.range 8).map (fun x=>24+x)).all (checked ⟨182,17,11,7,5,1⟩)=true :=by decide +kernel
private theorem v2_32 : ((List.range 8).map (fun x=>32+x)).all (checked ⟨182,17,11,7,5,1⟩)=true :=by decide +kernel
private theorem v2_40 : ((List.range 8).map (fun x=>40+x)).all (checked ⟨182,17,11,7,5,1⟩)=true :=by decide +kernel
private theorem v2_48 : ((List.range 8).map (fun x=>48+x)).all (checked ⟨182,17,11,7,5,1⟩)=true :=by decide +kernel
private theorem v2_56 : ((List.range 8).map (fun x=>56+x)).all (checked ⟨182,17,11,7,5,1⟩)=true :=by decide +kernel
private theorem v2_64 : ((List.range 1).map (fun x=>64+x)).all (checked ⟨182,17,11,7,5,1⟩)=true :=by decide +kernel
private theorem r2 : valid ⟨182,17,11,7,5,1⟩=true :=by
  unfold valid
  apply Bool.and_eq_true_iff.mpr; refine ⟨by decide +kernel,?_⟩
  have split : List.range 65=((List.range 8).map (fun x=>0+x)) ++ ((List.range 8).map (fun x=>8+x)) ++ ((List.range 8).map (fun x=>16+x)) ++ ((List.range 8).map (fun x=>24+x)) ++ ((List.range 8).map (fun x=>32+x)) ++ ((List.range 8).map (fun x=>40+x)) ++ ((List.range 8).map (fun x=>48+x)) ++ ((List.range 8).map (fun x=>56+x)) ++ ((List.range 1).map (fun x=>64+x)) :=by decide +kernel
  rw [split]
  simp only [List.all_append,v2_0,v2_8,v2_16,v2_24,v2_32,v2_40,v2_48,v2_56,v2_64,Bool.and_self]
private theorem v3_0 : ((List.range 8).map (fun x=>0+x)).all (checked ⟨196,17,11,7,13,6⟩)=true :=by decide +kernel
private theorem v3_8 : ((List.range 8).map (fun x=>8+x)).all (checked ⟨196,17,11,7,13,6⟩)=true :=by decide +kernel
private theorem v3_16 : ((List.range 8).map (fun x=>16+x)).all (checked ⟨196,17,11,7,13,6⟩)=true :=by decide +kernel
private theorem v3_24 : ((List.range 8).map (fun x=>24+x)).all (checked ⟨196,17,11,7,13,6⟩)=true :=by decide +kernel
private theorem v3_32 : ((List.range 8).map (fun x=>32+x)).all (checked ⟨196,17,11,7,13,6⟩)=true :=by decide +kernel
private theorem v3_40 : ((List.range 8).map (fun x=>40+x)).all (checked ⟨196,17,11,7,13,6⟩)=true :=by decide +kernel
private theorem v3_48 : ((List.range 8).map (fun x=>48+x)).all (checked ⟨196,17,11,7,13,6⟩)=true :=by decide +kernel
private theorem v3_56 : ((List.range 8).map (fun x=>56+x)).all (checked ⟨196,17,11,7,13,6⟩)=true :=by decide +kernel
private theorem v3_64 : ((List.range 1).map (fun x=>64+x)).all (checked ⟨196,17,11,7,13,6⟩)=true :=by decide +kernel
private theorem r3 : valid ⟨196,17,11,7,13,6⟩=true :=by
  unfold valid
  apply Bool.and_eq_true_iff.mpr; refine ⟨by decide +kernel,?_⟩
  have split : List.range 65=((List.range 8).map (fun x=>0+x)) ++ ((List.range 8).map (fun x=>8+x)) ++ ((List.range 8).map (fun x=>16+x)) ++ ((List.range 8).map (fun x=>24+x)) ++ ((List.range 8).map (fun x=>32+x)) ++ ((List.range 8).map (fun x=>40+x)) ++ ((List.range 8).map (fun x=>48+x)) ++ ((List.range 8).map (fun x=>56+x)) ++ ((List.range 1).map (fun x=>64+x)) :=by decide +kernel
  rw [split]
  simp only [List.all_append,v3_0,v3_8,v3_16,v3_24,v3_32,v3_40,v3_48,v3_56,v3_64,Bool.and_self]
private theorem v4_0 : ((List.range 8).map (fun x=>0+x)).all (checked ⟨272,17,11,7,4,0⟩)=true :=by decide +kernel
private theorem v4_8 : ((List.range 8).map (fun x=>8+x)).all (checked ⟨272,17,11,7,4,0⟩)=true :=by decide +kernel
private theorem v4_16 : ((List.range 8).map (fun x=>16+x)).all (checked ⟨272,17,11,7,4,0⟩)=true :=by decide +kernel
private theorem v4_24 : ((List.range 8).map (fun x=>24+x)).all (checked ⟨272,17,11,7,4,0⟩)=true :=by decide +kernel
private theorem v4_32 : ((List.range 8).map (fun x=>32+x)).all (checked ⟨272,17,11,7,4,0⟩)=true :=by decide +kernel
private theorem v4_40 : ((List.range 8).map (fun x=>40+x)).all (checked ⟨272,17,11,7,4,0⟩)=true :=by decide +kernel
private theorem v4_48 : ((List.range 8).map (fun x=>48+x)).all (checked ⟨272,17,11,7,4,0⟩)=true :=by decide +kernel
private theorem v4_56 : ((List.range 8).map (fun x=>56+x)).all (checked ⟨272,17,11,7,4,0⟩)=true :=by decide +kernel
private theorem v4_64 : ((List.range 1).map (fun x=>64+x)).all (checked ⟨272,17,11,7,4,0⟩)=true :=by decide +kernel
private theorem r4 : valid ⟨272,17,11,7,4,0⟩=true :=by
  unfold valid
  apply Bool.and_eq_true_iff.mpr; refine ⟨by decide +kernel,?_⟩
  have split : List.range 65=((List.range 8).map (fun x=>0+x)) ++ ((List.range 8).map (fun x=>8+x)) ++ ((List.range 8).map (fun x=>16+x)) ++ ((List.range 8).map (fun x=>24+x)) ++ ((List.range 8).map (fun x=>32+x)) ++ ((List.range 8).map (fun x=>40+x)) ++ ((List.range 8).map (fun x=>48+x)) ++ ((List.range 8).map (fun x=>56+x)) ++ ((List.range 1).map (fun x=>64+x)) :=by decide +kernel
  rw [split]
  simp only [List.all_append,v4_0,v4_8,v4_16,v4_24,v4_32,v4_40,v4_48,v4_56,v4_64,Bool.and_self]
private theorem v5_0 : ((List.range 8).map (fun x=>0+x)).all (checked ⟨368,17,11,7,6,1⟩)=true :=by decide +kernel
private theorem v5_8 : ((List.range 8).map (fun x=>8+x)).all (checked ⟨368,17,11,7,6,1⟩)=true :=by decide +kernel
private theorem v5_16 : ((List.range 8).map (fun x=>16+x)).all (checked ⟨368,17,11,7,6,1⟩)=true :=by decide +kernel
private theorem v5_24 : ((List.range 8).map (fun x=>24+x)).all (checked ⟨368,17,11,7,6,1⟩)=true :=by decide +kernel
private theorem v5_32 : ((List.range 8).map (fun x=>32+x)).all (checked ⟨368,17,11,7,6,1⟩)=true :=by decide +kernel
private theorem v5_40 : ((List.range 8).map (fun x=>40+x)).all (checked ⟨368,17,11,7,6,1⟩)=true :=by decide +kernel
private theorem v5_48 : ((List.range 8).map (fun x=>48+x)).all (checked ⟨368,17,11,7,6,1⟩)=true :=by decide +kernel
private theorem v5_56 : ((List.range 8).map (fun x=>56+x)).all (checked ⟨368,17,11,7,6,1⟩)=true :=by decide +kernel
private theorem v5_64 : ((List.range 1).map (fun x=>64+x)).all (checked ⟨368,17,11,7,6,1⟩)=true :=by decide +kernel
private theorem r5 : valid ⟨368,17,11,7,6,1⟩=true :=by
  unfold valid
  apply Bool.and_eq_true_iff.mpr; refine ⟨by decide +kernel,?_⟩
  have split : List.range 65=((List.range 8).map (fun x=>0+x)) ++ ((List.range 8).map (fun x=>8+x)) ++ ((List.range 8).map (fun x=>16+x)) ++ ((List.range 8).map (fun x=>24+x)) ++ ((List.range 8).map (fun x=>32+x)) ++ ((List.range 8).map (fun x=>40+x)) ++ ((List.range 8).map (fun x=>48+x)) ++ ((List.range 8).map (fun x=>56+x)) ++ ((List.range 1).map (fun x=>64+x)) :=by decide +kernel
  rw [split]
  simp only [List.all_append,v5_0,v5_8,v5_16,v5_24,v5_32,v5_40,v5_48,v5_56,v5_64,Bool.and_self]
private theorem v6_0 : ((List.range 8).map (fun x=>0+x)).all (checked ⟨496,17,11,7,8,2⟩)=true :=by decide +kernel
private theorem v6_8 : ((List.range 8).map (fun x=>8+x)).all (checked ⟨496,17,11,7,8,2⟩)=true :=by decide +kernel
private theorem v6_16 : ((List.range 8).map (fun x=>16+x)).all (checked ⟨496,17,11,7,8,2⟩)=true :=by decide +kernel
private theorem v6_24 : ((List.range 8).map (fun x=>24+x)).all (checked ⟨496,17,11,7,8,2⟩)=true :=by decide +kernel
private theorem v6_32 : ((List.range 8).map (fun x=>32+x)).all (checked ⟨496,17,11,7,8,2⟩)=true :=by decide +kernel
private theorem v6_40 : ((List.range 8).map (fun x=>40+x)).all (checked ⟨496,17,11,7,8,2⟩)=true :=by decide +kernel
private theorem v6_48 : ((List.range 8).map (fun x=>48+x)).all (checked ⟨496,17,11,7,8,2⟩)=true :=by decide +kernel
private theorem v6_56 : ((List.range 8).map (fun x=>56+x)).all (checked ⟨496,17,11,7,8,2⟩)=true :=by decide +kernel
private theorem v6_64 : ((List.range 1).map (fun x=>64+x)).all (checked ⟨496,17,11,7,8,2⟩)=true :=by decide +kernel
private theorem r6 : valid ⟨496,17,11,7,8,2⟩=true :=by
  unfold valid
  apply Bool.and_eq_true_iff.mpr; refine ⟨by decide +kernel,?_⟩
  have split : List.range 65=((List.range 8).map (fun x=>0+x)) ++ ((List.range 8).map (fun x=>8+x)) ++ ((List.range 8).map (fun x=>16+x)) ++ ((List.range 8).map (fun x=>24+x)) ++ ((List.range 8).map (fun x=>32+x)) ++ ((List.range 8).map (fun x=>40+x)) ++ ((List.range 8).map (fun x=>48+x)) ++ ((List.range 8).map (fun x=>56+x)) ++ ((List.range 1).map (fun x=>64+x)) :=by decide +kernel
  rw [split]
  simp only [List.all_append,v6_0,v6_8,v6_16,v6_24,v6_32,v6_40,v6_48,v6_56,v6_64,Bool.and_self]
theorem all : rows.all valid=true :=by simp [rows,r0,r1,r2,r3,r4,r5,r6]
#print axioms all
end CollatzConjecture.WalletTwoPlaceScreen
