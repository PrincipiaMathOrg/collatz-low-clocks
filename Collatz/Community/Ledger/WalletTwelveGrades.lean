import Collatz.Community.Ledger.WalletGermParity
import Collatz.Community.Ledger.WalletMandatoryCore
import Collatz.Community.Ledger.WalletLocalGerm40
namespace CollatzConjecture.WalletTwelveGrades
open AffineMergeChecker WalletAffineGermColor WalletAffineRibbon
open WalletMandatoryCore (z)
open WalletLocalGermTickets.ray40 (b)
set_option maxRecDepth 5000

def At (f : Aff) (g : ℤ) :=∃ j,shortcutStep^[j] (f.eval z)=1 ∧ grade f.s+score j (f.eval z)=g
private theorem pow3 (k : ℕ) : grade (3^k)=2*k :=by
  induction k with
  | zero=>decide +kernel
  | succ k ih=>rw [pow_succ',grade_three (by positivity),ih];push_cast;ring

private theorem calc_grade (f : Aff) (u v h : ℕ) (k : ℤ) (s : f.s=2^u*3^v)
    (hit : shortcutStep^[h] (f.eval z)=1) (eq : (u:ℤ)+2*v+score h (f.eval z)=k) : At f k :=by
  refine ⟨h,hit,?_⟩
  rw [s,grade_mul (Nat.two_pow_pos _) (by positivity),grade_pow,pow3];exact eq

theorem colored {f : Aff} {g : ℤ} (yes : At f g) (E : ℤ→Prop) : shade E 0 f z ↔ E g :=by
  obtain ⟨j,hit,eq⟩:=yes;rw [WalletAffineGermColor.read hit,eq];simp

theorem low : At b 22 :=calc_grade b 30 9 228 (22) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem high : At b.nine 37 :=calc_grade b.nine 30 11 285 (37) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem case0 : ∃ c : ℤ, (c=22 ∨ c=37) ∧
    (shade (fun k=>k=c) 0 (⟨77740676366934322,60798594969501696⟩ : Aff) z ↔ shade (fun k=>k=c) 0 (⟨77740676366934322,60798594969501696⟩ : Aff).nine z) :=by
  refine ⟨37,by decide +kernel,?_⟩
  rw [colored (calc_grade (⟨77740676366934322,60798594969501696⟩ : Aff) 51 3 249 (22) (by decide +kernel) (by decide +kernel) (by decide +kernel)),colored (calc_grade (⟨77740676366934322,60798594969501696⟩ : Aff).nine 51 5 314 (39) (by decide +kernel) (by decide +kernel) (by decide +kernel))];decide +kernel
private theorem case1 : ∃ c : ℤ, (c=22 ∨ c=37) ∧
    (shade (fun k=>k=c) 0 (⟨3821109724810095708466,2988372539940947361792⟩ : Aff) z ↔ shade (fun k=>k=c) 0 (⟨3821109724810095708466,2988372539940947361792⟩ : Aff).nine z) :=by
  refine ⟨37,by decide +kernel,?_⟩
  rw [colored (calc_grade (⟨3821109724810095708466,2988372539940947361792⟩ : Aff) 65 4 450 (71) (by decide +kernel) (by decide +kernel) (by decide +kernel)),colored (calc_grade (⟨3821109724810095708466,2988372539940947361792⟩ : Aff).nine 65 6 263 (22) (by decide +kernel) (by decide +kernel) (by decide +kernel))];decide +kernel
private theorem case2 : ∃ c : ℤ, (c=22 ∨ c=37) ∧
    (shade (fun k=>k=c) 0 (⟨6793083955217968542514,5312662293228350865408⟩ : Aff) z ↔ shade (fun k=>k=c) 0 (⟨6793083955217968542514,5312662293228350865408⟩ : Aff).nine z) :=by
  refine ⟨37,by decide +kernel,?_⟩
  rw [colored (calc_grade (⟨6793083955217968542514,5312662293228350865408⟩ : Aff) 69 2 267 (22) (by decide +kernel) (by decide +kernel) (by decide +kernel)),colored (calc_grade (⟨6793083955217968542514,5312662293228350865408⟩ : Aff).nine 69 4 332 (39) (by decide +kernel) (by decide +kernel) (by decide +kernel))];decide +kernel
private theorem case3 : ∃ c : ℤ, (c=22 ∨ c=37) ∧
    (shade (fun k=>k=c) 0 (⟨106141936806009803314,83010348331692982272⟩ : Aff) z ↔ shade (fun k=>k=c) 0 (⟨106141936806009803314,83010348331692982272⟩ : Aff).nine z) :=by
  refine ⟨37,by decide +kernel,?_⟩
  rw [colored (calc_grade (⟨106141936806009803314,83010348331692982272⟩ : Aff) 63 2 261 (22) (by decide +kernel) (by decide +kernel) (by decide +kernel)),colored (calc_grade (⟨106141936806009803314,83010348331692982272⟩ : Aff).nine 63 4 448 (71) (by decide +kernel) (by decide +kernel) (by decide +kernel))];decide +kernel
private theorem case4 : ∃ c : ℤ, (c=22 ∨ c=37) ∧
    (shade (fun k=>k=c) 0 (⟨13586167911237611300146,10625324586456701730816⟩ : Aff) z ↔ shade (fun k=>k=c) 0 (⟨13586167911237611300146,10625324586456701730816⟩ : Aff).nine z) :=by
  refine ⟨37,by decide +kernel,?_⟩
  rw [colored (calc_grade (⟨13586167911237611300146,10625324586456701730816⟩ : Aff) 70 2 268 (22) (by decide +kernel) (by decide +kernel) (by decide +kernel)),colored (calc_grade (⟨13586167911237611300146,10625324586456701730816⟩ : Aff).nine 70 4 379 (51) (by decide +kernel) (by decide +kernel) (by decide +kernel))];decide +kernel
private theorem case5 : ∃ c : ℤ, (c=22 ∨ c=37) ∧
    (shade (fun k=>k=c) 0 (⟨22389314795355653938,17509995351216488448⟩ : Aff) z ↔ shade (fun k=>k=c) 0 (⟨22389314795355653938,17509995351216488448⟩ : Aff).nine z) :=by
  refine ⟨37,by decide +kernel,?_⟩
  rw [colored (calc_grade (⟨22389314795355653938,17509995351216488448⟩ : Aff) 56 5 254 (22) (by decide +kernel) (by decide +kernel) (by decide +kernel)),colored (calc_grade (⟨22389314795355653938,17509995351216488448⟩ : Aff).nine 56 7 365 (51) (by decide +kernel) (by decide +kernel) (by decide +kernel))];decide +kernel
private theorem case6 : ∃ c : ℤ, (c=22 ∨ c=37) ∧
    (shade (fun k=>k=c) 0 (⟨6793083955701519973426,5312662293228350865408⟩ : Aff) z ↔ shade (fun k=>k=c) 0 (⟨6793083955701519973426,5312662293228350865408⟩ : Aff).nine z) :=by
  refine ⟨37,by decide +kernel,?_⟩
  rw [colored (calc_grade (⟨6793083955701519973426,5312662293228350865408⟩ : Aff) 69 2 267 (22) (by decide +kernel) (by decide +kernel) (by decide +kernel)),colored (calc_grade (⟨6793083955701519973426,5312662293228350865408⟩ : Aff).nine 69 4 530 (91) (by decide +kernel) (by decide +kernel) (by decide +kernel))];decide +kernel
private theorem case7 : ∃ c : ℤ, (c=22 ∨ c=37) ∧
    (shade (fun k=>k=c) 0 (⟨131187391379313202,102597629011034112⟩ : Aff) z ↔ shade (fun k=>k=c) 0 (⟨131187391379313202,102597629011034112⟩ : Aff).nine z) :=by
  refine ⟨37,by decide +kernel,?_⟩
  rw [colored (calc_grade (⟨131187391379313202,102597629011034112⟩ : Aff) 47 6 245 (22) (by decide +kernel) (by decide +kernel) (by decide +kernel)),colored (calc_grade (⟨131187391379313202,102597629011034112⟩ : Aff).nine 47 8 356 (51) (by decide +kernel) (by decide +kernel) (by decide +kernel))];decide +kernel
private theorem case8 : ∃ c : ℤ, (c=22 ∨ c=37) ∧
    (shade (fun k=>k=c) 0 (⟨59704839454407436594,46693320936577302528⟩ : Aff) z ↔ shade (fun k=>k=c) 0 (⟨59704839454407436594,46693320936577302528⟩ : Aff).nine z) :=by
  refine ⟨37,by decide +kernel,?_⟩
  rw [colored (calc_grade (⟨59704839454407436594,46693320936577302528⟩ : Aff) 59 4 257 (22) (by decide +kernel) (by decide +kernel) (by decide +kernel)),colored (calc_grade (⟨59704839454407436594,46693320936577302528⟩ : Aff).nine 59 6 444 (71) (by decide +kernel) (by decide +kernel) (by decide +kernel))];decide +kernel
private theorem case9 : ∃ c : ℤ, (c=22 ∨ c=37) ∧
    (shade (fun k=>k=c) 0 (⟨9950806567048057138,7782220156096217088⟩ : Aff) z ↔ shade (fun k=>k=c) 0 (⟨9950806567048057138,7782220156096217088⟩ : Aff).nine z) :=by
  refine ⟨37,by decide +kernel,?_⟩
  rw [colored (calc_grade (⟨9950806567048057138,7782220156096217088⟩ : Aff) 58 3 256 (22) (by decide +kernel) (by decide +kernel) (by decide +kernel)),colored (calc_grade (⟨9950806567048057138,7782220156096217088⟩ : Aff).nine 58 5 443 (71) (by decide +kernel) (by decide +kernel) (by decide +kernel))];decide +kernel
private theorem case10 : ∃ c : ℤ, (c=22 ∨ c=37) ∧
    (shade (fun k=>k=c) 0 (⟨424567747216198738738,332041393326771929088⟩ : Aff) z ↔ shade (fun k=>k=c) 0 (⟨424567747216198738738,332041393326771929088⟩ : Aff).nine z) :=by
  refine ⟨22,by decide +kernel,?_⟩
  rw [colored (calc_grade (⟨424567747216198738738,332041393326771929088⟩ : Aff) 65 2 328 (39) (by decide +kernel) (by decide +kernel) (by decide +kernel)),colored (calc_grade (⟨424567747216198738738,332041393326771929088⟩ : Aff).nine 65 4 691 (134) (by decide +kernel) (by decide +kernel) (by decide +kernel))];decide +kernel
private theorem case11 : ∃ c : ℤ, (c=22 ∨ c=37) ∧
    (shade (fun k=>k=c) 0 (⟨85009429607968438066,66483263599150104576⟩ : Aff) z ↔ shade (fun k=>k=c) 0 (⟨85009429607968438066,66483263599150104576⟩ : Aff).nine z) :=by
  refine ⟨22,by decide +kernel,?_⟩
  rw [colored (calc_grade (⟨85009429607968438066,66483263599150104576⟩ : Aff) 50 10 435 (71) (by decide +kernel) (by decide +kernel) (by decide +kernel)),colored (calc_grade (⟨85009429607968438066,66483263599150104576⟩ : Aff).nine 50 12 676 (134) (by decide +kernel) (by decide +kernel) (by decide +kernel))];decide +kernel
def Mark (f : Aff) :=(f.a,f.s)∈WalletMandatoryCore.chosen

theorem marked {f : Aff} (mem : Mark f) : ∃ E : ℤ→Prop,
    (shade E 0 f z ↔ shade E 0 f.nine z) ∧ ¬(shade E 0 b z ↔ shade E 0 b.nine z) :=by
  have cases : ∃ c : ℤ,(c=22 ∨ c=37) ∧ (shade (fun k=>k=c) 0 f z ↔ shade (fun k=>k=c) 0 f.nine z) :=by
    obtain ⟨a,s⟩:=f
    simp only [Mark,WalletMandatoryCore.chosen,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact case0
    · exact case1
    · exact case2
    · exact case3
    · exact case4
    · exact case5
    · exact case6
    · exact case7
    · exact case8
    · exact case9
    · exact case10
    · exact case11
  obtain ⟨c,val,stable⟩:=cases
  refine ⟨fun k=>k=c,stable,?_⟩
  rw [colored low,colored high];rcases val with rfl|rfl <;> decide +kernel

#print axioms marked
end CollatzConjecture.WalletTwelveGrades
