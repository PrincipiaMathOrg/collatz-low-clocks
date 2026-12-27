import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal

namespace CollatzConjecture.Row314B14JacobiHeaders
open HeightOneSparseJacobiOriginal (Accepts actual_membership)

def buyer (j : ℕ) := 1863442 + 9437184*j

def licences : List (ℕ × ℕ) :=
  [(1403358671973,14089640214528),
   (1694080046181,3522410053632),
   (5235893023845,7044820107264),
   (18606120113253,28179280429056),
   (325502055525,28179280429056),
   (691738965093,1761205026816),
   (22468699436133,28179280429056),
   (9317709263973,14089640214528),
   (27363497061,440301256704),
   (5035306562661,7044820107264),
   (4617149363301,14089640214528),
   (613751034981,7044820107264),
   (41838729868389,56358560858112),
   (48911283795045,56358560858112),
   (1030833280101,3522410053632),
   (19032124478565,28179280429056),
   (10082377962597,56358560858112),
   (31824557157,110075314176),
   (2222151316581,112717121716224),
   (205953767363685,450868486864896),
   (3179725,4478976),
   (5567087930,78364164096)]

def headers : List (ℕ × ℕ) := [(3179725,4478976),(5911653,53747712),(5567087930,78364164096)]

def Active (p : ℕ × ℕ) (j : ℕ) := ∃ n, j=p.1+p.2*n

def hitAt (p : ℕ × ℕ) (j : ℕ) := Accepts (buyer j) (buyer p.1) (9437184*p.2)

private theorem header_iff (p : ℕ × ℕ) (hp : p ∈ headers) (j : ℕ) :
    hitAt p j ↔ Active p j := by
  have smooth : ∃ a e : ℕ, 9437184*p.2=2^a*3^e := by
    simp [headers] at hp
    rcases hp with rfl|rfl|rfl
    · exact ⟨31,9,rfl⟩
    · exact ⟨33,10,rfl⟩
    · exact ⟨34,16,rfl⟩
  obtain ⟨a,e,eqn⟩ := smooth
  unfold hitAt Active
  rw [eqn,actual_membership,←eqn]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n, by simp only [buyer,Nat.mul_assoc] at h; omega⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n,by unfold buyer; ring⟩

private def contained (p h : ℕ × ℕ) : Bool :=
  decide (h.1 ≤ p.1 ∧ (p.1-h.1)%h.2=0 ∧ p.2%h.2=0)

private theorem all_contained : ∀ p ∈ licences, ∃ h ∈ headers, contained p h = true := by
  decide +kernel

theorem licence_hits {j : ℕ} {p : ℕ × ℕ} (listed : p ∈ licences) (onRow : Active p j) :
    ∃ h ∈ headers, hitAt h j := by
  obtain ⟨h,hh,hc⟩ := all_contained p listed
  obtain ⟨n,rfl⟩ := onRow
  refine ⟨h,hh,(header_iff _ hh _).2 ?_⟩
  have cond : h.1 ≤ p.1 ∧ (p.1-h.1)%h.2=0 ∧ p.2%h.2=0 := of_decide_eq_true hc
  obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero cond.2.1
  obtain ⟨b,hb⟩ := Nat.dvd_of_mod_eq_zero cond.2.2
  have eqn : p.1=h.1+h.2*a := by omega
  exact ⟨a+b*n,by rw [eqn,hb]; ring⟩

theorem outside {j : ℕ} (miss : ∀ h ∈ headers, ¬ hitAt h j) :
    ∀ p ∈ licences, ¬ Active p j := by
  intro p hp row
  obtain ⟨h,hh,hit⟩ := licence_hits hp row
  exact miss h hh hit

/-- The parity test reuses the charge at the first header. -/
def firstParity (j : ℕ) := Accepts (buyer j) (buyer 3179725) (2*9437184)

private theorem firstParity_iff (j : ℕ) :
    firstParity j ↔ ∃ n, j = 3179725+2*n := by
  unfold firstParity
  rw [show 2*9437184=2^21*3^2 by decide,actual_membership]
  simp only [buyer]
  constructor <;> rintro ⟨n,h⟩ <;> exact ⟨n,by omega⟩

noncomputable def twoReadings (j : ℕ) : Prop := by
  classical
  exact hitAt (3179725,4478976) j ∨
    (if firstParity j then hitAt (5911653,53747712) j else hitAt (5567087930,78364164096) j)

theorem two_readings_iff (j : ℕ) :
    twoReadings j ↔ ∃ h ∈ headers, hitAt h j := by
  classical
  let h0 : ℕ × ℕ := (3179725,4478976)
  let h1 : ℕ × ℕ := (5911653,53747712)
  let h2 : ℕ × ℕ := (5567087930,78364164096)
  have mem0 : h0 ∈ headers := by decide
  have mem1 : h1 ∈ headers := by decide
  have mem2 : h2 ∈ headers := by decide
  have from1 (h : hitAt h1 j) : firstParity j := by
    obtain ⟨n,hn⟩ := (header_iff _ mem1 _).mp h
    apply (firstParity_iff j).2
    exact ⟨1365964+26873856*n,by change j=5911653+53747712*n at hn; omega⟩
  have from2 (h : hitAt h2 j) : ¬firstParity j := by
    obtain ⟨n,hn⟩ := (header_iff _ mem2 _).mp h
    intro odd
    obtain ⟨k,hk⟩ := (firstParity_iff j).mp odd
    change j=5567087930+78364164096*n at hn
    omega
  change (hitAt h0 j ∨ (if firstParity j then hitAt h1 j else hitAt h2 j)) ↔ _
  constructor
  · rintro (h|h)
    · exact ⟨h0,mem0,h⟩
    · split_ifs at h
      · exact ⟨h1,mem1,h⟩
      · exact ⟨h2,mem2,h⟩
  · rintro ⟨h,hm,hit⟩
    have cases' : h=h0 ∨ h=h1 ∨ h=h2 := by simpa [headers,h0,h1,h2] using hm
    rcases cases' with rfl|rfl|rfl
    · exact Or.inl hit
    · exact Or.inr (by rw [if_pos (from1 hit)]; exact hit)
    · exact Or.inr (by rw [if_neg (from2 hit)]; exact hit)

end CollatzConjecture.Row314B14JacobiHeaders
#print axioms CollatzConjecture.Row314B14JacobiHeaders.outside

#print axioms CollatzConjecture.Row314B14JacobiHeaders.two_readings_iff
