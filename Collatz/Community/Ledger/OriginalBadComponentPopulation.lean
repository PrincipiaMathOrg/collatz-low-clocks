import Collatz.Community.Ledger.OriginalOddPreimageBlocks
namespace CollatzConjecture.OriginalBadComponentPopulation
open OriginalOddPreimageTree OriginalOddPreimageBlocks OriginalPhysicalComponents Finset

abbrev Choices (k : ℕ) := Fin (2*k+1) → Bool

def descend (n : Node) {k : ℕ} : (d : ℕ) → (Fin d → Choices k) → Node
  | 0,_ => n
  | d+1,f => walk (descend n d (fun j=>f j.succ)) (encoded (f 0))

theorem capacity {k : ℕ} (n : Node) (d : ℕ) (f : Fin d → Choices k) :
    rep (descend n d f).val=rep n.val ∧ (descend n d f).val≤114^((k+1)*d)*n.val := by
  induction d with
  | zero => simp [descend]
  | succ d ih =>
    obtain ⟨eq,limit⟩:=ih (fun j=>f j.succ)
    refine ⟨(walk_rep _ _).trans eq,?_⟩
    have bound:=(block_price (descend n d (fun j=>f j.succ)) (f 0)).trans (Nat.mul_le_mul_left _ limit)
    simpa only [descend,Nat.mul_succ,pow_add,Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using bound

theorem independent {k : ℕ} (n : Node) (d : ℕ) : Function.Injective (@descend n k d) := by
  induction d with
  | zero => intro f g _;funext i;exact Fin.elim0 i
  | succ d ih =>
    intro f g eq
    obtain ⟨roots,words⟩:=walk_inj (by rw [(encoded_spec (f 0)).1,(encoded_spec (g 0)).1]) eq
    have tails:=ih roots
    have head:=encoded_inj words
    funext i
    exact Fin.cases head (fun j=>congrFun tails j) i

noncomputable def members (a X : ℕ) : Finset ℕ := by
  classical exact (Icc 1 X).filter (fun y=>y%2=1 ∧ y%3≠0 ∧ rep y=rep a)

theorem population {x : ℕ} (pos : 0<x) (k d : ℕ) :
    2^((2*k+1)*d) ≤ (members x (114^((k+1)*d)*(2*x))).card := by
  classical
  obtain ⟨n,eq,limit⟩:=seed pos
  let entry (f : Fin d → Choices k) : ↥(members x (114^((k+1)*d)*(2*x))) := by
    let y:=descend n d f
    have spec:=capacity n d f
    have odd:=y.2.1
    exact ⟨y.val,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,spec.2.trans (Nat.mul_le_mul_left _ limit)⟩,odd,y.2.2,spec.1.trans eq⟩⟩
  have inject : Function.Injective entry := by
    intro f g e
    apply independent n d
    apply Subtype.ext
    have h : (entry f).val=(entry g).val := congrArg Subtype.val e
    exact h
  have count:=Fintype.card_le_of_injective entry inject
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Choices,Fintype.card_coe,←pow_mul] using count

theorem nonreaching {x X y : ℕ} (bad : ¬ReachesOne x) (mem : y∈members x X) : ¬ReachesOne y := by
  classical
  have eq:=(mem_filter.mp mem).2.2.2
  exact fun ok=>bad (basin.mp (eq.symm.trans (basin.mpr ok)))

theorem quarter {x : ℕ} (pos : 0<x) (d : ℕ) :
    2^(7*d) ≤ (members x (2^(28*d)*(2*x))).card := by
  classical
  have base:=population pos 3 d
  have num : (114:ℕ)^4≤2^28 := by decide
  have lim:=Nat.pow_le_pow_left num d
  rw [←pow_mul,←pow_mul] at lim
  apply base.trans (card_le_card ?_)
  intro y mem
  obtain ⟨room,rest⟩:=mem_filter.mp mem
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp room).1,(mem_Icc.mp room).2.trans (Nat.mul_le_mul_right _ lim)⟩,rest⟩
#print axioms population
#print axioms nonreaching
#print axioms quarter
end CollatzConjecture.OriginalBadComponentPopulation
