import Collatz.Community.Ledger.Row314FootData
import Collatz.Community.Ledger.Row314JointPrice
import Collatz.Community.Ledger.Row314CommonRank
namespace CollatzConjecture.WalletUnmarkedActors
open Row314FootRank (Foot)
open Row314CommonRank (Paid parent)
private theorem sync (a s j k : ℕ) (apos : 0<a) (g : 2^j*k=s)
    (base : shortcutStep^[j] a=shortcutStep^[j] (9*a-1))
    (speed : shortcutSlope j a=9*shortcutSlope j (9*a-1)) (n : ℕ) :
    shortcutStep^[j] (a+s*n)=shortcutStep^[j] (9*(a+s*n)-1) :=by
  have row : 9*(a+s*n)-1=9*a-1+2^j*(9*k*n) :=by
    rw [←g,Nat.mul_add];have h : 0<9*a := by omega
    have he : 9*(2^j*k*n)=2^j*(9*k*n) := by ring
    omega
  rw [row,←g,Nat.mul_assoc,shortcutIterate_add_pow,shortcutIterate_add_pow,base,speed];ring
theorem contact_93079090 (n : ℕ) : shortcutStep^[28] (93079090+65229815808*n)=shortcutStep^[28] (9*(93079090+65229815808*n)-1) :=
  sync 93079090 65229815808 28 243 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) n
theorem contact_130552710706 (n : ℕ) : shortcutStep^[28] (130552710706+195689447424*n)=shortcutStep^[28] (9*(130552710706+195689447424*n)-1) :=
  sync 130552710706 195689447424 28 729 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) n
theorem contact_24795442 (n : ℕ) : shortcutStep^[34] (24795442+37572373905408*n)=shortcutStep^[34] (9*(24795442+37572373905408*n)-1) :=
  sync 24795442 37572373905408 34 2187 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) n
theorem contact_78211378 (n : ℕ) : shortcutStep^[34] (78211378+12524124635136*n)=shortcutStep^[34] (9*(78211378+12524124635136*n)-1) :=
  sync 78211378 12524124635136 34 729 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) n
theorem contact_383113522 (n : ℕ) : shortcutStep^[16] (383113522+573308928*n)=shortcutStep^[16] (9*(383113522+573308928*n)-1) :=
  sync 383113522 573308928 16 8748 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) n
theorem contact_907570 (n : ℕ) : shortcutStep^[16] (907570+191102976*n)=shortcutStep^[16] (9*(907570+191102976*n)-1) :=
  sync 907570 191102976 16 2916 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) n
theorem foot_165473938 (n : ℕ) : Foot (93079090+65229815808*n) :=by
  let gate := Row314FootRank.b729_336[10]'(by decide +kernel)
  refine ⟨_,Row314FootRank.CompanionBook.of729_336,gate,List.getElem_mem (by decide +kernel),?_⟩
  have slope : gate.form.slope=63700992 := by decide +kernel
  have base : gate.form.constant%gate.form.slope=29378098 := by decide +kernel
  rw [base,slope]
  omega
theorem keep_165473938 (E : ℕ→Prop) (n : ℕ) : Row314JointPrice.Keep E (93079090+65229815808*n) :=
  Row314JointPrice.keep_of_foot (foot_165473938 n)
theorem foot_44080786 (n : ℕ) : Foot (24795442+12524124635136*n) :=by
  let gate := Row314FootRank.b81_53[0]'(by decide +kernel)
  refine ⟨_,Row314FootRank.CompanionBook.of81_53,gate,List.getElem_mem (by decide +kernel),?_⟩
  have slope : gate.form.slope=37748736 := by decide +kernel
  have base : gate.form.constant%gate.form.slope=24795442 := by decide +kernel
  rw [base,slope]
  omega
theorem keep_44080786 (E : ℕ→Prop) (n : ℕ) : Row314JointPrice.Keep E (24795442+12524124635136*n) :=
  Row314JointPrice.keep_of_foot (foot_44080786 n)
theorem foot_139042450 (n : ℕ) : Foot (78211378+12524124635136*n) :=by
  let gate := Row314FootRank.b729_26[0]'(by decide +kernel)
  refine ⟨_,Row314FootRank.CompanionBook.of729_26,gate,List.getElem_mem (by decide +kernel),?_⟩
  have slope : gate.form.slope=75497472 := by decide +kernel
  have base : gate.form.constant%gate.form.slope=2713906 := by decide +kernel
  rw [base,slope]
  omega
theorem keep_139042450 (E : ℕ→Prop) (n : ℕ) : Row314JointPrice.Keep E (78211378+12524124635136*n) :=
  Row314JointPrice.keep_of_foot (foot_139042450 n)
#print axioms contact_93079090
#print axioms contact_130552710706
#print axioms contact_24795442
#print axioms contact_78211378
#print axioms contact_383113522
#print axioms contact_907570
#print axioms foot_165473938
#print axioms keep_165473938
#print axioms foot_44080786
#print axioms keep_44080786
#print axioms foot_139042450
#print axioms keep_139042450
end CollatzConjecture.WalletUnmarkedActors
