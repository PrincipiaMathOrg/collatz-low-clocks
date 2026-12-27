import Collatz.Community.Ledger.Row314Common13WalletPilots
import Collatz.Community.Ledger.Row314Common13Phases

namespace CollatzConjecture.Row314Common13PilotBuyers
open Row314Common13WalletPilots
open Row314Common13Original (SignedRow rows issuer markedBuyer original_of_witness)
open Row314Common13Phases (rawBuyer modulus)
open Row314RunOneSourceOriginalClient (Witness)
structure Cell where
  row : SignedRow
  first : ℕ
  stride : ℕ
  core : ℕ
  step : ℕ
  index : ℕ
  change : ℕ

def cell : Fin 5 → Cell
  | 0 => ⟨⟨31,1844066891,8589934592,815743726,5,8⟩,1621,531441,12973,4251528,0,1⟩
  | 1 => ⟨⟨30,3991550539,4294967296,1050356718,3,4⟩,111823,177147,447295,708588,0,1⟩
  | 2 => ⟨⟨30,3991550539,4294967296,1050356718,3,4⟩,3678820,4782969,14715283,19131876,0,1⟩
  | 3 => ⟨⟨33,14728968779,34359738368,930349348,25,32⟩,239385,531441,7660345,17006112,0,1⟩
  | 4 => ⟨⟨33,14728968779,34359738368,930349348,25,32⟩,1592733,1594323,50967481,51018336,0,1⟩

private theorem checked (i : Fin 5) :
    (cell i).row ∈ rows ∧ 0 < (cell i).stride ∧
    (cell i).row.offset+(cell i).row.stride*(cell i).first=(cell i).core+(cell i).step*(cell i).index ∧
    (cell i).row.stride*(cell i).stride=(cell i).step*(cell i).change := by
  fin_cases i <;> decide +kernel

private theorem wallet (i : Fin 5) (k : ℕ) : Witness (issuer ((cell i).core+(cell i).step*k)) := by
  fin_cases i
  · exact ticket54 k
  · exact ticket34 k
  · exact ticket62 k
  · exact ticketC28 k
  · exact ticketF15 k

theorem witness (i : Fin 5) (n : ℕ) :
    Witness (issuer ((cell i).row.offset+(cell i).row.stride*((cell i).first+(cell i).stride*n))) := by
  let c := cell i
  obtain ⟨_,_,h0,h1⟩ := checked i
  have addr : c.row.offset+c.row.stride*(c.first+c.stride*n)=c.core+c.step*(c.index+c.change*n) := by
    calc
      _ = (c.row.offset+c.row.stride*c.first)+(c.row.stride*c.stride)*n := by ring
      _ = (c.core+c.step*c.index)+(c.step*c.change)*n := by rw [h0,h1]
      _ = _ := by ring
  rw [addr]
  exact wallet i _

theorem marked (i : Fin 5) (n : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (earlier : Row314CommonRank.Below Row314CriticalOriginal.old P
      (markedBuyer (cell i).row ((cell i).first+(cell i).stride*n))) :
    ThreeLowPairRank.Q P (markedBuyer (cell i).row ((cell i).first+(cell i).stride*n)) := by
  rw [Row314Common13Original.address (cell i).row (checked i).1] at earlier ⊢
  exact original_of_witness _ (witness i n) inv earlier

theorem raw (i : Fin 5) (k : ℕ)
    (domain : k%modulus=(cell i).row.first → (k/modulus)%(cell i).stride=(cell i).first)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (earlier : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer (cell i).row k)) :
    ThreeLowPairRank.Q P (rawBuyer (cell i).row k) := by
  apply Row314Common13Phases.raw (cell i).row (checked i).1 k _ inv earlier
  intro on
  have addr : (cell i).first+(cell i).stride*(k/modulus/(cell i).stride)=k/modulus := by
    rw [←domain on];exact Nat.mod_add_div _ _
  rw [←addr]
  exact witness i _

#print axioms witness
#print axioms marked
#print axioms raw
end CollatzConjecture.Row314Common13PilotBuyers
