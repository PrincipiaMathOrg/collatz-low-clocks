import Collatz.Community.Ledger.Row314RunFiveExact24Paths0
import Collatz.Community.Ledger.Row314RunFiveExact24Paths1

namespace CollatzConjecture.Row314RunFiveExact24Branch
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
set_option maxRecDepth 40000

private theorem branch4r1 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (72523213881604498+584325558976905216*n)) : Q P (72523213881604498+584325558976905216*n) := by
  by_cases even : n%2=0
  · have site : (72523213881604498+584325558976905216*n)=(72523213881604498+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact24Paths0.pay5 inv (n/2) low
  · have site : (72523213881604498+584325558976905216*n)=(656848772858509714+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact24Paths0.pay7 inv (n/2) low

private theorem branch4r9 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (364685993370057106+584325558976905216*n)) : Q P (364685993370057106+584325558976905216*n) := by
  by_cases even : n%2=0
  · have site : (364685993370057106+584325558976905216*n)=(364685993370057106+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact24Paths0.pay6 inv (n/2) low
  · have site : (364685993370057106+584325558976905216*n)=(949011552346962322+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact24Paths1.pay9 inv (n/2) low

private theorem branch3r1 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (72523213881604498+292162779488452608*n)) : Q P (72523213881604498+292162779488452608*n) := by
  by_cases even : n%2=0
  · have site : (72523213881604498+292162779488452608*n)=(72523213881604498+584325558976905216*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch4r1 inv (n/2) low
  · have site : (72523213881604498+292162779488452608*n)=(364685993370057106+584325558976905216*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch4r9 inv (n/2) low

private theorem branch3r5 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (218604603625830802+292162779488452608*n)) : Q P (218604603625830802+292162779488452608*n) := by
  by_cases even : n%2=0
  · have site : (218604603625830802+292162779488452608*n)=(218604603625830802+584325558976905216*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact24Paths0.pay2 inv (n/2) low
  · have site : (218604603625830802+292162779488452608*n)=(510767383114283410+584325558976905216*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact24Paths0.pay4 inv (n/2) low

private theorem branch2r1 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (72523213881604498+146081389744226304*n)) : Q P (72523213881604498+146081389744226304*n) := by
  by_cases even : n%2=0
  · have site : (72523213881604498+146081389744226304*n)=(72523213881604498+292162779488452608*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch3r1 inv (n/2) low
  · have site : (72523213881604498+146081389744226304*n)=(218604603625830802+292162779488452608*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch3r5 inv (n/2) low

private theorem branch6r3 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (145563908753717650+2337302235907620864*n)) : Q P (145563908753717650+2337302235907620864*n) := by
  by_cases even : n%2=0
  · have site : (145563908753717650+2337302235907620864*n)=(145563908753717650+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact24Paths1.pay11 inv (n/2) low
  · have site : (145563908753717650+2337302235907620864*n)=(2482866144661338514+4674604471815241728*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact24Paths1.pay12 inv (n/2) low

private theorem branch5r3 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (145563908753717650+1168651117953810432*n)) : Q P (145563908753717650+1168651117953810432*n) := by
  by_cases even : n%2=0
  · have site : (145563908753717650+1168651117953810432*n)=(145563908753717650+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch6r3 inv (n/2) low
  · have site : (145563908753717650+1168651117953810432*n)=(1314215026707528082+2337302235907620864*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact24Paths1.pay10 inv (n/2) low

private theorem branch4r3 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (145563908753717650+584325558976905216*n)) : Q P (145563908753717650+584325558976905216*n) := by
  by_cases even : n%2=0
  · have site : (145563908753717650+584325558976905216*n)=(145563908753717650+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch5r3 inv (n/2) low
  · have site : (145563908753717650+584325558976905216*n)=(729889467730622866+1168651117953810432*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact24Paths1.pay8 inv (n/2) low

private theorem branch3r3 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (145563908753717650+292162779488452608*n)) : Q P (145563908753717650+292162779488452608*n) := by
  by_cases even : n%2=0
  · have site : (145563908753717650+292162779488452608*n)=(145563908753717650+584325558976905216*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch4r3 inv (n/2) low
  · have site : (145563908753717650+292162779488452608*n)=(437726688242170258+584325558976905216*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact24Paths0.pay3 inv (n/2) low

private theorem branch2r3 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (145563908753717650+146081389744226304*n)) : Q P (145563908753717650+146081389744226304*n) := by
  by_cases even : n%2=0
  · have site : (145563908753717650+146081389744226304*n)=(145563908753717650+292162779488452608*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch3r3 inv (n/2) low
  · have site : (145563908753717650+146081389744226304*n)=(291645298497943954+292162779488452608*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact24Paths0.pay1 inv (n/2) low

private theorem branch1r1 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (72523213881604498+73040694872113152*n)) : Q P (72523213881604498+73040694872113152*n) := by
  by_cases even : n%2=0
  · have site : (72523213881604498+73040694872113152*n)=(72523213881604498+146081389744226304*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch2r1 inv (n/2) low
  · have site : (72523213881604498+73040694872113152*n)=(145563908753717650+146081389744226304*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch2r3 inv (n/2) low

private theorem branch0r0 {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (36002866445547922+36520347436056576*n)) : Q P (36002866445547922+36520347436056576*n) := by
  by_cases even : n%2=0
  · have site : (36002866445547922+36520347436056576*n)=(36002866445547922+73040694872113152*(n/2)) := by omega
    rw [site] at low ⊢
    exact Row314RunFiveExact24Paths0.pay0 inv (n/2) low
  · have site : (36002866445547922+36520347436056576*n)=(72523213881604498+73040694872113152*(n/2)) := by omega
    rw [site] at low ⊢
    exact branch1r1 inv (n/2) low

abbrev buyer (n : ℕ) := 36002866445547922+36520347436056576*n
theorem pay {P : ℕ → Prop} (inv : Inv P) (n : ℕ) (low : Below old P (buyer n)) : Q P (buyer n) := branch0r0 inv n low
end CollatzConjecture.Row314RunFiveExact24Branch
