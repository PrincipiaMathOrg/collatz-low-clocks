import Collatz.Community.Ledger.Row314Common13Phases
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage00
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage01
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage02
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage03
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage04
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage05
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage06
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage07
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage08
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage09
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage10
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage11
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage12
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage13
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage14
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage15
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage16
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage17
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage18
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage19
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage20
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage21
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage22
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage23
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage24
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage25
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage26
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage27
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage28
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage29
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage30
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage31
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage32
import Collatz.Community.Ledger.Row314Common13SecondInteriorPage33

namespace CollatzConjecture.Row314Common13SecondInteriorBuyer
open Row314Common13SecondInterior (Ticket verified)
open Row314Common13Original (SignedRow rows markedBuyer Span)
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

def group16 := Row314Common13SecondInteriorPage00.book ++ Row314Common13SecondInteriorPage01.book
theorem checked16 (c : Ticket) (m : c ∈ group16) : verified c = true := by
  change c ∈ Row314Common13SecondInteriorPage00.book ++ Row314Common13SecondInteriorPage01.book at m
  exact (List.mem_append.mp m).elim (Row314Common13SecondInteriorPage00.checked c) (Row314Common13SecondInteriorPage01.checked c)

def group17 := Row314Common13SecondInteriorPage02.book ++ Row314Common13SecondInteriorPage03.book
theorem checked17 (c : Ticket) (m : c ∈ group17) : verified c = true := by
  change c ∈ Row314Common13SecondInteriorPage02.book ++ Row314Common13SecondInteriorPage03.book at m
  exact (List.mem_append.mp m).elim (Row314Common13SecondInteriorPage02.checked c) (Row314Common13SecondInteriorPage03.checked c)

def group8 := group16 ++ group17
theorem checked8 (c : Ticket) (m : c ∈ group8) : verified c = true := by
  change c ∈ group16 ++ group17 at m
  exact (List.mem_append.mp m).elim (checked16 c) (checked17 c)

def group18 := Row314Common13SecondInteriorPage04.book ++ Row314Common13SecondInteriorPage05.book
theorem checked18 (c : Ticket) (m : c ∈ group18) : verified c = true := by
  change c ∈ Row314Common13SecondInteriorPage04.book ++ Row314Common13SecondInteriorPage05.book at m
  exact (List.mem_append.mp m).elim (Row314Common13SecondInteriorPage04.checked c) (Row314Common13SecondInteriorPage05.checked c)

def group19 := Row314Common13SecondInteriorPage06.book ++ Row314Common13SecondInteriorPage07.book
theorem checked19 (c : Ticket) (m : c ∈ group19) : verified c = true := by
  change c ∈ Row314Common13SecondInteriorPage06.book ++ Row314Common13SecondInteriorPage07.book at m
  exact (List.mem_append.mp m).elim (Row314Common13SecondInteriorPage06.checked c) (Row314Common13SecondInteriorPage07.checked c)

def group9 := group18 ++ group19
theorem checked9 (c : Ticket) (m : c ∈ group9) : verified c = true := by
  change c ∈ group18 ++ group19 at m
  exact (List.mem_append.mp m).elim (checked18 c) (checked19 c)

def group4 := group8 ++ group9
theorem checked4 (c : Ticket) (m : c ∈ group4) : verified c = true := by
  change c ∈ group8 ++ group9 at m
  exact (List.mem_append.mp m).elim (checked8 c) (checked9 c)

def group20 := Row314Common13SecondInteriorPage08.book ++ Row314Common13SecondInteriorPage09.book
theorem checked20 (c : Ticket) (m : c ∈ group20) : verified c = true := by
  change c ∈ Row314Common13SecondInteriorPage08.book ++ Row314Common13SecondInteriorPage09.book at m
  exact (List.mem_append.mp m).elim (Row314Common13SecondInteriorPage08.checked c) (Row314Common13SecondInteriorPage09.checked c)

def group21 := Row314Common13SecondInteriorPage10.book ++ Row314Common13SecondInteriorPage11.book
theorem checked21 (c : Ticket) (m : c ∈ group21) : verified c = true := by
  change c ∈ Row314Common13SecondInteriorPage10.book ++ Row314Common13SecondInteriorPage11.book at m
  exact (List.mem_append.mp m).elim (Row314Common13SecondInteriorPage10.checked c) (Row314Common13SecondInteriorPage11.checked c)

def group10 := group20 ++ group21
theorem checked10 (c : Ticket) (m : c ∈ group10) : verified c = true := by
  change c ∈ group20 ++ group21 at m
  exact (List.mem_append.mp m).elim (checked20 c) (checked21 c)

def group22 := Row314Common13SecondInteriorPage12.book ++ Row314Common13SecondInteriorPage13.book
theorem checked22 (c : Ticket) (m : c ∈ group22) : verified c = true := by
  change c ∈ Row314Common13SecondInteriorPage12.book ++ Row314Common13SecondInteriorPage13.book at m
  exact (List.mem_append.mp m).elim (Row314Common13SecondInteriorPage12.checked c) (Row314Common13SecondInteriorPage13.checked c)

def group47 := Row314Common13SecondInteriorPage15.book ++ Row314Common13SecondInteriorPage16.book
theorem checked47 (c : Ticket) (m : c ∈ group47) : verified c = true := by
  change c ∈ Row314Common13SecondInteriorPage15.book ++ Row314Common13SecondInteriorPage16.book at m
  exact (List.mem_append.mp m).elim (Row314Common13SecondInteriorPage15.checked c) (Row314Common13SecondInteriorPage16.checked c)

def group23 := Row314Common13SecondInteriorPage14.book ++ group47
theorem checked23 (c : Ticket) (m : c ∈ group23) : verified c = true := by
  change c ∈ Row314Common13SecondInteriorPage14.book ++ group47 at m
  exact (List.mem_append.mp m).elim (Row314Common13SecondInteriorPage14.checked c) (checked47 c)

def group11 := group22 ++ group23
theorem checked11 (c : Ticket) (m : c ∈ group11) : verified c = true := by
  change c ∈ group22 ++ group23 at m
  exact (List.mem_append.mp m).elim (checked22 c) (checked23 c)

def group5 := group10 ++ group11
theorem checked5 (c : Ticket) (m : c ∈ group5) : verified c = true := by
  change c ∈ group10 ++ group11 at m
  exact (List.mem_append.mp m).elim (checked10 c) (checked11 c)

def group2 := group4 ++ group5
theorem checked2 (c : Ticket) (m : c ∈ group2) : verified c = true := by
  change c ∈ group4 ++ group5 at m
  exact (List.mem_append.mp m).elim (checked4 c) (checked5 c)

def group24 := Row314Common13SecondInteriorPage17.book ++ Row314Common13SecondInteriorPage18.book
theorem checked24 (c : Ticket) (m : c ∈ group24) : verified c = true := by
  change c ∈ Row314Common13SecondInteriorPage17.book ++ Row314Common13SecondInteriorPage18.book at m
  exact (List.mem_append.mp m).elim (Row314Common13SecondInteriorPage17.checked c) (Row314Common13SecondInteriorPage18.checked c)

def group25 := Row314Common13SecondInteriorPage19.book ++ Row314Common13SecondInteriorPage20.book
theorem checked25 (c : Ticket) (m : c ∈ group25) : verified c = true := by
  change c ∈ Row314Common13SecondInteriorPage19.book ++ Row314Common13SecondInteriorPage20.book at m
  exact (List.mem_append.mp m).elim (Row314Common13SecondInteriorPage19.checked c) (Row314Common13SecondInteriorPage20.checked c)

def group12 := group24 ++ group25
theorem checked12 (c : Ticket) (m : c ∈ group12) : verified c = true := by
  change c ∈ group24 ++ group25 at m
  exact (List.mem_append.mp m).elim (checked24 c) (checked25 c)

def group26 := Row314Common13SecondInteriorPage21.book ++ Row314Common13SecondInteriorPage22.book
theorem checked26 (c : Ticket) (m : c ∈ group26) : verified c = true := by
  change c ∈ Row314Common13SecondInteriorPage21.book ++ Row314Common13SecondInteriorPage22.book at m
  exact (List.mem_append.mp m).elim (Row314Common13SecondInteriorPage21.checked c) (Row314Common13SecondInteriorPage22.checked c)

def group27 := Row314Common13SecondInteriorPage23.book ++ Row314Common13SecondInteriorPage24.book
theorem checked27 (c : Ticket) (m : c ∈ group27) : verified c = true := by
  change c ∈ Row314Common13SecondInteriorPage23.book ++ Row314Common13SecondInteriorPage24.book at m
  exact (List.mem_append.mp m).elim (Row314Common13SecondInteriorPage23.checked c) (Row314Common13SecondInteriorPage24.checked c)

def group13 := group26 ++ group27
theorem checked13 (c : Ticket) (m : c ∈ group13) : verified c = true := by
  change c ∈ group26 ++ group27 at m
  exact (List.mem_append.mp m).elim (checked26 c) (checked27 c)

def group6 := group12 ++ group13
theorem checked6 (c : Ticket) (m : c ∈ group6) : verified c = true := by
  change c ∈ group12 ++ group13 at m
  exact (List.mem_append.mp m).elim (checked12 c) (checked13 c)

def group28 := Row314Common13SecondInteriorPage25.book ++ Row314Common13SecondInteriorPage26.book
theorem checked28 (c : Ticket) (m : c ∈ group28) : verified c = true := by
  change c ∈ Row314Common13SecondInteriorPage25.book ++ Row314Common13SecondInteriorPage26.book at m
  exact (List.mem_append.mp m).elim (Row314Common13SecondInteriorPage25.checked c) (Row314Common13SecondInteriorPage26.checked c)

def group29 := Row314Common13SecondInteriorPage27.book ++ Row314Common13SecondInteriorPage28.book
theorem checked29 (c : Ticket) (m : c ∈ group29) : verified c = true := by
  change c ∈ Row314Common13SecondInteriorPage27.book ++ Row314Common13SecondInteriorPage28.book at m
  exact (List.mem_append.mp m).elim (Row314Common13SecondInteriorPage27.checked c) (Row314Common13SecondInteriorPage28.checked c)

def group14 := group28 ++ group29
theorem checked14 (c : Ticket) (m : c ∈ group14) : verified c = true := by
  change c ∈ group28 ++ group29 at m
  exact (List.mem_append.mp m).elim (checked28 c) (checked29 c)

def group30 := Row314Common13SecondInteriorPage29.book ++ Row314Common13SecondInteriorPage30.book
theorem checked30 (c : Ticket) (m : c ∈ group30) : verified c = true := by
  change c ∈ Row314Common13SecondInteriorPage29.book ++ Row314Common13SecondInteriorPage30.book at m
  exact (List.mem_append.mp m).elim (Row314Common13SecondInteriorPage29.checked c) (Row314Common13SecondInteriorPage30.checked c)

def group63 := Row314Common13SecondInteriorPage32.book ++ Row314Common13SecondInteriorPage33.book
theorem checked63 (c : Ticket) (m : c ∈ group63) : verified c = true := by
  change c ∈ Row314Common13SecondInteriorPage32.book ++ Row314Common13SecondInteriorPage33.book at m
  exact (List.mem_append.mp m).elim (Row314Common13SecondInteriorPage32.checked c) (Row314Common13SecondInteriorPage33.checked c)

def group31 := Row314Common13SecondInteriorPage31.book ++ group63
theorem checked31 (c : Ticket) (m : c ∈ group31) : verified c = true := by
  change c ∈ Row314Common13SecondInteriorPage31.book ++ group63 at m
  exact (List.mem_append.mp m).elim (Row314Common13SecondInteriorPage31.checked c) (checked63 c)

def group15 := group30 ++ group31
theorem checked15 (c : Ticket) (m : c ∈ group15) : verified c = true := by
  change c ∈ group30 ++ group31 at m
  exact (List.mem_append.mp m).elim (checked30 c) (checked31 c)

def group7 := group14 ++ group15
theorem checked7 (c : Ticket) (m : c ∈ group7) : verified c = true := by
  change c ∈ group14 ++ group15 at m
  exact (List.mem_append.mp m).elim (checked14 c) (checked15 c)

def group3 := group6 ++ group7
theorem checked3 (c : Ticket) (m : c ∈ group3) : verified c = true := by
  change c ∈ group6 ++ group7 at m
  exact (List.mem_append.mp m).elim (checked6 c) (checked7 c)

def group1 := group2 ++ group3
theorem checked1 (c : Ticket) (m : c ∈ group1) : verified c = true := by
  change c ∈ group2 ++ group3 at m
  exact (List.mem_append.mp m).elim (checked2 c) (checked3 c)

abbrev book := group1
theorem paid (c : Ticket) (member : c ∈ book) : Span c.r c.m :=
  Row314Common13SecondInterior.span c (checked1 c member)

theorem original (row : SignedRow) (hrow : row ∈ rows) (n : ℕ)
    (selected : ∃ c ∈ book, (row.offset+row.stride*n)%c.m=c.r)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (markedBuyer row n)) :
    ThreeLowPairRank.Q P (markedBuyer row n) := by
  obtain ⟨c, member, address⟩ := selected
  exact Row314Common13Original.signed_of_span row hrow n _ _ (paid c member) address inv prior

open Row314Common13Phases (rawBuyer modulus)
open Row314RunOneSourceOriginalClient (Witness)
open Row314Common13Original (issuer)

theorem original_raw (a : SignedRow) (ha : a ∈ rows) (k : ℕ)
    (member : k % modulus = a.first →
      ∃ c ∈ book, (a.offset + a.stride*(k/modulus)) % c.m = c.r)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer a k)) :
    ThreeLowPairRank.Q P (rawBuyer a k) := by
  apply Row314Common13Phases.raw a ha k _ inv prior
  intro hit
  obtain ⟨c,hc,addr⟩ := member hit
  let v := a.offset+a.stride*(k/modulus)
  change v%c.m=c.r at addr
  have eqn : c.r+c.m*(v/c.m)=v := by rw [←addr]; exact Nat.mod_add_div v c.m
  change Witness (issuer v)
  exact (congrArg (fun n => Witness (issuer n)) eqn).mp (paid c hc (v/c.m))

#print axioms original_raw
#print axioms original
end CollatzConjecture.Row314Common13SecondInteriorBuyer
