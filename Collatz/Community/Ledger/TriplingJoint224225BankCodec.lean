import Collatz.Community.Ledger.TriplingGatesKernel

namespace CollatzConjecture.TriplingJoint224225BankCodec
open TriplingGatesKernel (NCover gSafe)

def mask : List (Nat × Nat) :=
  [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),(288,136),
   (576,172),(576,280),(288,244),(288,28)]

def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, n => if n ≤ 1 then [] else n%8 :: unpack fuel (n/8)

/-- Postfix code uses tags for fork, binary split, ternary split, and a word-table entry. -/
def decode (word : Nat → List Nat) (width : Nat) : Nat → Nat → List NCover → List NCover
  | 0, _, stack => stack
  | fuel+1, n, stack =>
      if n ≤ 1 then stack else
      match n%4, stack with
      | 3, _ => decode word width fuel (n/(4*width)) (.word (word (n/4%width)) :: stack)
      | 1, r::l::rest => decode word width fuel (n/4) (.two l r :: rest)
      | 2, r::m::l::rest => decode word width fuel (n/4) (.three l m r :: rest)
      | 0, .word r :: .word l :: .word p :: rest => decode word width fuel (n/4) (.fork p l r :: rest)
      | _, _ => stack

def tree (words : Array (Array Nat)) (width wordFuel codeFuel n : Nat) : NCover :=
  let word := fun i => unpack wordFuel (words[i/32]!)[i%32]!
  (decode word width codeFuel n []).headD (.word [])

structure Checked (a s : Nat) where
  cover : NCover
  safe : gSafe mask 38 38 cover a s = true

def pair {a s : Nat} (l : Checked a (2*s)) (r : Checked (a+s) (2*s)) : Checked a s :=
  ⟨.two l.cover r.cover, Bool.and_eq_true_iff.mpr ⟨l.safe,r.safe⟩⟩

def triple {a s : Nat} (l : Checked a (3*s)) (m : Checked (a+s) (3*s))
    (r : Checked (a+2*s) (3*s)) : Checked a s :=
  ⟨.three l.cover m.cover r.cover,
   Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨l.safe,m.safe⟩,r.safe⟩⟩

structure Entry where
  origin : Nat × Nat
  certificate : Checked origin.1 origin.2

def lookup (c : Nat × Nat) : List Entry → NCover
  | [] => .word []
  | e :: rest => if e.origin = c then e.certificate.cover else lookup c rest

theorem lookup_safe (entries : List Entry) (c : Nat × Nat) (h : c ∈ entries.map Entry.origin) :
    gSafe mask 38 38 (lookup c entries) c.1 c.2 = true := by
  induction entries with
  | nil => simp at h
  | cons e rest ih =>
    by_cases eq : e.origin = c
    · subst c
      simpa [lookup] using e.certificate.safe
    · simpa [lookup,eq] using ih ((List.mem_cons.mp h).resolve_left (fun he => eq he.symm))

#print axioms lookup_safe
end CollatzConjecture.TriplingJoint224225BankCodec
