import Collatz.Community.Ledger.PrincipiaOneFamilyCore

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace PrincipiaOneFamily

theorem l01344 {P : Nat → Prop} (L : Laws P) : AtRow P 53329 124416 :=
  makeRow L 53329 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H]
    ⟨164387,0⟩ ⟨599893,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01345 {P : Nat → Prop} (L : Laws P) : AtRow P 115537 124416 :=
  makeRow L 115537 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H]
    ⟨351344,0⟩ ⟨809845,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01346 {P : Nat → Prop} (L : Laws P) : AtRow P 6673 124416 :=
  makeRow L 6673 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H]
    ⟨18041,0⟩ ⟨442429,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01347 {P : Nat → Prop} (L : Laws P) : AtRow P 68881 124416 :=
  makeRow L 68881 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H]
    ⟨220672,0⟩ ⟨652381,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01348 {P : Nat → Prop} (L : Laws P) : AtRow P 59161 124416 :=
  makeRow L 59161 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨213224,0⟩ ⟨206525,139968⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01349 {P : Nat → Prop} (L : Laws P) : AtRow P 121369 124416 :=
  makeRow L 121369 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨415213,0⟩ ⟨276509,139968⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01350 {P : Nat → Prop} (L : Laws P) : AtRow P 105817 124416 :=
  makeRow L 105817 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨229084,0⟩ ⟨259013,139968⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01351 {P : Nat → Prop} (L : Laws P) : AtRow P 51385 124416 :=
  makeRow L 51385 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨131846,0⟩ ⟨197777,139968⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01352 {P : Nat → Prop} (L : Laws P) : AtRow P 113593 124416 :=
  makeRow L 113593 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨230288,0⟩ ⟨267761,139968⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01353 {P : Nat → Prop} (L : Laws P) : AtRow P 20281 124416 :=
  makeRow L 20281 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨64976,0⟩ ⟨162785,139968⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01354 {P : Nat → Prop} (L : Laws P) : AtRow P 94441 124416 :=
  makeRow L 94441 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨201704,0⟩ ⟨623231,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01355 {P : Nat → Prop} (L : Laws P) : AtRow P 32233 124416 :=
  makeRow L 32233 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H]
    ⟨65348,0⟩ ⟨469949,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01356 {P : Nat → Prop} (L : Laws P) : AtRow P 50665 124416 :=
  makeRow L 50665 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H]
    ⟨102715,0⟩ ⟨525245,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01357 {P : Nat → Prop} (L : Laws P) : AtRow P 112873 124416 :=
  makeRow L 112873 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨241070,0⟩ ⟨675719,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01358 {P : Nat → Prop} (L : Laws P) : AtRow P 70825 124416 :=
  makeRow L 70825 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨218317,0⟩ ⟨219647,139968⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01359 {P : Nat → Prop} (L : Laws P) : AtRow P 101929 124416 :=
  makeRow L 101929 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨367363,0⟩ ⟨254639,139968⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01360 {P : Nat → Prop} (L : Laws P) : AtRow P 39721 124416 :=
  makeRow L 39721 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨107371,0⟩ ⟨184655,139968⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01361 {P : Nat → Prop} (L : Laws P) : AtRow P 122665 124416 :=
  makeRow L 122665 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H]
    ⟨448130,0⟩ ⟨741245,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01362 {P : Nat → Prop} (L : Laws P) : AtRow P 55273 124416 :=
  makeRow L 55273 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨177077,0⟩ ⟨202151,139968⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01363 {P : Nat → Prop} (L : Laws P) : AtRow P 117481 124416 :=
  makeRow L 117481 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨452152,0⟩ ⟨272135,139968⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01364 {P : Nat → Prop} (L : Laws P) : AtRow P 111825 124416 :=
  makeRow L 111825 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨363136,0⟩ ⟨559981,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01365 {P : Nat → Prop} (L : Laws P) : AtRow P 96273 124416 :=
  makeRow L 96273 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨231319,0⟩ ⟨523117,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01366 {P : Nat → Prop} (L : Laws P) : AtRow P 34065 124416 :=
  makeRow L 34065 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨109135,0⟩ ⟨375661,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01367 {P : Nat → Prop} (L : Laws P) : AtRow P 56337 124416 :=
  makeRow L 56337 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨152285,0⟩ ⟨642681,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01368 {P : Nat → Prop} (L : Laws P) : AtRow P 71889 124416 :=
  makeRow L 71889 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨259097,0⟩ ⟨697977,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01369 {P : Nat → Prop} (L : Laws P) : AtRow P 108753 124416 :=
  makeRow L 108753 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨293968,0⟩ ⟨552699,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01370 {P : Nat → Prop} (L : Laws P) : AtRow P 15441 124416 :=
  makeRow L 15441 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨37103,0⟩ ⟨331515,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01371 {P : Nat → Prop} (L : Laws P) : AtRow P 77649 124416 :=
  makeRow L 77649 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨248761,0⟩ ⟨478971,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01372 {P : Nat → Prop} (L : Laws P) : AtRow P 93201 124416 :=
  makeRow L 93201 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨358706,0⟩ ⟨515835,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01373 {P : Nat → Prop} (L : Laws P) : AtRow P 17385 124416 :=
  makeRow L 17385 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨41774,0⟩ ⟨336123,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01374 {P : Nat → Prop} (L : Laws P) : AtRow P 79593 124416 :=
  makeRow L 79593 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨254989,0⟩ ⟨483579,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01375 {P : Nat → Prop} (L : Laws P) : AtRow P 1833 124416 :=
  makeRow L 1833 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨6275,0⟩ ⟨299259,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01376 {P : Nat → Prop} (L : Laws P) : AtRow P 64041 124416 :=
  makeRow L 64041 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨230812,0⟩ ⟨446715,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01377 {P : Nat → Prop} (L : Laws P) : AtRow P 32937 124416 :=
  makeRow L 32937 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨105521,0⟩ ⟨372987,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01378 {P : Nat → Prop} (L : Laws P) : AtRow P 61161 124416 :=
  makeRow L 61161 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨195940,0⟩ ⟨659833,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01379 {P : Nat → Prop} (L : Laws P) : AtRow P 123369 124416 :=
  makeRow L 123369 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨278165,0⟩ ⟨881017,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01380 {P : Nat → Prop} (L : Laws P) : AtRow P 83481 124416 :=
  makeRow L 83481 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨300875,0⟩ ⟨492795,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01381 {P : Nat → Prop} (L : Laws P) : AtRow P 21273 124416 :=
  makeRow L 21273 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨55330,0⟩ ⟨345339,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01382 {P : Nat → Prop} (L : Laws P) : AtRow P 67929 124416 :=
  makeRow L 67929 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨137714,0⟩ ⟨455931,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01383 {P : Nat → Prop} (L : Laws P) : AtRow P 106809 124416 :=
  makeRow L 106809 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨225520,0⟩ ⟨548091,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01384 {P : Nat → Prop} (L : Laws P) : AtRow P 13497 124416 :=
  makeRow L 13497 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨32432,0⟩ ⟨326907,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01385 {P : Nat → Prop} (L : Laws P) : AtRow P 75705 124416 :=
  makeRow L 75705 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨242533,0⟩ ⟨474363,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01386 {P : Nat → Prop} (L : Laws P) : AtRow P 89913 124416 :=
  makeRow L 89913 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.I]
    ⟨288050,0⟩ ⟨723363,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01387 {P : Nat → Prop} (L : Laws P) : AtRow P 58809 124416 :=
  makeRow L 58809 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.I]
    ⟨226342,0⟩ ⟨618387,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01388 {P : Nat → Prop} (L : Laws P) : AtRow P 121017 124416 :=
  makeRow L 121017 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.I]
    ⟨472115,0⟩ ⟨828339,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01389 {P : Nat → Prop} (L : Laws P) : AtRow P 110937 124416 :=
  makeRow L 110937 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨266552,0⟩ ⟨278938,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01390 {P : Nat → Prop} (L : Laws P) : AtRow P 17625 124416 :=
  makeRow L 17625 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨53600,0⟩ ⟨168346,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01391 {P : Nat → Prop} (L : Laws P) : AtRow P 79833 124416 :=
  makeRow L 79833 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨295633,0⟩ ⟨242074,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01392 {P : Nat → Prop} (L : Laws P) : AtRow P 2073 124416 :=
  makeRow L 2073 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨5684,0⟩ ⟨149914,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01393 {P : Nat → Prop} (L : Laws P) : AtRow P 64281 124416 :=
  makeRow L 64281 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨247402,0⟩ ⟨223642,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01394 {P : Nat → Prop} (L : Laws P) : AtRow P 25401 124416 :=
  makeRow L 25401 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨61034,0⟩ ⟨177562,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01395 {P : Nat → Prop} (L : Laws P) : AtRow P 108345 124416 :=
  makeRow L 108345 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.R,.H,.I]
    ⟨347099,0⟩ ⟨785571,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01396 {P : Nat → Prop} (L : Laws P) : AtRow P 15033 124416 :=
  makeRow L 15033 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.R,.H,.I]
    ⟨46342,0⟩ ⟨470643,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01397 {P : Nat → Prop} (L : Laws P) : AtRow P 56505 124416 :=
  makeRow L 56505 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨144983,0⟩ ⟨214426,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01398 {P : Nat → Prop} (L : Laws P) : AtRow P 77241 124416 :=
  makeRow L 77241 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.R,.H,.I]
    ⟨156592,0⟩ ⟨680595,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01399 {P : Nat → Prop} (L : Laws P) : AtRow P 118713 124416 :=
  makeRow L 118713 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨380314,0⟩ ⟨288154,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01400 {P : Nat → Prop} (L : Laws P) : AtRow P 51177 124416 :=
  makeRow L 51177 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨163955,0⟩ ⟨263391,186624⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01401 {P : Nat → Prop} (L : Laws P) : AtRow P 60393 124416 :=
  makeRow L 60393 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨183655,0⟩ ⟨219034,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01402 {P : Nat → Prop} (L : Laws P) : AtRow P 122601 124416 :=
  makeRow L 122601 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨392770,0⟩ ⟨292762,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01403 {P : Nat → Prop} (L : Laws P) : AtRow P 44841 124416 :=
  makeRow L 44841 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨161614,0⟩ ⟨200602,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01404 {P : Nat → Prop} (L : Laws P) : AtRow P 107049 124416 :=
  makeRow L 107049 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨260720,0⟩ ⟨274330,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01405 {P : Nat → Prop} (L : Laws P) : AtRow P 75945 124416 :=
  makeRow L 75945 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨243302,0⟩ ⟨237466,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01406 {P : Nat → Prop} (L : Laws P) : AtRow P 11793 124416 :=
  makeRow L 11793 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨37784,0⟩ ⟨161434,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01407 {P : Nat → Prop} (L : Laws P) : AtRow P 74001 124416 :=
  makeRow L 74001 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨177806,0⟩ ⟨235162,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01408 {P : Nat → Prop} (L : Laws P) : AtRow P 27345 124416 :=
  makeRow L 27345 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨65705,0⟩ ⟨179866,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01409 {P : Nat → Prop} (L : Laws P) : AtRow P 58449 124416 :=
  makeRow L 58449 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨126538,0⟩ ⟨216730,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01410 {P : Nat → Prop} (L : Laws P) : AtRow P 120657 124416 :=
  makeRow L 120657 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨386542,0⟩ ⟨290458,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01411 {P : Nat → Prop} (L : Laws P) : AtRow P 50187 124416 :=
  makeRow L 50187 124416
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨101746,0⟩ ⟨206938,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01412 {P : Nat → Prop} (L : Laws P) : AtRow P 19083 124416 :=
  makeRow L 19083 124416
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨61138,0⟩ ⟨170074,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01413 {P : Nat → Prop} (L : Laws P) : AtRow P 81291 124416 :=
  makeRow L 81291 124416
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨292982,0⟩ ⟨243802,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01414 {P : Nat → Prop} (L : Laws P) : AtRow P 21387 124416 :=
  makeRow L 21387 124416
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨52802,0⟩ ⟨415199,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01415 {P : Nat → Prop} (L : Laws P) : AtRow P 114699 124416 :=
  makeRow L 114699 124416
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨392395,0⟩ ⟨425095,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01416 {P : Nat → Prop} (L : Laws P) : AtRow P 33051 124416 :=
  makeRow L 33051 124416
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R]
    ⟨105886,0⟩ ⟨419914,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01417 {P : Nat → Prop} (L : Laws P) : AtRow P 73659 124416 :=
  makeRow L 73659 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨251995,0⟩ ⟨469513,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01418 {P : Nat → Prop} (L : Laws P) : AtRow P 87483 124416 :=
  makeRow L 87483 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨280265,0⟩ ⟨804557,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01419 {P : Nat → Prop} (L : Laws P) : AtRow P 25275 124416 :=
  makeRow L 25275 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨60731,0⟩ ⟨568361,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01420 {P : Nat → Prop} (L : Laws P) : AtRow P 56379 124416 :=
  makeRow L 56379 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨146633,0⟩ ⟨686459,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01421 {P : Nat → Prop} (L : Laws P) : AtRow P 118587 124416 :=
  makeRow L 118587 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨427399,0⟩ ⟨922655,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01422 {P : Nat → Prop} (L : Laws P) : AtRow P 58107 124416 :=
  makeRow L 58107 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨134336,0⟩ ⟨432649,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01423 {P : Nat → Prop} (L : Laws P) : AtRow P 120315 124416 :=
  makeRow L 120315 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨256964,0⟩ ⟨580105,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01424 {P : Nat → Prop} (L : Laws P) : AtRow P 9723 124416 :=
  makeRow L 9723 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨20768,0⟩ ⟨317961,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01425 {P : Nat → Prop} (L : Laws P) : AtRow P 71931 124416 :=
  makeRow L 71931 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨172832,0⟩ ⟨559131,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01426 {P : Nat → Prop} (L : Laws P) : AtRow P 7419 124416 :=
  makeRow L 7419 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨23771,0⟩ ⟨156250,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01427 {P : Nat → Prop} (L : Laws P) : AtRow P 69627 124416 :=
  makeRow L 69627 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨211735,0⟩ ⟨229978,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01428 {P : Nat → Prop} (L : Laws P) : AtRow P 100731 124416 :=
  makeRow L 100731 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨242030,0⟩ ⟨266842,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01429 {P : Nat → Prop} (L : Laws P) : AtRow P 38523 124416 :=
  makeRow L 38523 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨148268,0⟩ ⟨193114,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01430 {P : Nat → Prop} (L : Laws P) : AtRow P 85179 124416 :=
  makeRow L 85179 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨311183,0⟩ ⟨248410,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01431 {P : Nat → Prop} (L : Laws P) : AtRow P 22971 124416 :=
  makeRow L 22971 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨82793,0⟩ ⟨174682,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01432 {P : Nat → Prop} (L : Laws P) : AtRow P 54075 124416 :=
  makeRow L 54075 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨184997,0⟩ ⟨211546,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01433 {P : Nat → Prop} (L : Laws P) : AtRow P 116283 124416 :=
  makeRow L 116283 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨353612,0⟩ ⟨285274,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01434 {P : Nat → Prop} (L : Laws P) : AtRow P 92955 124416 :=
  makeRow L 92955 124416
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨335020,0⟩ ⟨257626,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01435 {P : Nat → Prop} (L : Laws P) : AtRow P 30747 124416 :=
  makeRow L 30747 124416
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨74887,0⟩ ⟨183898,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01436 {P : Nat → Prop} (L : Laws P) : AtRow P 82587 124416 :=
  makeRow L 82587 124416
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨297653,0⟩ ⟨785967,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01437 {P : Nat → Prop} (L : Laws P) : AtRow P 124059 124416 :=
  makeRow L 124059 124416
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨447121,0⟩ ⟨294490,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01438 {P : Nat → Prop} (L : Laws P) : AtRow P 101019 124416 :=
  makeRow L 101019 124416
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨242722,0⟩ ⟨855951,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01439 {P : Nat → Prop} (L : Laws P) : AtRow P 18171 124416 :=
  makeRow L 18171 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨69940,0⟩ ⟨506979,442368⟩ (by decide) (by decide) (by decide) (by decide)

end PrincipiaOneFamily
