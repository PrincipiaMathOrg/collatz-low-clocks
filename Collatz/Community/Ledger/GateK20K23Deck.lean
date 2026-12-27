import Collatz.Community.Ledger.GateK24Deck

/-! # Permit deck for the gate-ray k20 to k23 helper tables

`GateK24Deck.choose` with 55 entries (at indices between 456 and 512, none needed by any k20 to k23 helper) replaced by
interior permits that those helper tables need and the deck lacks. Each new permit is a landed interior book path
(`Row314JointInteriorCore.PathData`) at its receipt index, checked by `Row314CycleDeck.inside`. -/

namespace CollatzConjecture.GateK20K23Deck
open Row314CycleDeck (Permit inside)
open Row314PositiveFloor (Ticket)
open ThreeHeightSixGateCertificates (value)

set_option maxRecDepth 90000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 4096

def k456 : Permit := inside .b41472_6834Path 7 ⟨1375923382066,8349416423424⟩ (by decide +kernel) (by decide +kernel)
def k457 : Permit := inside .b41472_15538Path 5 ⟨3128270676274,8349416423424⟩ (by decide +kernel) (by decide +kernel)
def k458 : Permit := inside .b124416_6322Path 12 ⟨1431949902130,28179280429056⟩ (by decide +kernel) (by decide +kernel)
def k459 : Permit := inside .b41472_23218Path 3 ⟨15776296275250,28179280429056⟩ (by decide +kernel) (by decide +kernel)
def k460 : Permit := inside .b124416_42162Path 8 ⟨10743117599026,31701690482688⟩ (by decide +kernel) (by decide +kernel)
def k461 : Permit := inside .b124416_20658Path 7 ⟨6238593132850,37572373905408⟩ (by decide +kernel) (by decide +kernel)
def k462 : Permit := inside .b124416_89266Path 6 ⟨26957515410226,37572373905408⟩ (by decide +kernel) (by decide +kernel)
def k463 : Permit := inside .b41472_10468Path 3 ⟨10669444125490,42268920643584⟩ (by decide +kernel) (by decide +kernel)
def k464 : Permit := inside .b124416_42162Path 7 ⟨14324156798770,42268920643584⟩ (by decide +kernel) (by decide +kernel)
def k465 : Permit := inside .b124416_44722Path 4 ⟨20258516205874,56358560858112⟩ (by decide +kernel) (by decide +kernel)
def k466 : Permit := inside .b41472_23218Path 4 ⟨33694101517618,60183678025728⟩ (by decide +kernel) (by decide +kernel)
def k467 : Permit := inside .b124416_42162Path 10 ⟨21486235198258,63403380965376⟩ (by decide +kernel) (by decide +kernel)
def k468 : Permit := inside .b41472_3762Path 16 ⟨6470858354482,71328803586048⟩ (by decide +kernel) (by decide +kernel)
def k469 : Permit := inside .b124416_49842Path 15 ⟨28575026599474,71328803586048⟩ (by decide +kernel) (by decide +kernel)
def k470 : Permit := inside .b124416_20658Path 9 ⟨12477186265906,75144747810816⟩ (by decide +kernel) (by decide +kernel)
def k471 : Permit := inside .b41472_21682Path 8 ⟨39286984886578,75144747810816⟩ (by decide +kernel) (by decide +kernel)
def k472 : Permit := inside .b124416_89266Path 3 ⟨60654409684786,84537841287168⟩ (by decide +kernel) (by decide +kernel)
def k473 : Permit := inside .b124416_42162Path 11 ⟨38197751463730,112717121716224⟩ (by decide +kernel) (by decide +kernel)
def k474 : Permit := inside .b124416_49842Path 17 ⟨45155597589298,112717121716224⟩ (by decide +kernel) (by decide +kernel)
def k475 : Permit := inside .b124416_89266Path 7 ⟨86361454397746,120367356051456⟩ (by decide +kernel) (by decide +kernel)
def k476 : Permit := inside .b124416_9906Path 3 ⟨11358722142514,142657607172096⟩ (by decide +kernel) (by decide +kernel)
def k477 : Permit := inside .b124416_20658Path 4 ⟨23687158330162,142657607172096⟩ (by decide +kernel) (by decide +kernel)
def k478 : Permit := inside .b124416_42162Path 5 ⟨54387032776498,160489808068608⟩ (by decide +kernel) (by decide +kernel)
def k479 : Permit := inside .b124416_6322Path 1 ⟨8591703766066,169075682574336⟩ (by decide +kernel) (by decide +kernel)
def k480 : Permit := inside .b124416_20658Path 6 ⟨31582877773618,190210142896128⟩ (by decide +kernel) (by decide +kernel)
def k481 : Permit := inside .b124416_49842Path 14 ⟨76200070931506,190210142896128⟩ (by decide +kernel) (by decide +kernel)
def k482 : Permit := inside .b41472_3762Path 3 ⟨20451110148658,225434243432448⟩ (by decide +kernel) (by decide +kernel)
def k483 : Permit := inside .b41472_3762Path 15 ⟨23007496370482,253613523861504⟩ (by decide +kernel) (by decide +kernel)
def k484 : Permit := inside .b41472_15538Path 13 ⟨95021219418418,253613523861504⟩ (by decide +kernel) (by decide +kernel)
def k485 : Permit := inside .b124416_49842Path 9 ⟨128587619717938,320979616137216⟩ (by decide +kernel) (by decide +kernel)
def k486 : Permit := inside .b124416_20658Path 5 ⟨56147338264114,338151365148672⟩ (by decide +kernel) (by decide +kernel)
def k487 : Permit := inside .b124416_6322Path 17 ⟨25775097002290,507227047723008⟩ (by decide +kernel) (by decide +kernel)
def k488 : Permit := inside .b124416_89266Path 10 ⟨409417265292850,570630428688384⟩ (by decide +kernel) (by decide +kernel)
def k489 : Permit := inside .b124416_9906Path 5 ⟨60579851426866,760840571584512⟩ (by decide +kernel) (by decide +kernel)
def k490 : Permit := inside .b124416_114354Path 5 ⟨699310212562738,760840571584512⟩ (by decide +kernel) (by decide +kernel)
def k491 : Permit := inside .b124416_9906Path 8 ⟨76671374438962,962938848411648⟩ (by decide +kernel) (by decide +kernel)
def k492 : Permit := inside .b41472_3762Path 4 ⟨87356597451058,962938848411648⟩ (by decide +kernel) (by decide +kernel)
def k493 : Permit := inside .b124416_37554Path 2 ⟨306207403397938,1014454095446016⟩ (by decide +kernel) (by decide +kernel)
def k494 : Permit := inside .b124416_46258Path 1 ⟨377177452268338,1014454095446016⟩ (by decide +kernel) (by decide +kernel)
def k495 : Permit := inside .b124416_49842Path 8 ⟨457200425661490,1141260857376768⟩ (by decide +kernel) (by decide +kernel)
def k496 : Permit := inside .b124416_9906Path 6 ⟨121159702853938,1521681143169024⟩ (by decide +kernel) (by decide +kernel)
def k497 : Permit := inside .b41472_21682Path 7 ⟨795561443953714,1521681143169024⟩ (by decide +kernel) (by decide +kernel)
def k498 : Permit := inside .b41472_23218Path 5 ⟨958409998723378,1711891286065152⟩ (by decide +kernel) (by decide +kernel)
def k499 : Permit := inside .b41472_3762Path 5 ⟨184059991337266,2028908190892032⟩ (by decide +kernel) (by decide +kernel)
def k500 : Permit := inside .b124416_20658Path 8 ⟨336884029180210,2028908190892032⟩ (by decide +kernel) (by decide +kernel)
def k501 : Permit := inside .b124416_49842Path 13 ⟨812800756601650,2028908190892032⟩ (by decide +kernel) (by decide +kernel)
def k502 : Permit := inside .b124416_9906Path 9 ⟨242319405634354,3043362286338048⟩ (by decide +kernel) (by decide +kernel)
def k503 : Permit := inside .b41472_6834Path 8 ⟨501524072764210,3043362286338048⟩ (by decide +kernel) (by decide +kernel)
def k504 : Permit := inside .b124416_114354Path 6 ⟨4720343934792754,5135673858195456⟩ (by decide +kernel) (by decide +kernel)
def k505 : Permit := inside .b41472_10468Path 2 ⟨1536399954072370,6086724572676096⟩ (by decide +kernel) (by decide +kernel)
def k506 : Permit := inside .b124416_49842Path 7 ⟨2438402270192434,6086724572676096⟩ (by decide +kernel) (by decide +kernel)
def k507 : Permit := inside .b41472_21682Path 6 ⟨3182245775815474,6086724572676096⟩ (by decide +kernel) (by decide +kernel)
def k508 : Permit := inside .b124416_9906Path 4 ⟨726958217122354,9130086859014144⟩ (by decide +kernel) (by decide +kernel)
def k511 : Permit := inside .b124416_42162Path 9 ⟨3094017868550962,9130086859014144⟩ (by decide +kernel) (by decide +kernel)
def k512 : Permit := inside .b124416_49842Path 16 ⟨4629154309115698,11555266180939776⟩ (by decide +kernel) (by decide +kernel)

/-- The permits above at their indices; every other entry is `GateK24Deck.choose`. -/
def choose (i : ℕ) : Permit :=
  if i < 483 then
    if i < 469 then
      if i < 462 then
        if i < 459 then
          if i < 457 then
            if i < 456 then
              GateK24Deck.choose i
            else
              k456
          else
            if i < 458 then
              k457
            else
              k458
        else
          if i < 460 then
            k459
          else
            if i < 461 then
              k460
            else
              k461
      else
        if i < 465 then
          if i < 463 then
            k462
          else
            if i < 464 then
              k463
            else
              k464
        else
          if i < 467 then
            if i < 466 then
              k465
            else
              k466
          else
            if i < 468 then
              k467
            else
              k468
    else
      if i < 476 then
        if i < 472 then
          if i < 470 then
            k469
          else
            if i < 471 then
              k470
            else
              k471
        else
          if i < 474 then
            if i < 473 then
              k472
            else
              k473
          else
            if i < 475 then
              k474
            else
              k475
      else
        if i < 479 then
          if i < 477 then
            k476
          else
            if i < 478 then
              k477
            else
              k478
        else
          if i < 481 then
            if i < 480 then
              k479
            else
              k480
          else
            if i < 482 then
              k481
            else
              k482
  else
    if i < 497 then
      if i < 490 then
        if i < 486 then
          if i < 484 then
            k483
          else
            if i < 485 then
              k484
            else
              k485
        else
          if i < 488 then
            if i < 487 then
              k486
            else
              k487
          else
            if i < 489 then
              k488
            else
              k489
      else
        if i < 493 then
          if i < 491 then
            k490
          else
            if i < 492 then
              k491
            else
              k492
        else
          if i < 495 then
            if i < 494 then
              k493
            else
              k494
          else
            if i < 496 then
              k495
            else
              k496
    else
      if i < 504 then
        if i < 500 then
          if i < 498 then
            k497
          else
            if i < 499 then
              k498
            else
              k499
        else
          if i < 502 then
            if i < 501 then
              k500
            else
              k501
          else
            if i < 503 then
              k502
            else
              k503
      else
        if i < 507 then
          if i < 505 then
            k504
          else
            if i < 506 then
              k505
            else
              k506
        else
          if i < 511 then
            if i < 508 then
              k507
            else
              if i < 509 then
                k508
              else
                GateK24Deck.choose i
          else
            if i < 512 then
              k511
            else
              if i < 513 then
                k512
              else
                GateK24Deck.choose i

theorem paid (i t : ℕ) : Ticket (value (choose i).form t) := (choose i).paid t

#print axioms paid
end CollatzConjecture.GateK20K23Deck
