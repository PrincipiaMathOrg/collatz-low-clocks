import Collatz.Community.Ledger.Row224HeightThreeIndex

namespace CollatzConjecture.Row224HeightThreeComplete
open Row224HeightThreeIndex

set_option maxRecDepth 60000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 10000

abbrev cap : ℕ := 2^77
abbrev headers : Array Row224HeightThreeDAG.Node := prefix53

private inductive Partition where
  | leaf (index : ℕ)
  | binary (low high : Partition)
  | ternary (low middle high : Partition)

private def Partition.valid : Partition → ℕ → ℕ → Bool
  | .leaf i, a, p =>
    match headers[i]? with
    | some n => decide (n.period ∣ p ∧ a % n.period = n.seed ∧ n.fee ≤ cap)
    | none => false
  | .binary low high, a, p =>
    low.valid a (2*p) && high.valid (a+p) (2*p)
  | .ternary low middle high, a, p =>
    (low.valid a (3*p) && middle.valid (a+p) (3*p)) &&
      high.valid (a+2*p) (3*p)

private def certificate : Partition :=
  .binary
    (.ternary
      (.ternary
        (.binary
          (.binary
            (.binary
              (.ternary
                (.binary
                  (.leaf 51)
                  (.ternary
                    (.ternary
                      (.leaf 709)
                      (.leaf 710)
                      (.leaf 711))
                    (.ternary
                      (.leaf 1019)
                      (.leaf 686)
                      (.leaf 687))
                    (.ternary
                      (.leaf 701)
                      (.leaf 702)
                      (.leaf 703))))
                (.binary
                  (.leaf 83)
                  (.leaf 84))
                (.ternary
                  (.leaf 662)
                  (.leaf 150)
                  (.leaf 297)))
              (.ternary
                (.binary
                  (.leaf 113)
                  (.ternary
                    (.leaf 296)
                    (.leaf 151)
                    (.leaf 662)))
                (.leaf 25)
                (.leaf 34)))
            (.ternary
              (.binary
                (.binary
                  (.leaf 143)
                  (.ternary
                    (.ternary
                      (.leaf 830)
                      (.leaf 831)
                      (.leaf 832))
                    (.leaf 1010)
                    (.leaf 1012)))
                (.ternary
                  (.ternary
                    (.leaf 1032)
                    (.leaf 152)
                    (.leaf 829))
                  (.leaf 1003)
                  (.leaf 295)))
              (.ternary
                (.ternary
                  (.leaf 706)
                  (.leaf 707)
                  (.leaf 708))
                (.ternary
                  (.leaf 688)
                  (.leaf 689)
                  (.leaf 690))
                (.ternary
                  (.leaf 704)
                  (.binary
                    (.binary
                      (.leaf 1018)
                      (.leaf 52))
                    (.leaf 1015))
                  (.leaf 705)))
              (.binary
                (.binary
                  (.leaf 114)
                  (.leaf 115))
                (.binary
                  (.ternary
                    (.leaf 1007)
                    (.leaf 662)
                    (.leaf 299))
                  (.leaf 116)))))
          (.binary
            (.ternary
              (.ternary
                (.binary
                  (.leaf 300)
                  (.leaf 301))
                (.binary
                  (.leaf 153)
                  (.binary
                    (.leaf 1009)
                    (.leaf 476)))
                (.leaf 661))
              (.ternary
                (.ternary
                  (.leaf 826)
                  (.leaf 827)
                  (.leaf 828))
                (.binary
                  (.leaf 305)
                  (.leaf 304))
                (.leaf 997))
              (.ternary
                (.ternary
                  (.leaf 691)
                  (.leaf 1005)
                  (.leaf 692))
                (.ternary
                  (.leaf 698)
                  (.leaf 699)
                  (.leaf 700))
                (.ternary
                  (.binary
                    (.binary
                      (.leaf 1017)
                      (.leaf 478))
                    (.leaf 1014))
                  (.leaf 712)
                  (.leaf 713))))
            (.ternary
              (.binary
                (.binary
                  (.leaf 148)
                  (.leaf 53))
                (.binary
                  (.ternary
                    (.leaf 666)
                    (.ternary
                      (.leaf 694)
                      (.leaf 1023)
                      (.leaf 693))
                    (.ternary
                      (.leaf 695)
                      (.leaf 696)
                      (.leaf 697)))
                  (.leaf 54)))
              (.ternary
                (.leaf 661)
                (.binary
                  (.leaf 303)
                  (.leaf 302))
                (.leaf 679))
              (.binary
                (.leaf 35)
                (.ternary
                  (.leaf 674)
                  (.binary
                    (.leaf 479)
                    (.leaf 1011))
                  (.leaf 306))))))
        (.binary
          (.binary
            (.ternary
              (.leaf 16)
              (.leaf 24)
              (.binary
                (.leaf 43)
                (.leaf 44)))
            (.ternary
              (.binary
                (.leaf 41)
                (.leaf 42))
              (.ternary
                (.binary
                  (.leaf 411)
                  (.leaf 414))
                (.binary
                  (.leaf 413)
                  (.leaf 412))
                (.ternary
                  (.leaf 243)
                  (.leaf 244)
                  (.leaf 245)))
              (.ternary
                (.leaf 652)
                (.ternary
                  (.leaf 933)
                  (.leaf 934)
                  (.leaf 935))
                (.binary
                  (.binary
                    (.leaf 125)
                    (.leaf 230))
                  (.binary
                    (.leaf 126)
                    (.leaf 231))))))
          (.binary
            (.ternary
              (.binary
                (.leaf 46)
                (.ternary
                  (.leaf 232)
                  (.leaf 652)
                  (.binary
                    (.leaf 233)
                    (.leaf 494))))
              (.leaf 19)
              (.binary
                (.leaf 33)
                (.ternary
                  (.ternary
                    (.leaf 796)
                    (.leaf 798)
                    (.leaf 797))
                  (.leaf 419)
                  (.leaf 420))))
            (.ternary
              (.binary
                (.leaf 294)
                (.ternary
                  (.leaf 417)
                  (.ternary
                    (.leaf 794)
                    (.leaf 793)
                    (.leaf 795))
                  (.leaf 418)))
              (.ternary
                (.binary
                  (.binary
                    (.leaf 123)
                    (.leaf 235))
                  (.binary
                    (.leaf 234)
                    (.leaf 124)))
                (.leaf 652)
                (.ternary
                  (.leaf 936)
                  (.leaf 937)
                  (.leaf 938)))
              (.leaf 20))))
        (.ternary
          (.ternary
            (.leaf 637)
            (.binary
              (.binary
                (.ternary
                  (.leaf 866)
                  (.leaf 867)
                  (.leaf 868))
                (.leaf 18))
              (.binary
                (.binary
                  (.binary
                    (.leaf 97)
                    (.leaf 98))
                  (.leaf 212))
                (.binary
                  (.leaf 38)
                  (.leaf 369))))
            (.leaf 638))
          (.binary
            (.binary
              (.leaf 276)
              (.ternary
                (.ternary
                  (.leaf 781)
                  (.leaf 782)
                  (.leaf 783))
                (.leaf 634)
                (.binary
                  (.leaf 374)
                  (.leaf 376))))
            (.ternary
              (.binary
                (.binary
                  (.leaf 371)
                  (.leaf 372))
                (.binary
                  (.leaf 31)
                  (.leaf 373)))
              (.leaf 634)
              (.binary
                (.ternary
                  (.leaf 784)
                  (.leaf 785)
                  (.leaf 786))
                (.ternary
                  (.leaf 787)
                  (.leaf 788)
                  (.leaf 789)))))
          (.ternary
            (.leaf 646)
            (.leaf 647)
            (.leaf 648))))
      (.ternary
        (.ternary
          (.binary
            (.binary
              (.ternary
                (.leaf 509)
                (.leaf 510)
                (.leaf 670))
              (.ternary
                (.leaf 669)
                (.leaf 511)
                (.ternary
                  (.leaf 757)
                  (.leaf 758)
                  (.leaf 759))))
            (.binary
              (.ternary
                (.ternary
                  (.leaf 751)
                  (.leaf 752)
                  (.leaf 753))
                (.leaf 512)
                (.leaf 513))
              (.ternary
                (.leaf 514)
                (.ternary
                  (.leaf 754)
                  (.leaf 755)
                  (.leaf 756))
                (.binary
                  (.leaf 526)
                  (.leaf 527)))))
          (.leaf 10)
          (.binary
            (.binary
              (.binary
                (.binary
                  (.leaf 144)
                  (.leaf 91))
                (.ternary
                  (.leaf 515)
                  (.ternary
                    (.leaf 858)
                    (.leaf 857)
                    (.leaf 859))
                  (.leaf 358)))
              (.binary
                (.leaf 37)
                (.binary
                  (.leaf 93)
                  (.ternary
                    (.leaf 532)
                    (.ternary
                      (.leaf 862)
                      (.leaf 860)
                      (.leaf 861))
                    (.leaf 528)))))
            (.binary
              (.binary
                (.ternary
                  (.leaf 516)
                  (.ternary
                    (.leaf 863)
                    (.leaf 865)
                    (.leaf 864))
                  (.leaf 360))
                (.binary
                  (.leaf 95)
                  (.leaf 96)))
              (.ternary
                (.ternary
                  (.leaf 193)
                  (.leaf 194)
                  (.leaf 195))
                (.leaf 517)
                (.leaf 518)))))
        (.ternary
          (.ternary
            (.binary
              (.binary
                (.ternary
                  (.leaf 804)
                  (.leaf 805)
                  (.leaf 806))
                (.ternary
                  (.leaf 807)
                  (.leaf 808)
                  (.leaf 809)))
              (.leaf 659))
            (.leaf 635)
            (.binary
              (.binary
                (.binary
                  (.leaf 451)
                  (.leaf 452))
                (.binary
                  (.leaf 449)
                  (.leaf 450)))
              (.binary
                (.binary
                  (.leaf 454)
                  (.leaf 453))
                (.binary
                  (.leaf 455)
                  (.leaf 456)))))
          (.ternary
            (.leaf 653)
            (.leaf 654)
            (.leaf 655))
          (.ternary
            (.leaf 642)
            (.leaf 643)
            (.binary
              (.binary
                (.leaf 678)
                (.ternary
                  (.leaf 885)
                  (.leaf 886)
                  (.leaf 887)))
              (.leaf 660))))
        (.leaf 278))
      (.ternary
        (.ternary
          (.binary
            (.ternary
              (.leaf 656)
              (.binary
                (.binary
                  (.leaf 381)
                  (.leaf 382))
                (.binary
                  (.leaf 379)
                  (.leaf 380)))
              (.leaf 657))
            (.ternary
              (.binary
                (.binary
                  (.leaf 388)
                  (.leaf 391))
                (.binary
                  (.leaf 394)
                  (.leaf 393)))
              (.ternary
                (.leaf 987)
                (.leaf 988)
                (.leaf 989))
              (.binary
                (.binary
                  (.leaf 390)
                  (.leaf 389))
                (.binary
                  (.leaf 392)
                  (.leaf 395)))))
          (.ternary
            (.leaf 649)
            (.binary
              (.binary
                (.ternary
                  (.leaf 921)
                  (.leaf 922)
                  (.leaf 923))
                (.binary
                  (.leaf 384)
                  (.leaf 383)))
              (.binary
                (.leaf 682)
                (.leaf 683)))
            (.leaf 650))
          (.binary
            (.leaf 6)
            (.leaf 12)))
        (.ternary
          (.ternary
            (.binary
              (.binary
                (.binary
                  (.leaf 1043)
                  (.leaf 341))
                (.leaf 675))
              (.binary
                (.leaf 1040)
                (.ternary
                  (.leaf 833)
                  (.leaf 834)
                  (.leaf 835))))
            (.binary
              (.binary
                (.binary
                  (.binary
                    (.leaf 85)
                    (.leaf 1053))
                  (.leaf 1046))
                (.ternary
                  (.leaf 1054)
                  (.leaf 1055)
                  (.leaf 838)))
              (.binary
                (.leaf 676)
                (.ternary
                  (.leaf 1056)
                  (.leaf 839)
                  (.leaf 170))))
            (.leaf 636))
          (.ternary
            (.leaf 632)
            (.binary
              (.binary
                (.binary
                  (.leaf 343)
                  (.leaf 344))
                (.binary
                  (.leaf 346)
                  (.leaf 345)))
              (.binary
                (.binary
                  (.leaf 348)
                  (.leaf 347))
                (.binary
                  (.leaf 349)
                  (.leaf 350))))
            (.binary
              (.binary
                (.binary
                  (.ternary
                    (.leaf 171)
                    (.leaf 745)
                    (.leaf 744))
                  (.binary
                    (.leaf 1051)
                    (.leaf 58)))
                (.leaf 1041))
              (.binary
                (.binary
                  (.ternary
                    (.leaf 746)
                    (.leaf 169)
                    (.leaf 747))
                  (.binary
                    (.leaf 1052)
                    (.leaf 59)))
                (.ternary
                  (.leaf 748)
                  (.leaf 749)
                  (.leaf 750)))))
          (.ternary
            (.binary
              (.binary
                (.leaf 1039)
                (.leaf 681))
              (.binary
                (.ternary
                  (.leaf 906)
                  (.leaf 907)
                  (.leaf 908))
                (.leaf 1042)))
            (.leaf 644)
            (.binary
              (.leaf 664)
              (.binary
                (.ternary
                  (.leaf 909)
                  (.leaf 910)
                  (.leaf 911))
                (.ternary
                  (.leaf 912)
                  (.leaf 913)
                  (.leaf 914))))))
        (.ternary
          (.ternary
            (.leaf 538)
            (.leaf 539)
            (.leaf 540))
          (.ternary
            (.leaf 536)
            (.binary
              (.leaf 543)
              (.binary
                (.leaf 549)
                (.leaf 550)))
            (.leaf 537))
          (.binary
            (.ternary
              (.leaf 545)
              (.leaf 546)
              (.binary
                (.ternary
                  (.leaf 609)
                  (.leaf 610)
                  (.binary
                    (.leaf 629)
                    (.binary
                      (.leaf 146)
                      (.leaf 955))))
                (.leaf 555)))
            (.binary
              (.ternary
                (.leaf 554)
                (.leaf 556)
                (.ternary
                  (.leaf 604)
                  (.leaf 605)
                  (.leaf 606)))
              (.ternary
                (.ternary
                  (.leaf 601)
                  (.leaf 602)
                  (.leaf 603))
                (.ternary
                  (.leaf 607)
                  (.leaf 949)
                  (.leaf 608))
                (.ternary
                  (.leaf 611)
                  (.binary
                    (.leaf 630)
                    (.leaf 631))
                  (.leaf 612))))))))
    (.ternary
      (.ternary
        (.binary
          (.ternary
            (.binary
              (.ternary
                (.binary
                  (.leaf 318)
                  (.leaf 319))
                (.ternary
                  (.leaf 733)
                  (.leaf 734)
                  (.leaf 735))
                (.ternary
                  (.leaf 164)
                  (.leaf 738)
                  (.leaf 739)))
              (.ternary
                (.ternary
                  (.leaf 736)
                  (.leaf 737)
                  (.leaf 164))
                (.binary
                  (.leaf 321)
                  (.leaf 320))
                (.leaf 668)))
            (.ternary
              (.binary
                (.binary
                  (.leaf 322)
                  (.leaf 323))
                (.binary
                  (.leaf 325)
                  (.leaf 324)))
              (.leaf 1038)
              (.binary
                (.leaf 677)
                (.ternary
                  (.leaf 844)
                  (.leaf 1057)
                  (.leaf 165))))
            (.ternary
              (.binary
                (.ternary
                  (.leaf 172)
                  (.leaf 173)
                  (.leaf 174))
                (.leaf 680))
              (.binary
                (.binary
                  (.leaf 328)
                  (.leaf 329))
                (.binary
                  (.leaf 326)
                  (.leaf 327)))
              (.ternary
                (.leaf 175)
                (.leaf 176)
                (.leaf 177))))
          (.binary
            (.binary
              (.binary
                (.ternary
                  (.leaf 140)
                  (.leaf 86)
                  (.leaf 57))
                (.ternary
                  (.ternary
                    (.leaf 335)
                    (.ternary
                      (.leaf 731)
                      (.leaf 732)
                      (.leaf 730))
                    (.ternary
                      (.leaf 166)
                      (.leaf 742)
                      (.leaf 743)))
                  (.ternary
                    (.ternary
                      (.leaf 903)
                      (.leaf 904)
                      (.leaf 905))
                    (.leaf 330)
                    (.ternary
                      (.leaf 178)
                      (.leaf 896)
                      (.leaf 897)))
                  (.ternary
                    (.leaf 1050)
                    (.ternary
                      (.leaf 847)
                      (.leaf 845)
                      (.leaf 846))
                    (.leaf 337))))
              (.ternary
                (.ternary
                  (.leaf 1044)
                  (.leaf 336)
                  (.leaf 1048))
                (.ternary
                  (.leaf 1045)
                  (.leaf 331)
                  (.leaf 1049))
                (.leaf 287)))
            (.ternary
              (.binary
                (.leaf 26)
                (.binary
                  (.leaf 56)
                  (.ternary
                    (.leaf 667)
                    (.ternary
                      (.leaf 741)
                      (.leaf 740)
                      (.leaf 167))
                    (.leaf 334))))
              (.ternary
                (.ternary
                  (.leaf 900)
                  (.leaf 901)
                  (.leaf 902))
                (.binary
                  (.leaf 333)
                  (.leaf 332))
                (.ternary
                  (.leaf 898)
                  (.binary
                    (.binary
                      (.leaf 118)
                      (.leaf 179))
                    (.leaf 180))
                  (.leaf 899)))
              (.ternary
                (.binary
                  (.leaf 338)
                  (.leaf 340))
                (.binary
                  (.ternary
                    (.leaf 168)
                    (.leaf 843)
                    (.leaf 842))
                  (.leaf 339))
                (.ternary
                  (.leaf 848)
                  (.leaf 849)
                  (.leaf 850))))))
        (.ternary
          (.binary
            (.binary
              (.ternary
                (.ternary
                  (.leaf 557)
                  (.leaf 558)
                  (.leaf 559))
                (.binary
                  (.ternary
                    (.leaf 617)
                    (.leaf 570)
                    (.leaf 569))
                  (.leaf 440))
                (.ternary
                  (.binary
                    (.leaf 620)
                    (.leaf 621))
                  (.leaf 576)
                  (.leaf 577)))
              (.ternary
                (.ternary
                  (.leaf 574)
                  (.leaf 575)
                  (.binary
                    (.binary
                      (.leaf 952)
                      (.leaf 77))
                    (.leaf 619)))
                (.ternary
                  (.leaf 560)
                  (.leaf 561)
                  (.leaf 562))
                (.ternary
                  (.leaf 571)
                  (.leaf 572)
                  (.leaf 573))))
            (.binary
              (.ternary
                (.ternary
                  (.leaf 566)
                  (.binary
                    (.leaf 613)
                    (.leaf 614))
                  (.leaf 567))
                (.leaf 548)
                (.leaf 547))
              (.ternary
                (.ternary
                  (.leaf 563)
                  (.leaf 564)
                  (.leaf 565))
                (.binary
                  (.ternary
                    (.leaf 615)
                    (.leaf 616)
                    (.leaf 568))
                  (.binary
                    (.leaf 503)
                    (.leaf 504)))
                (.ternary
                  (.leaf 578)
                  (.binary
                    (.leaf 622)
                    (.leaf 623))
                  (.binary
                    (.ternary
                      (.leaf 962)
                      (.leaf 963)
                      (.leaf 964))
                    (.leaf 624))))))
          (.binary
            (.binary
              (.ternary
                (.ternary
                  (.leaf 579)
                  (.leaf 580)
                  (.leaf 581))
                (.ternary
                  (.binary
                    (.leaf 628)
                    (.binary
                      (.leaf 953)
                      (.leaf 141)))
                  (.leaf 589)
                  (.leaf 947))
                (.leaf 553))
              (.ternary
                (.ternary
                  (.leaf 592)
                  (.leaf 593)
                  (.leaf 594))
                (.ternary
                  (.binary
                    (.leaf 625)
                    (.ternary
                      (.leaf 965)
                      (.leaf 966)
                      (.leaf 967)))
                  (.leaf 582)
                  (.leaf 583))
                (.ternary
                  (.leaf 948)
                  (.leaf 590)
                  (.leaf 591))))
            (.binary
              (.ternary
                (.ternary
                  (.leaf 950)
                  (.ternary
                    (.leaf 956)
                    (.leaf 957)
                    (.leaf 958))
                  (.leaf 588))
                (.ternary
                  (.leaf 595)
                  (.leaf 596)
                  (.leaf 597))
                (.ternary
                  (.leaf 586)
                  (.leaf 587)
                  (.ternary
                    (.leaf 959)
                    (.leaf 960)
                    (.leaf 961))))
              (.ternary
                (.ternary
                  (.leaf 584)
                  (.binary
                    (.binary
                      (.ternary
                        (.leaf 974)
                        (.leaf 975)
                        (.leaf 976))
                      (.leaf 129))
                    (.ternary
                      (.leaf 968)
                      (.leaf 969)
                      (.leaf 970)))
                  (.leaf 585))
                (.binary
                  (.binary
                    (.leaf 129)
                    (.ternary
                      (.ternary
                        (.leaf 977)
                        (.leaf 978)
                        (.leaf 979))
                      (.leaf 626)
                      (.leaf 954)))
                  (.ternary
                    (.leaf 951)
                    (.leaf 627)
                    (.ternary
                      (.leaf 971)
                      (.leaf 972)
                      (.leaf 973))))
                (.ternary
                  (.leaf 598)
                  (.leaf 599)
                  (.leaf 600)))))
          (.ternary
            (.leaf 541)
            (.binary
              (.binary
                (.leaf 551)
                (.leaf 552))
              (.leaf 544))
            (.leaf 542)))
        (.ternary
          (.leaf 1)
          (.binary
            (.ternary
              (.binary
                (.binary
                  (.leaf 405)
                  (.leaf 407))
                (.binary
                  (.leaf 410)
                  (.leaf 409)))
              (.leaf 658)
              (.binary
                (.binary
                  (.leaf 406)
                  (.ternary
                    (.leaf 992)
                    (.leaf 790)
                    (.leaf 993)))
                (.binary
                  (.leaf 981)
                  (.binary
                    (.ternary
                      (.leaf 791)
                      (.leaf 792)
                      (.leaf 994))
                    (.leaf 72)))))
            (.ternary
              (.ternary
                (.leaf 984)
                (.leaf 985)
                (.leaf 986))
              (.binary
                (.binary
                  (.leaf 401)
                  (.leaf 403))
                (.binary
                  (.leaf 397)
                  (.leaf 400)))
              (.binary
                (.binary
                  (.leaf 399)
                  (.leaf 398))
                (.binary
                  (.leaf 402)
                  (.leaf 404)))))
          (.ternary
            (.binary
              (.binary
                (.ternary
                  (.leaf 924)
                  (.leaf 925)
                  (.leaf 926))
                (.ternary
                  (.leaf 927)
                  (.leaf 928)
                  (.leaf 929)))
              (.binary
                (.leaf 22)
                (.ternary
                  (.leaf 990)
                  (.leaf 991)
                  (.leaf 930))))
            (.leaf 651)
            (.binary
              (.binary
                (.leaf 684)
                (.binary
                  (.leaf 980)
                  (.binary
                    (.leaf 983)
                    (.leaf 491))))
              (.leaf 665)))))
      (.binary
        (.binary
          (.ternary
            (.ternary
              (.ternary
                (.leaf 633)
                (.binary
                  (.binary
                    (.leaf 202)
                    (.leaf 484))
                  (.binary
                    (.ternary
                      (.leaf 772)
                      (.leaf 213)
                      (.leaf 771))
                    (.leaf 65)))
                (.ternary
                  (.leaf 778)
                  (.leaf 779)
                  (.leaf 780)))
              (.binary
                (.ternary
                  (.leaf 200)
                  (.leaf 645)
                  (.binary
                    (.leaf 486)
                    (.leaf 201)))
                (.binary
                  (.ternary
                    (.ternary
                      (.leaf 214)
                      (.leaf 917)
                      (.leaf 918))
                    (.leaf 645)
                    (.ternary
                      (.leaf 215)
                      (.leaf 915)
                      (.leaf 216)))
                  (.leaf 119)))
              (.binary
                (.binary
                  (.leaf 102)
                  (.ternary
                    (.leaf 199)
                    (.ternary
                      (.leaf 873)
                      (.leaf 217)
                      (.leaf 872))
                    (.leaf 639)))
                (.ternary
                  (.leaf 639)
                  (.leaf 204)
                  (.leaf 205))))
            (.binary
              (.ternary
                (.binary
                  (.leaf 142)
                  (.ternary
                    (.ternary
                      (.leaf 1016)
                      (.leaf 726)
                      (.leaf 727))
                    (.ternary
                      (.leaf 1020)
                      (.leaf 714)
                      (.leaf 715))
                    (.ternary
                      (.leaf 724)
                      (.leaf 725)
                      (.leaf 1025))))
                (.ternary
                  (.leaf 999)
                  (.leaf 1002)
                  (.leaf 313))
                (.ternary
                  (.leaf 157)
                  (.leaf 315)
                  (.leaf 663)))
              (.binary
                (.ternary
                  (.ternary
                    (.leaf 314)
                    (.leaf 158)
                    (.leaf 663))
                  (.ternary
                    (.leaf 1031)
                    (.ternary
                      (.leaf 820)
                      (.leaf 821)
                      (.leaf 819))
                    (.ternary
                      (.leaf 813)
                      (.leaf 159)
                      (.leaf 160)))
                  (.ternary
                    (.ternary
                      (.leaf 715)
                      (.leaf 1022)
                      (.leaf 714))
                    (.ternary
                      (.leaf 161)
                      (.leaf 724)
                      (.leaf 725))
                    (.ternary
                      (.leaf 1021)
                      (.leaf 726)
                      (.leaf 727))))
                (.ternary
                  (.leaf 55)
                  (.leaf 117)
                  (.leaf 82))))
            (.ternary
              (.ternary
                (.leaf 685)
                (.binary
                  (.binary
                    (.leaf 238)
                    (.leaf 250))
                  (.binary
                    (.leaf 145)
                    (.ternary
                      (.leaf 249)
                      (.leaf 942)
                      (.leaf 943))))
                (.ternary
                  (.leaf 944)
                  (.leaf 945)
                  (.leaf 946)))
              (.leaf 0)
              (.binary
                (.binary
                  (.ternary
                    (.leaf 426)
                    (.leaf 427)
                    (.ternary
                      (.leaf 803)
                      (.leaf 802)
                      (.leaf 248)))
                  (.leaf 76))
                (.ternary
                  (.leaf 428)
                  (.leaf 429)
                  (.leaf 239)))))
          (.ternary
            (.ternary
              (.leaf 0)
              (.ternary
                (.binary
                  (.leaf 422)
                  (.leaf 424))
                (.ternary
                  (.leaf 246)
                  (.leaf 247)
                  (.leaf 801))
                (.binary
                  (.leaf 423)
                  (.leaf 425)))
              (.binary
                (.ternary
                  (.leaf 236)
                  (.leaf 237)
                  (.leaf 421))
                (.leaf 277)))
            (.ternary
              (.binary
                (.ternary
                  (.leaf 639)
                  (.ternary
                    (.leaf 874)
                    (.leaf 876)
                    (.leaf 875))
                  (.leaf 206))
                (.leaf 39))
              (.ternary
                (.ternary
                  (.leaf 775)
                  (.leaf 776)
                  (.leaf 777))
                (.leaf 633)
                (.binary
                  (.binary
                    (.leaf 66)
                    (.leaf 485))
                  (.ternary
                    (.leaf 773)
                    (.leaf 220)
                    (.leaf 774))))
              (.binary
                (.ternary
                  (.leaf 645)
                  (.binary
                    (.leaf 207)
                    (.leaf 487))
                  (.ternary
                    (.leaf 218)
                    (.leaf 219)
                    (.leaf 916)))
                (.leaf 288)))
            (.ternary
              (.binary
                (.ternary
                  (.leaf 312)
                  (.leaf 1001)
                  (.leaf 1004))
                (.ternary
                  (.leaf 1028)
                  (.binary
                    (.leaf 1033)
                    (.leaf 1034))
                  (.ternary
                    (.leaf 814)
                    (.leaf 1058)
                    (.leaf 162))))
              (.leaf 14)
              (.ternary
                (.leaf 663)
                (.binary
                  (.leaf 317)
                  (.leaf 316))
                (.leaf 163)))))
        (.ternary
          (.ternary
            (.ternary
              (.binary
                (.ternary
                  (.leaf 1029)
                  (.leaf 1030)
                  (.binary
                    (.leaf 274)
                    (.leaf 1036)))
                (.leaf 672))
              (.leaf 996)
              (.binary
                (.binary
                  (.leaf 1000)
                  (.binary
                    (.leaf 1008)
                    (.leaf 480)))
                (.leaf 673)))
            (.ternary
              (.leaf 995)
              (.ternary
                (.leaf 154)
                (.leaf 155)
                (.leaf 1026))
              (.binary
                (.binary
                  (.leaf 309)
                  (.leaf 308))
                (.binary
                  (.leaf 310)
                  (.leaf 311))))
            (.ternary
              (.binary
                (.ternary
                  (.binary
                    (.leaf 1013)
                    (.binary
                      (.leaf 481)
                      (.leaf 1024)))
                  (.leaf 720)
                  (.leaf 721))
                (.ternary
                  (.leaf 722)
                  (.leaf 1006)
                  (.leaf 723)))
              (.ternary
                (.binary
                  (.leaf 716)
                  (.leaf 719))
                (.binary
                  (.leaf 718)
                  (.leaf 717))
                (.leaf 998))
              (.ternary
                (.leaf 156)
                (.binary
                  (.leaf 729)
                  (.leaf 728))
                (.leaf 1027))))
          (.binary
            (.ternary
              (.leaf 281)
              (.binary
                (.binary
                  (.leaf 103)
                  (.leaf 104))
                (.binary
                  (.leaf 105)
                  (.leaf 106)))
              (.binary
                (.ternary
                  (.leaf 633)
                  (.leaf 366)
                  (.binary
                    (.leaf 488)
                    (.leaf 208)))
                (.leaf 289)))
            (.ternary
              (.binary
                (.binary
                  (.leaf 149)
                  (.leaf 67))
                (.binary
                  (.leaf 68)
                  (.ternary
                    (.leaf 209)
                    (.leaf 365)
                    (.leaf 633))))
              (.ternary
                (.ternary
                  (.leaf 221)
                  (.leaf 222)
                  (.leaf 223))
                (.leaf 645)
                (.ternary
                  (.leaf 224)
                  (.leaf 225)
                  (.leaf 226)))
              (.ternary
                (.leaf 639)
                (.binary
                  (.binary
                    (.leaf 490)
                    (.leaf 210))
                  (.binary
                    (.leaf 211)
                    (.leaf 489)))
                (.ternary
                  (.leaf 227)
                  (.leaf 228)
                  (.leaf 229)))))
          (.ternary
            (.binary
              (.binary
                (.binary
                  (.leaf 75)
                  (.ternary
                    (.leaf 240)
                    (.leaf 430)
                    (.leaf 431)))
                (.ternary
                  (.leaf 432)
                  (.leaf 433)
                  (.ternary
                    (.leaf 800)
                    (.leaf 799)
                    (.leaf 251))))
              (.ternary
                (.leaf 671)
                (.binary
                  (.leaf 436)
                  (.leaf 435))
                (.binary
                  (.leaf 434)
                  (.leaf 437))))
            (.leaf 0)
            (.binary
              (.binary
                (.leaf 47)
                (.ternary
                  (.leaf 241)
                  (.leaf 242)
                  (.leaf 439)))
              (.binary
                (.binary
                  (.leaf 127)
                  (.leaf 128))
                (.leaf 48))))))
      (.ternary
        (.binary
          (.binary
            (.ternary
              (.binary
                (.binary
                  (.leaf 73)
                  (.leaf 74))
                (.leaf 32))
              (.leaf 23)
              (.binary
                (.binary
                  (.leaf 107)
                  (.leaf 108))
                (.leaf 40)))
            (.ternary
              (.leaf 285)
              (.leaf 284)
              (.leaf 286)))
          (.leaf 279))
        (.ternary
          (.binary
            (.binary
              (.binary
                (.leaf 36)
                (.binary
                  (.ternary
                    (.leaf 184)
                    (.ternary
                      (.leaf 855)
                      (.leaf 856)
                      (.leaf 854))
                    (.leaf 519))
                  (.leaf 88)))
              (.ternary
                (.ternary
                  (.leaf 187)
                  (.leaf 188)
                  (.leaf 189))
                (.leaf 520)
                (.ternary
                  (.leaf 853)
                  (.leaf 197)
                  (.leaf 198))))
            (.binary
              (.binary
                (.ternary
                  (.leaf 529)
                  (.leaf 521)
                  (.leaf 530))
                (.binary
                  (.leaf 89)
                  (.leaf 90)))
              (.leaf 280)))
          (.binary
            (.binary
              (.leaf 508)
              (.ternary
                (.ternary
                  (.leaf 190)
                  (.leaf 191)
                  (.leaf 192))
                (.ternary
                  (.leaf 760)
                  (.leaf 761)
                  (.leaf 762))
                (.leaf 522)))
            (.binary
              (.ternary
                (.leaf 523)
                (.leaf 524)
                (.ternary
                  (.leaf 763)
                  (.leaf 764)
                  (.leaf 765)))
              (.ternary
                (.leaf 181)
                (.leaf 525)
                (.binary
                  (.leaf 361)
                  (.binary
                    (.leaf 534)
                    (.leaf 186))))))
          (.leaf 10))
        (.ternary
          (.ternary
            (.leaf 640)
            (.binary
              (.binary
                (.ternary
                  (.leaf 269)
                  (.leaf 270)
                  (.leaf 877))
                (.ternary
                  (.leaf 878)
                  (.leaf 879)
                  (.leaf 880)))
              (.binary
                (.ternary
                  (.leaf 264)
                  (.leaf 881)
                  (.leaf 265))
                (.ternary
                  (.leaf 882)
                  (.leaf 883)
                  (.leaf 884))))
            (.leaf 641))
          (.binary
            (.binary
              (.ternary
                (.binary
                  (.leaf 467)
                  (.leaf 469))
                (.ternary
                  (.leaf 810)
                  (.leaf 811)
                  (.leaf 812))
                (.binary
                  (.leaf 468)
                  (.leaf 470)))
              (.ternary
                (.binary
                  (.leaf 471)
                  (.leaf 474))
                (.binary
                  (.leaf 473)
                  (.leaf 472))
                (.ternary
                  (.leaf 271)
                  (.leaf 272)
                  (.leaf 273))))
            (.binary
              (.binary
                (.ternary
                  (.leaf 254)
                  (.leaf 458)
                  (.leaf 459))
                (.ternary
                  (.leaf 460)
                  (.leaf 461)
                  (.leaf 462)))
              (.ternary
                (.binary
                  (.leaf 463)
                  (.leaf 465))
                (.ternary
                  (.leaf 266)
                  (.leaf 267)
                  (.leaf 268))
                (.binary
                  (.leaf 464)
                  (.leaf 466)))))
          (.binary
            (.binary
              (.binary
                (.binary
                  (.leaf 134)
                  (.leaf 135))
                (.leaf 256))
              (.binary
                (.leaf 50)
                (.binary
                  (.leaf 255)
                  (.leaf 136))))
            (.binary
              (.binary
                (.leaf 259)
                (.binary
                  (.leaf 258)
                  (.leaf 137)))
              (.binary
                (.binary
                  (.leaf 138)
                  (.leaf 262))
                (.leaf 263)))))))

private theorem certificate_valid : certificate.valid 0 1 = true := by
  decide +kernel

private theorem split_index (a p k r : ℕ) :
    a+p*k = a+p*(k%r)+(r*p)*(k/r) := by
  calc
    _ = a+p*(k%r+r*(k/r)) :=
      congrArg (fun j : ℕ => a+p*j) (Nat.mod_add_div k r).symm
    _ = _ := by ring

private theorem Partition.sound {tree : Partition} {a p k : ℕ}
    (valid : tree.valid a p = true) :
    ∃ (i : ℕ) (n : Row224HeightThreeDAG.Node), headers[i]?=some n ∧
      (a+p*k)%n.period=n.seed ∧ n.fee≤cap := by
  induction tree generalizing a p k with
  | leaf i =>
    unfold Partition.valid at valid
    cases eq : headers[i]? with
    | none => simp [eq] at valid
    | some n =>
      rw [eq] at valid
      obtain ⟨⟨w,div⟩,phase,fee⟩ := of_decide_eq_true valid
      refine ⟨i,n,eq,?_,fee⟩
      rw [div,Nat.mul_assoc,Nat.add_mul_mod_self_left,phase]
  | binary lo hi ihLo ihHi =>
    obtain ⟨okLo,okHi⟩ := Bool.and_eq_true_iff.mp valid
    have eq := split_index a p k 2
    have phase : k%2=0 ∨ k%2=1 := by omega
    rcases phase with phase|phase
    · rw [eq,phase,Nat.mul_zero,Nat.add_zero]
      exact ihLo okLo
    · rw [eq,phase,Nat.mul_one]
      exact ihHi okHi
  | ternary lo mid hi ihLo ihMid ihHi =>
    obtain ⟨left,okHi⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨okLo,okMid⟩ := Bool.and_eq_true_iff.mp left
    have eq := split_index a p k 3
    have phase : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
    rcases phase with phase|phase|phase
    · rw [eq,phase,Nat.mul_zero,Nat.add_zero]
      exact ihLo okLo
    · rw [eq,phase,Nat.mul_one]
      exact ihMid okMid
    · rw [eq,phase,Nat.mul_comm p 2]
      exact ihHi okHi

/-- Every height-three index has a certified address with a uniformly bounded fee. -/
theorem select (t : ℕ) :
    ∃ (i : ℕ) (n : Row224HeightThreeDAG.Node), headers[i]?=some n ∧ t%n.period=n.seed ∧ n.fee≤cap := by
  simpa only [one_mul,zero_add] using Partition.sound (k:=t) certificate_valid

#print axioms select
end CollatzConjecture.Row224HeightThreeComplete
