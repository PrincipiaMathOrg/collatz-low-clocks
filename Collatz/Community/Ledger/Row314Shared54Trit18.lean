import Collatz.Community.Ledger.Row314Shared54Grants18B00
import Collatz.Community.Ledger.Row314Shared54Grants18B01
import Collatz.Community.Ledger.Row314Shared54Grants18B02
import Collatz.Community.Ledger.Row314Shared54Grants18B03
import Collatz.Community.Ledger.Row314Shared54Grants18B04
import Collatz.Community.Ledger.Row314Shared54Grants18B05
import Collatz.Community.Ledger.Row314Shared54Grants18B06
import Collatz.Community.Ledger.Row314Shared54Grants18B07
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_3663_6561 : Span 3663 6561 := trits (r:=3663) (m:=6561) grant2709 grant5798 grant2710

theorem part_1476_2187 : Span 1476 2187 := trits (r:=1476) (m:=2187) grant2712 part_3663_6561 grant2711

theorem part_18_729 : Span 18 729 := trits (r:=18) (m:=729) grant2713 grant2708 part_1476_2187

theorem part_15570_19683 : Span 15570 19683 := trits (r:=15570) (m:=19683) grant2722 grant2723 grant2724

theorem part_2448_6561 : Span 2448 6561 := trits (r:=2448) (m:=6561) grant2725 grant2721 part_15570_19683

theorem part_11196_19683 : Span 11196 19683 := trits (r:=11196) (m:=19683) grant2718 grant2719 grant2720

theorem part_17757_19683 : Span 17757 19683 := trits (r:=17757) (m:=19683) grant2716 grant2714 grant2715

theorem part_4635_6561 : Span 4635 6561 := trits (r:=4635) (m:=6561) grant2717 part_11196_19683 part_17757_19683

theorem part_261_2187 : Span 261 2187 := trits (r:=261) (m:=2187) grant5678 part_2448_6561 part_4635_6561

theorem part_990_2187 : Span 990 2187 := trits (r:=990) (m:=2187) grant2728 grant2726 grant2727

theorem part_261_729 : Span 261 729 := trits (r:=261) (m:=729) part_261_2187 part_990_2187 grant2729

theorem part_504_2187 : Span 504 2187 := trits (r:=504) (m:=2187) grant2749 grant2747 grant2748

theorem part_4149_6561 : Span 4149 6561 := trits (r:=4149) (m:=6561) grant2732 grant2730 grant2731

theorem part_144117_531441 : Span 144117 531441 := trits (r:=144117) (m:=531441) grant2735 grant2736 grant2737

theorem part_144117_177147 : Span 144117 177147 := trits (r:=144117) (m:=177147) part_144117_531441 grant2738 grant2739

theorem part_26019_59049 : Span 26019 59049 := trits (r:=26019) (m:=59049) grant2740 grant2741 part_144117_177147

theorem part_6336_19683 : Span 6336 19683 := trits (r:=6336) (m:=19683) grant2734 part_26019_59049 grant2733

theorem part_19458_19683 : Span 19458 19683 := trits (r:=19458) (m:=19683) grant2743 grant2744 grant2745

theorem part_6336_6561 : Span 6336 6561 := trits (r:=6336) (m:=6561) part_6336_19683 grant2742 part_19458_19683

theorem part_1962_2187 : Span 1962 2187 := trits (r:=1962) (m:=2187) grant2746 part_4149_6561 part_6336_6561

theorem part_504_729 : Span 504 729 := trits (r:=504) (m:=729) part_504_2187 grant2750 part_1962_2187

theorem part_18_243 : Span 18 243 := trits (r:=18) (m:=243) part_18_729 part_261_729 part_504_729

theorem part_828_2187 : Span 828 2187 := trits (r:=828) (m:=2187) grant2755 grant2756 grant2757

theorem part_3744_19683 : Span 3744 19683 := trits (r:=3744) (m:=19683) grant2766 grant2767 grant2765

theorem part_10305_19683 : Span 10305 19683 := trits (r:=10305) (m:=19683) grant2759 grant2760 grant2761

theorem part_16866_19683 : Span 16866 19683 := trits (r:=16866) (m:=19683) grant2763 grant2764 grant2762

theorem part_3744_6561 : Span 3744 6561 := trits (r:=3744) (m:=6561) part_3744_19683 part_10305_19683 part_16866_19683

theorem part_1557_2187 : Span 1557 2187 := trits (r:=1557) (m:=2187) grant5654 part_3744_6561 grant2758

theorem part_99_729 : Span 99 729 := trits (r:=99) (m:=729) grant5539 part_828_2187 part_1557_2187

theorem part_342_6561 : Span 342 6561 := trits (r:=342) (m:=6561) grant2773 grant2774 grant2772

theorem part_2529_6561 : Span 2529 6561 := trits (r:=2529) (m:=6561) grant2776 grant5746 grant2775

theorem part_4716_6561 : Span 4716 6561 := trits (r:=4716) (m:=6561) grant2777 grant2778 grant2779

theorem part_342_2187 : Span 342 2187 := trits (r:=342) (m:=2187) part_342_6561 part_2529_6561 part_4716_6561

theorem part_1071_2187 : Span 1071 2187 := trits (r:=1071) (m:=2187) grant5710 grant2781 grant2780

theorem part_6174_6561 : Span 6174 6561 := trits (r:=6174) (m:=6561) grant2769 grant2770 grant2771

theorem part_1800_2187 : Span 1800 2187 := trits (r:=1800) (m:=2187) grant5557 grant2768 part_6174_6561

theorem part_342_729 : Span 342 729 := trits (r:=342) (m:=729) part_342_2187 part_1071_2187 part_1800_2187

theorem part_2043_2187 : Span 2043 2187 := trits (r:=2043) (m:=2187) grant2753 grant2754 grant2752

theorem part_585_729 : Span 585 729 := trits (r:=585) (m:=729) grant5466 grant2751 part_2043_2187

theorem part_99_243 : Span 99 243 := trits (r:=99) (m:=243) part_99_729 part_342_729 part_585_729

theorem part_909_2187 : Span 909 2187 := trits (r:=909) (m:=2187) grant2677 grant2678 grant2679

theorem part_6012_19683 : Span 6012 19683 := trits (r:=6012) (m:=19683) grant2683 grant2681 grant2682

theorem part_12573_19683 : Span 12573 19683 := trits (r:=12573) (m:=19683) grant2684 grant2685 grant2686

theorem part_6012_6561 : Span 6012 6561 := trits (r:=6012) (m:=6561) part_6012_19683 part_12573_19683 grant2680

theorem part_1638_2187 : Span 1638 2187 := trits (r:=1638) (m:=2187) grant2687 grant2688 part_6012_6561

theorem part_180_729 : Span 180 729 := trits (r:=180) (m:=729) grant2689 part_909_2187 part_1638_2187

theorem part_666_2187 : Span 666 2187 := trits (r:=666) (m:=2187) grant2693 grant2694 grant2692

theorem part_1395_19683 : Span 1395 19683 := trits (r:=1395) (m:=19683) grant2704 grant2702 grant2703

theorem part_7956_19683 : Span 7956 19683 := trits (r:=7956) (m:=19683) grant2705 grant2706 grant2707

theorem part_1395_6561 : Span 1395 6561 := trits (r:=1395) (m:=6561) part_1395_19683 part_7956_19683 grant2701

theorem part_3582_19683 : Span 3582 19683 := trits (r:=3582) (m:=19683) grant2696 grant2697 grant2695

theorem part_3582_6561 : Span 3582 6561 := trits (r:=3582) (m:=6561) part_3582_19683 grant2698 grant2699

theorem part_1395_2187 : Span 1395 2187 := trits (r:=1395) (m:=2187) part_1395_6561 part_3582_6561 grant2700

theorem part_666_729 : Span 666 729 := trits (r:=666) (m:=729) part_666_2187 part_1395_2187 grant2691

theorem part_180_243 : Span 180 243 := trits (r:=180) (m:=243) part_180_729 grant2690 part_666_729

theorem part_18_81 : Span 18 81 := trits (r:=18) (m:=81) part_18_243 part_99_243 part_180_243

theorem part_109395_177147 : Span 109395 177147 := trits (r:=109395) (m:=177147) grant2522 grant2523 grant2524

theorem part_50346_59049 : Span 50346 59049 := trits (r:=50346) (m:=59049) grant2525 part_109395_177147 grant5272

theorem part_10980_19683 : Span 10980 19683 := trits (r:=10980) (m:=19683) grant2526 grant2527 part_50346_59049

theorem part_4419_6561 : Span 4419 6561 := trits (r:=4419) (m:=6561) grant5786 part_10980_19683 grant5820

theorem part_45_2187 : Span 45 2187 := trits (r:=45) (m:=2187) grant2528 grant5976 part_4419_6561

theorem part_774_6561 : Span 774 6561 := trits (r:=774) (m:=6561) grant2531 grant2529 grant2530

theorem part_2961_6561 : Span 2961 6561 := trits (r:=2961) (m:=6561) grant2532 grant2533 grant2534

theorem part_774_2187 : Span 774 2187 := trits (r:=774) (m:=2187) part_774_6561 part_2961_6561 grant2535

theorem part_10251_19683 : Span 10251 19683 := trits (r:=10251) (m:=19683) grant2515 grant2513 grant2514

theorem part_16812_19683 : Span 16812 19683 := trits (r:=16812) (m:=19683) grant2516 grant2517 grant2518

theorem part_3690_6561 : Span 3690 6561 := trits (r:=3690) (m:=6561) grant2519 part_10251_19683 part_16812_19683

theorem part_1503_2187 : Span 1503 2187 := trits (r:=1503) (m:=2187) grant2521 part_3690_6561 grant2520

theorem part_45_729 : Span 45 729 := trits (r:=45) (m:=729) part_45_2187 part_774_2187 part_1503_2187

theorem part_288_6561 : Span 288 6561 := trits (r:=288) (m:=6561) grant2494 grant2495 grant2496

theorem part_288_2187 : Span 288 2187 := trits (r:=288) (m:=2187) part_288_6561 grant2497 grant2493

theorem part_9765_19683 : Span 9765 19683 := trits (r:=9765) (m:=19683) grant2501 grant2499 grant2500

theorem part_3204_6561 : Span 3204 6561 := trits (r:=3204) (m:=6561) grant2498 part_9765_19683 grant2502

theorem part_1017_2187 : Span 1017 2187 := trits (r:=1017) (m:=2187) grant2504 part_3204_6561 grant2503

theorem part_288_729 : Span 288 729 := trits (r:=288) (m:=729) part_288_2187 part_1017_2187 grant2505

theorem part_531_2187 : Span 531 2187 := trits (r:=531) (m:=2187) grant2511 grant2509 grant2510

theorem part_1989_2187 : Span 1989 2187 := trits (r:=1989) (m:=2187) grant2508 grant2506 grant2507

theorem part_531_729 : Span 531 729 := trits (r:=531) (m:=729) part_531_2187 grant2512 part_1989_2187

theorem part_45_243 : Span 45 243 := trits (r:=45) (m:=243) part_45_729 part_288_729 part_531_729

theorem part_2313_6561 : Span 2313 6561 := trits (r:=2313) (m:=6561) grant2538 grant2536 grant2537

theorem part_126_2187 : Span 126 2187 := trits (r:=126) (m:=2187) grant5727 part_2313_6561 grant2539

theorem part_126_729 : Span 126 729 := trits (r:=126) (m:=729) part_126_2187 grant2540 grant5501

theorem part_369_729 : Span 369 729 := trits (r:=369) (m:=729) grant2542 grant2543 grant2541

theorem part_2799_6561 : Span 2799 6561 := trits (r:=2799) (m:=6561) grant5812 grant2557 grant2558

theorem part_612_2187 : Span 612 2187 := trits (r:=612) (m:=2187) grant2556 part_2799_6561 grant2555

theorem part_1341_19683 : Span 1341 19683 := trits (r:=1341) (m:=19683) grant2548 grant2549 grant2547

theorem part_14463_19683 : Span 14463 19683 := trits (r:=14463) (m:=19683) grant2545 grant2546 grant2544

theorem part_1341_6561 : Span 1341 6561 := trits (r:=1341) (m:=6561) part_1341_19683 grant2550 part_14463_19683

theorem part_1341_2187 : Span 1341 2187 := trits (r:=1341) (m:=2187) part_1341_6561 grant2551 grant5707

theorem part_2070_2187 : Span 2070 2187 := trits (r:=2070) (m:=2187) grant2553 grant2554 grant2552

theorem part_612_729 : Span 612 729 := trits (r:=612) (m:=729) part_612_2187 part_1341_2187 part_2070_2187

theorem part_126_243 : Span 126 243 := trits (r:=126) (m:=243) part_126_729 part_369_729 part_612_729

theorem part_207_6561 : Span 207 6561 := trits (r:=207) (m:=6561) grant2581 grant2582 grant5788

theorem part_2394_6561 : Span 2394 6561 := trits (r:=2394) (m:=6561) grant5737 grant2584 grant2583

theorem part_4581_6561 : Span 4581 6561 := trits (r:=4581) (m:=6561) grant2579 grant5862 grant2580

theorem part_207_2187 : Span 207 2187 := trits (r:=207) (m:=2187) part_207_6561 part_2394_6561 part_4581_6561

theorem part_11871_19683 : Span 11871 19683 := trits (r:=11871) (m:=19683) grant2589 grant2590 grant2588

theorem part_5310_6561 : Span 5310 6561 := trits (r:=5310) (m:=6561) grant2587 part_11871_19683 grant2586

theorem part_936_2187 : Span 936 2187 := trits (r:=936) (m:=2187) grant2591 grant2585 part_5310_6561

theorem part_1665_6561 : Span 1665 6561 := trits (r:=1665) (m:=6561) grant2571 grant2572 grant2573

theorem part_3852_19683 : Span 3852 19683 := trits (r:=3852) (m:=19683) grant2576 grant2577 grant2575

theorem part_3852_6561 : Span 3852 6561 := trits (r:=3852) (m:=6561) part_3852_19683 grant2578 grant2574

theorem part_1665_2187 : Span 1665 2187 := trits (r:=1665) (m:=2187) part_1665_6561 part_3852_6561 grant2570

theorem part_207_729 : Span 207 729 := trits (r:=207) (m:=729) part_207_2187 part_936_2187 part_1665_2187

theorem part_4824_6561 : Span 4824 6561 := trits (r:=4824) (m:=6561) grant2603 grant2601 grant2602

theorem part_450_2187 : Span 450 2187 := trits (r:=450) (m:=2187) grant2604 grant2600 part_4824_6561

theorem part_1908_19683 : Span 1908 19683 := trits (r:=1908) (m:=19683) grant2599 grant2597 grant2598

theorem part_1908_6561 : Span 1908 6561 := trits (r:=1908) (m:=6561) part_1908_19683 grant2595 grant2596

theorem part_1908_2187 : Span 1908 2187 := trits (r:=1908) (m:=2187) part_1908_6561 grant2593 grant2594

theorem part_450_729 : Span 450 729 := trits (r:=450) (m:=729) part_450_2187 grant2592 part_1908_2187

theorem part_693_2187 : Span 693 2187 := trits (r:=693) (m:=2187) grant2565 grant2566 grant2564

theorem part_5796_6561 : Span 5796 6561 := trits (r:=5796) (m:=6561) grant5910 grant2568 grant2569

theorem part_1422_2187 : Span 1422 2187 := trits (r:=1422) (m:=2187) grant5644 grant2567 part_5796_6561

theorem part_6525_6561 : Span 6525 6561 := trits (r:=6525) (m:=6561) grant2561 grant2559 grant2560

theorem part_2151_2187 : Span 2151 2187 := trits (r:=2151) (m:=2187) grant2562 grant2563 part_6525_6561

theorem part_693_729 : Span 693 729 := trits (r:=693) (m:=729) part_693_2187 part_1422_2187 part_2151_2187

theorem part_207_243 : Span 207 243 := trits (r:=207) (m:=243) part_207_729 part_450_729 part_693_729

theorem part_45_81 : Span 45 81 := trits (r:=45) (m:=81) part_45_243 part_126_243 part_207_243

theorem part_315_6561 : Span 315 6561 := trits (r:=315) (m:=6561) grant2650 grant2648 grant2649

theorem part_11250_19683 : Span 11250 19683 := trits (r:=11250) (m:=19683) grant2653 grant2654 grant2652

theorem part_4689_6561 : Span 4689 6561 := trits (r:=4689) (m:=6561) grant5797 part_11250_19683 grant2651

theorem part_315_2187 : Span 315 2187 := trits (r:=315) (m:=2187) part_315_6561 grant5594 part_4689_6561

theorem part_315_729 : Span 315 729 := trits (r:=315) (m:=729) part_315_2187 grant5505 grant2647

theorem part_72_243 : Span 72 243 := trits (r:=72) (m:=243) grant2646 part_315_729 grant2655

theorem part_153_2187 : Span 153 2187 := trits (r:=153) (m:=2187) grant2661 grant2662 grant2660

theorem part_1611_2187 : Span 1611 2187 := trits (r:=1611) (m:=2187) grant2659 grant5709 grant2658

theorem part_153_729 : Span 153 729 := trits (r:=153) (m:=729) part_153_2187 grant2657 part_1611_2187

theorem part_17892_19683 : Span 17892 19683 := trits (r:=17892) (m:=19683) grant2667 grant2665 grant2666

theorem part_4770_6561 : Span 4770 6561 := trits (r:=4770) (m:=6561) grant5743 grant2668 part_17892_19683

theorem part_396_2187 : Span 396 2187 := trits (r:=396) (m:=2187) grant2663 grant2664 part_4770_6561

theorem part_1125_2187 : Span 1125 2187 := trits (r:=1125) (m:=2187) grant5705 grant2670 grant2669

theorem part_8415_19683 : Span 8415 19683 := trits (r:=8415) (m:=19683) grant2676 grant2674 grant2675

theorem part_1854_6561 : Span 1854 6561 := trits (r:=1854) (m:=6561) grant2673 part_8415_19683 grant5762

theorem part_1854_2187 : Span 1854 2187 := trits (r:=1854) (m:=2187) part_1854_6561 grant2671 grant2672

theorem part_396_729 : Span 396 729 := trits (r:=396) (m:=729) part_396_2187 part_1125_2187 part_1854_2187

theorem part_153_243 : Span 153 243 := trits (r:=153) (m:=243) part_153_729 part_396_729 grant2656

theorem part_5580_6561 : Span 5580 6561 := trits (r:=5580) (m:=6561) grant2606 grant2607 grant2608

theorem part_1206_2187 : Span 1206 2187 := trits (r:=1206) (m:=2187) grant2609 grant2610 part_5580_6561

theorem part_4122_6561 : Span 4122 6561 := trits (r:=4122) (m:=6561) grant2611 grant2612 grant2613

theorem part_1935_2187 : Span 1935 2187 := trits (r:=1935) (m:=2187) grant2615 part_4122_6561 grant2614

theorem part_477_729 : Span 477 729 := trits (r:=477) (m:=729) grant5975 part_1206_2187 part_1935_2187

theorem part_720_19683 : Span 720 19683 := trits (r:=720) (m:=19683) grant2618 grant2619 grant2617

theorem part_720_6561 : Span 720 6561 := trits (r:=720) (m:=6561) part_720_19683 grant2620 grant2616

theorem part_9468_19683 : Span 9468 19683 := trits (r:=9468) (m:=19683) grant2622 grant2623 grant2621

theorem part_2907_6561 : Span 2907 6561 := trits (r:=2907) (m:=6561) grant2625 part_9468_19683 grant2624

theorem part_720_2187 : Span 720 2187 := trits (r:=720) (m:=2187) part_720_6561 part_2907_6561 grant5683

theorem part_18945_19683 : Span 18945 19683 := trits (r:=18945) (m:=19683) grant2628 grant2629 grant2630

theorem part_5823_6561 : Span 5823 6561 := trits (r:=5823) (m:=6561) grant2631 grant2627 part_18945_19683

theorem part_1449_2187 : Span 1449 2187 := trits (r:=1449) (m:=2187) grant2632 grant2626 part_5823_6561

theorem part_8739_19683 : Span 8739 19683 := trits (r:=8739) (m:=19683) grant2636 grant2637 grant2635

theorem part_2178_6561 : Span 2178 6561 := trits (r:=2178) (m:=6561) grant2634 part_8739_19683 grant2633

theorem part_4365_19683 : Span 4365 19683 := trits (r:=4365) (m:=19683) grant2643 grant2644 grant2642

theorem part_10926_19683 : Span 10926 19683 := trits (r:=10926) (m:=19683) grant2638 grant2639 grant2640

theorem part_4365_6561 : Span 4365 6561 := trits (r:=4365) (m:=6561) part_4365_19683 part_10926_19683 grant2641

theorem part_2178_2187 : Span 2178 2187 := trits (r:=2178) (m:=2187) part_2178_6561 part_4365_6561 grant2645

theorem part_720_729 : Span 720 729 := trits (r:=720) (m:=729) part_720_2187 part_1449_2187 part_2178_2187

theorem part_234_243 : Span 234 243 := trits (r:=234) (m:=243) grant2605 part_477_729 part_720_729

theorem part_72_81 : Span 72 81 := trits (r:=72) (m:=81) part_72_243 part_153_243 part_234_243

theorem part_18_27 : Span 18 27 := trits (r:=18) (m:=27) part_18_81 part_45_81 part_72_81

end CollatzConjecture.Row314Shared54Coupons
