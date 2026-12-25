import Collatz.Community.Ledger.PureConsecutiveUpper

namespace CollatzConjecture.PureConsecutiveUpper768
open PureConsecutiveUpper
set_option exponentiation.threshold 220000
set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

private theorem row768 : Certified 768 := certify 768 259 338 (by decide +kernel)
private theorem row769 : Certified 769 := certify 769 297 365 (by decide +kernel)
private theorem row770 : Certified 770 := certify 770 268 331 (by decide +kernel)
private theorem row771 : Certified 771 := certify 771 225 293 (by decide +kernel)
private theorem row772 : Certified 772 := certify 772 267 326 (by decide +kernel)
private theorem row773 : Certified 773 := certify 773 313 370 (by decide +kernel)
private theorem row774 : Certified 774 := certify 774 244 289 (by decide +kernel)
private theorem row775 : Certified 775 := certify 775 261 330 (by decide +kernel)
private theorem row776 : Certified 776 := certify 776 288 333 (by decide +kernel)
private theorem row777 : Certified 777 := certify 777 268 317 (by decide +kernel)
private theorem row778 : Certified 778 := certify 778 282 337 (by decide +kernel)
private theorem row779 : Certified 779 := certify 779 268 320 (by decide +kernel)
private theorem row780 : Certified 780 := certify 780 299 356 (by decide +kernel)
private theorem row781 : Certified 781 := certify 781 259 311 (by decide +kernel)
private theorem row782 : Certified 782 := certify 782 294 359 (by decide +kernel)
private theorem row783 : Certified 783 := certify 783 249 319 (by decide +kernel)
private theorem row784 : Certified 784 := certify 784 277 328 (by decide +kernel)
private theorem row785 : Certified 785 := certify 785 273 341 (by decide +kernel)
private theorem row786 : Certified 786 := certify 786 277 322 (by decide +kernel)
private theorem row787 : Certified 787 := certify 787 260 295 (by decide +kernel)
private theorem row788 : Certified 788 := certify 788 265 331 (by decide +kernel)
private theorem row789 : Certified 789 := certify 789 311 400 (by decide +kernel)
private theorem row790 : Certified 790 := certify 790 305 354 (by decide +kernel)
private theorem row791 : Certified 791 := certify 791 312 366 (by decide +kernel)
private theorem row792 : Certified 792 := certify 792 295 357 (by decide +kernel)
private theorem row793 : Certified 793 := certify 793 286 336 (by decide +kernel)
private theorem row794 : Certified 794 := certify 794 282 341 (by decide +kernel)
private theorem row795 : Certified 795 := certify 795 267 339 (by decide +kernel)
private theorem row796 : Certified 796 := certify 796 258 295 (by decide +kernel)
private theorem row797 : Certified 797 := certify 797 284 339 (by decide +kernel)
private theorem row798 : Certified 798 := certify 798 299 350 (by decide +kernel)
private theorem row799 : Certified 799 := certify 799 262 314 (by decide +kernel)
private theorem row800 : Certified 800 := certify 800 303 354 (by decide +kernel)
private theorem row801 : Certified 801 := certify 801 286 338 (by decide +kernel)
private theorem row802 : Certified 802 := certify 802 274 322 (by decide +kernel)
private theorem row803 : Certified 803 := certify 803 245 309 (by decide +kernel)
private theorem row804 : Certified 804 := certify 804 271 335 (by decide +kernel)
private theorem row805 : Certified 805 := certify 805 270 322 (by decide +kernel)
private theorem row806 : Certified 806 := certify 806 293 350 (by decide +kernel)
private theorem row807 : Certified 807 := certify 807 249 295 (by decide +kernel)
private theorem row808 : Certified 808 := certify 808 268 306 (by decide +kernel)
private theorem row809 : Certified 809 := certify 809 316 357 (by decide +kernel)
private theorem row810 : Certified 810 := certify 810 303 344 (by decide +kernel)
private theorem row811 : Certified 811 := certify 811 266 317 (by decide +kernel)
private theorem row812 : Certified 812 := certify 812 280 347 (by decide +kernel)
private theorem row813 : Certified 813 := certify 813 285 346 (by decide +kernel)
private theorem row814 : Certified 814 := certify 814 275 325 (by decide +kernel)
private theorem row815 : Certified 815 := certify 815 287 338 (by decide +kernel)
private theorem row816 : Certified 816 := certify 816 282 330 (by decide +kernel)
private theorem row817 : Certified 817 := certify 817 304 356 (by decide +kernel)
private theorem row818 : Certified 818 := certify 818 282 330 (by decide +kernel)
private theorem row819 : Certified 819 := certify 819 279 331 (by decide +kernel)
private theorem row820 : Certified 820 := certify 820 282 333 (by decide +kernel)
private theorem row821 : Certified 821 := certify 821 250 303 (by decide +kernel)
private theorem row822 : Certified 822 := certify 822 241 307 (by decide +kernel)
private theorem row823 : Certified 823 := certify 823 285 348 (by decide +kernel)
private theorem row824 : Certified 824 := certify 824 285 357 (by decide +kernel)
private theorem row825 : Certified 825 := certify 825 274 325 (by decide +kernel)
private theorem row826 : Certified 826 := certify 826 286 338 (by decide +kernel)
private theorem row827 : Certified 827 := certify 827 294 356 (by decide +kernel)
private theorem row828 : Certified 828 := certify 828 299 349 (by decide +kernel)
private theorem row829 : Certified 829 := certify 829 288 332 (by decide +kernel)
private theorem row830 : Certified 830 := certify 830 255 298 (by decide +kernel)
private theorem row831 : Certified 831 := certify 831 326 376 (by decide +kernel)

private theorem group768 (i : Fin 64) : Certified (768+i.val) := by
  fin_cases i
  · exact row768
  · exact row769
  · exact row770
  · exact row771
  · exact row772
  · exact row773
  · exact row774
  · exact row775
  · exact row776
  · exact row777
  · exact row778
  · exact row779
  · exact row780
  · exact row781
  · exact row782
  · exact row783
  · exact row784
  · exact row785
  · exact row786
  · exact row787
  · exact row788
  · exact row789
  · exact row790
  · exact row791
  · exact row792
  · exact row793
  · exact row794
  · exact row795
  · exact row796
  · exact row797
  · exact row798
  · exact row799
  · exact row800
  · exact row801
  · exact row802
  · exact row803
  · exact row804
  · exact row805
  · exact row806
  · exact row807
  · exact row808
  · exact row809
  · exact row810
  · exact row811
  · exact row812
  · exact row813
  · exact row814
  · exact row815
  · exact row816
  · exact row817
  · exact row818
  · exact row819
  · exact row820
  · exact row821
  · exact row822
  · exact row823
  · exact row824
  · exact row825
  · exact row826
  · exact row827
  · exact row828
  · exact row829
  · exact row830
  · exact row831

private theorem row832 : Certified 832 := certify 832 286 350 (by decide +kernel)
private theorem row833 : Certified 833 := certify 833 308 393 (by decide +kernel)
private theorem row834 : Certified 834 := certify 834 299 344 (by decide +kernel)
private theorem row835 : Certified 835 := certify 835 319 376 (by decide +kernel)
private theorem row836 : Certified 836 := certify 836 302 345 (by decide +kernel)
private theorem row837 : Certified 837 := certify 837 307 350 (by decide +kernel)
private theorem row838 : Certified 838 := certify 838 319 376 (by decide +kernel)
private theorem row839 : Certified 839 := certify 839 282 335 (by decide +kernel)
private theorem row840 : Certified 840 := certify 840 285 330 (by decide +kernel)
private theorem row841 : Certified 841 := certify 841 279 325 (by decide +kernel)
private theorem row842 : Certified 842 := certify 842 287 329 (by decide +kernel)
private theorem row843 : Certified 843 := certify 843 285 329 (by decide +kernel)
private theorem row844 : Certified 844 := certify 844 238 294 (by decide +kernel)
private theorem row845 : Certified 845 := certify 845 336 395 (by decide +kernel)
private theorem row846 : Certified 846 := certify 846 303 355 (by decide +kernel)
private theorem row847 : Certified 847 := certify 847 285 349 (by decide +kernel)
private theorem row848 : Certified 848 := certify 848 309 355 (by decide +kernel)
private theorem row849 : Certified 849 := certify 849 278 332 (by decide +kernel)
private theorem row850 : Certified 850 := certify 850 313 376 (by decide +kernel)
private theorem row851 : Certified 851 := certify 851 311 378 (by decide +kernel)
private theorem row852 : Certified 852 := certify 852 295 349 (by decide +kernel)
private theorem row853 : Certified 853 := certify 853 336 397 (by decide +kernel)
private theorem row854 : Certified 854 := certify 854 322 383 (by decide +kernel)
private theorem row855 : Certified 855 := certify 855 314 362 (by decide +kernel)
private theorem row856 : Certified 856 := certify 856 273 324 (by decide +kernel)
private theorem row857 : Certified 857 := certify 857 290 349 (by decide +kernel)
private theorem row858 : Certified 858 := certify 858 265 320 (by decide +kernel)
private theorem row859 : Certified 859 := certify 859 273 331 (by decide +kernel)
private theorem row860 : Certified 860 := certify 860 297 362 (by decide +kernel)
private theorem row861 : Certified 861 := certify 861 284 339 (by decide +kernel)
private theorem row862 : Certified 862 := certify 862 311 365 (by decide +kernel)
private theorem row863 : Certified 863 := certify 863 291 345 (by decide +kernel)
private theorem row864 : Certified 864 := certify 864 264 306 (by decide +kernel)
private theorem row865 : Certified 865 := certify 865 323 409 (by decide +kernel)
private theorem row866 : Certified 866 := certify 866 309 376 (by decide +kernel)
private theorem row867 : Certified 867 := certify 867 267 331 (by decide +kernel)
private theorem row868 : Certified 868 := certify 868 272 313 (by decide +kernel)
private theorem row869 : Certified 869 := certify 869 333 394 (by decide +kernel)
private theorem row870 : Certified 870 := certify 870 284 352 (by decide +kernel)
private theorem row871 : Certified 871 := certify 871 290 335 (by decide +kernel)
private theorem row872 : Certified 872 := certify 872 295 343 (by decide +kernel)
private theorem row873 : Certified 873 := certify 873 281 335 (by decide +kernel)
private theorem row874 : Certified 874 := certify 874 303 361 (by decide +kernel)
private theorem row875 : Certified 875 := certify 875 324 368 (by decide +kernel)
private theorem row876 : Certified 876 := certify 876 307 359 (by decide +kernel)
private theorem row877 : Certified 877 := certify 877 312 363 (by decide +kernel)
private theorem row878 : Certified 878 := certify 878 287 362 (by decide +kernel)
private theorem row879 : Certified 879 := certify 879 323 377 (by decide +kernel)
private theorem row880 : Certified 880 := certify 880 357 432 (by decide +kernel)
private theorem row881 : Certified 881 := certify 881 320 373 (by decide +kernel)
private theorem row882 : Certified 882 := certify 882 306 352 (by decide +kernel)
private theorem row883 : Certified 883 := certify 883 302 356 (by decide +kernel)
private theorem row884 : Certified 884 := certify 884 307 349 (by decide +kernel)
private theorem row885 : Certified 885 := certify 885 258 321 (by decide +kernel)
private theorem row886 : Certified 886 := certify 886 342 383 (by decide +kernel)
private theorem row887 : Certified 887 := certify 887 296 358 (by decide +kernel)
private theorem row888 : Certified 888 := certify 888 342 409 (by decide +kernel)
private theorem row889 : Certified 889 := certify 889 298 366 (by decide +kernel)
private theorem row890 : Certified 890 := certify 890 310 363 (by decide +kernel)
private theorem row891 : Certified 891 := certify 891 286 365 (by decide +kernel)
private theorem row892 : Certified 892 := certify 892 346 402 (by decide +kernel)
private theorem row893 : Certified 893 := certify 893 295 363 (by decide +kernel)
private theorem row894 : Certified 894 := certify 894 281 337 (by decide +kernel)
private theorem row895 : Certified 895 := certify 895 311 382 (by decide +kernel)

private theorem group832 (i : Fin 64) : Certified (832+i.val) := by
  fin_cases i
  · exact row832
  · exact row833
  · exact row834
  · exact row835
  · exact row836
  · exact row837
  · exact row838
  · exact row839
  · exact row840
  · exact row841
  · exact row842
  · exact row843
  · exact row844
  · exact row845
  · exact row846
  · exact row847
  · exact row848
  · exact row849
  · exact row850
  · exact row851
  · exact row852
  · exact row853
  · exact row854
  · exact row855
  · exact row856
  · exact row857
  · exact row858
  · exact row859
  · exact row860
  · exact row861
  · exact row862
  · exact row863
  · exact row864
  · exact row865
  · exact row866
  · exact row867
  · exact row868
  · exact row869
  · exact row870
  · exact row871
  · exact row872
  · exact row873
  · exact row874
  · exact row875
  · exact row876
  · exact row877
  · exact row878
  · exact row879
  · exact row880
  · exact row881
  · exact row882
  · exact row883
  · exact row884
  · exact row885
  · exact row886
  · exact row887
  · exact row888
  · exact row889
  · exact row890
  · exact row891
  · exact row892
  · exact row893
  · exact row894
  · exact row895

private theorem row896 : Certified 896 := certify 896 286 327 (by decide +kernel)
private theorem row897 : Certified 897 := certify 897 329 385 (by decide +kernel)
private theorem row898 : Certified 898 := certify 898 286 332 (by decide +kernel)
private theorem row899 : Certified 899 := certify 899 338 408 (by decide +kernel)
private theorem row900 : Certified 900 := certify 900 271 331 (by decide +kernel)
private theorem row901 : Certified 901 := certify 901 321 373 (by decide +kernel)
private theorem row902 : Certified 902 := certify 902 277 336 (by decide +kernel)
private theorem row903 : Certified 903 := certify 903 321 382 (by decide +kernel)
private theorem row904 : Certified 904 := certify 904 352 396 (by decide +kernel)
private theorem row905 : Certified 905 := certify 905 294 348 (by decide +kernel)
private theorem row906 : Certified 906 := certify 906 348 420 (by decide +kernel)
private theorem row907 : Certified 907 := certify 907 315 377 (by decide +kernel)
private theorem row908 : Certified 908 := certify 908 299 367 (by decide +kernel)
private theorem row909 : Certified 909 := certify 909 342 388 (by decide +kernel)
private theorem row910 : Certified 910 := certify 910 282 357 (by decide +kernel)
private theorem row911 : Certified 911 := certify 911 332 376 (by decide +kernel)
private theorem row912 : Certified 912 := certify 912 345 391 (by decide +kernel)
private theorem row913 : Certified 913 := certify 913 372 439 (by decide +kernel)
private theorem row914 : Certified 914 := certify 914 326 384 (by decide +kernel)
private theorem row915 : Certified 915 := certify 915 322 371 (by decide +kernel)
private theorem row916 : Certified 916 := certify 916 324 375 (by decide +kernel)
private theorem row917 : Certified 917 := certify 917 303 349 (by decide +kernel)
private theorem row918 : Certified 918 := certify 918 265 311 (by decide +kernel)
private theorem row919 : Certified 919 := certify 919 296 347 (by decide +kernel)
private theorem row920 : Certified 920 := certify 920 348 420 (by decide +kernel)
private theorem row921 : Certified 921 := certify 921 308 365 (by decide +kernel)
private theorem row922 : Certified 922 := certify 922 319 371 (by decide +kernel)
private theorem row923 : Certified 923 := certify 923 346 394 (by decide +kernel)
private theorem row924 : Certified 924 := certify 924 367 416 (by decide +kernel)
private theorem row925 : Certified 925 := certify 925 310 381 (by decide +kernel)
private theorem row926 : Certified 926 := certify 926 279 340 (by decide +kernel)
private theorem row927 : Certified 927 := certify 927 272 318 (by decide +kernel)
private theorem row928 : Certified 928 := certify 928 336 391 (by decide +kernel)
private theorem row929 : Certified 929 := certify 929 341 408 (by decide +kernel)
private theorem row930 : Certified 930 := certify 930 303 347 (by decide +kernel)
private theorem row931 : Certified 931 := certify 931 320 389 (by decide +kernel)
private theorem row932 : Certified 932 := certify 932 347 390 (by decide +kernel)
private theorem row933 : Certified 933 := certify 933 295 356 (by decide +kernel)
private theorem row934 : Certified 934 := certify 934 326 368 (by decide +kernel)
private theorem row935 : Certified 935 := certify 935 351 402 (by decide +kernel)
private theorem row936 : Certified 936 := certify 936 339 390 (by decide +kernel)
private theorem row937 : Certified 937 := certify 937 301 371 (by decide +kernel)
private theorem row938 : Certified 938 := certify 938 293 338 (by decide +kernel)
private theorem row939 : Certified 939 := certify 939 322 379 (by decide +kernel)
private theorem row940 : Certified 940 := certify 940 339 406 (by decide +kernel)
private theorem row941 : Certified 941 := certify 941 329 380 (by decide +kernel)
private theorem row942 : Certified 942 := certify 942 319 369 (by decide +kernel)
private theorem row943 : Certified 943 := certify 943 346 391 (by decide +kernel)
private theorem row944 : Certified 944 := certify 944 315 361 (by decide +kernel)
private theorem row945 : Certified 945 := certify 945 295 355 (by decide +kernel)
private theorem row946 : Certified 946 := certify 946 333 385 (by decide +kernel)
private theorem row947 : Certified 947 := certify 947 344 394 (by decide +kernel)
private theorem row948 : Certified 948 := certify 948 329 386 (by decide +kernel)
private theorem row949 : Certified 949 := certify 949 295 342 (by decide +kernel)
private theorem row950 : Certified 950 := certify 950 305 360 (by decide +kernel)
private theorem row951 : Certified 951 := certify 951 322 372 (by decide +kernel)
private theorem row952 : Certified 952 := certify 952 334 387 (by decide +kernel)
private theorem row953 : Certified 953 := certify 953 367 425 (by decide +kernel)
private theorem row954 : Certified 954 := certify 954 312 378 (by decide +kernel)
private theorem row955 : Certified 955 := certify 955 294 347 (by decide +kernel)
private theorem row956 : Certified 956 := certify 956 328 388 (by decide +kernel)
private theorem row957 : Certified 957 := certify 957 359 417 (by decide +kernel)
private theorem row958 : Certified 958 := certify 958 367 416 (by decide +kernel)
private theorem row959 : Certified 959 := certify 959 290 337 (by decide +kernel)

private theorem group896 (i : Fin 64) : Certified (896+i.val) := by
  fin_cases i
  · exact row896
  · exact row897
  · exact row898
  · exact row899
  · exact row900
  · exact row901
  · exact row902
  · exact row903
  · exact row904
  · exact row905
  · exact row906
  · exact row907
  · exact row908
  · exact row909
  · exact row910
  · exact row911
  · exact row912
  · exact row913
  · exact row914
  · exact row915
  · exact row916
  · exact row917
  · exact row918
  · exact row919
  · exact row920
  · exact row921
  · exact row922
  · exact row923
  · exact row924
  · exact row925
  · exact row926
  · exact row927
  · exact row928
  · exact row929
  · exact row930
  · exact row931
  · exact row932
  · exact row933
  · exact row934
  · exact row935
  · exact row936
  · exact row937
  · exact row938
  · exact row939
  · exact row940
  · exact row941
  · exact row942
  · exact row943
  · exact row944
  · exact row945
  · exact row946
  · exact row947
  · exact row948
  · exact row949
  · exact row950
  · exact row951
  · exact row952
  · exact row953
  · exact row954
  · exact row955
  · exact row956
  · exact row957
  · exact row958
  · exact row959

private theorem row960 : Certified 960 := certify 960 381 442 (by decide +kernel)
private theorem row961 : Certified 961 := certify 961 388 432 (by decide +kernel)
private theorem row962 : Certified 962 := certify 962 344 400 (by decide +kernel)
private theorem row963 : Certified 963 := certify 963 326 375 (by decide +kernel)
private theorem row964 : Certified 964 := certify 964 311 356 (by decide +kernel)
private theorem row965 : Certified 965 := certify 965 316 361 (by decide +kernel)
private theorem row966 : Certified 966 := certify 966 400 464 (by decide +kernel)
private theorem row967 : Certified 967 := certify 967 365 414 (by decide +kernel)
private theorem row968 : Certified 968 := certify 968 313 372 (by decide +kernel)
private theorem row969 : Certified 969 := certify 969 359 403 (by decide +kernel)
private theorem row970 : Certified 970 := certify 970 335 371 (by decide +kernel)
private theorem row971 : Certified 971 := certify 971 334 384 (by decide +kernel)
private theorem row972 : Certified 972 := certify 972 295 346 (by decide +kernel)
private theorem row973 : Certified 973 := certify 973 356 411 (by decide +kernel)
private theorem row974 : Certified 974 := certify 974 383 442 (by decide +kernel)
private theorem row975 : Certified 975 := certify 975 329 402 (by decide +kernel)
private theorem row976 : Certified 976 := certify 976 335 386 (by decide +kernel)
private theorem row977 : Certified 977 := certify 977 326 386 (by decide +kernel)
private theorem row978 : Certified 978 := certify 978 356 399 (by decide +kernel)
private theorem row979 : Certified 979 := certify 979 346 395 (by decide +kernel)
private theorem row980 : Certified 980 := certify 980 371 443 (by decide +kernel)
private theorem row981 : Certified 981 := certify 981 312 366 (by decide +kernel)
private theorem row982 : Certified 982 := certify 982 341 401 (by decide +kernel)
private theorem row983 : Certified 983 := certify 983 345 403 (by decide +kernel)
private theorem row984 : Certified 984 := certify 984 348 424 (by decide +kernel)
private theorem row985 : Certified 985 := certify 985 362 443 (by decide +kernel)
private theorem row986 : Certified 986 := certify 986 369 422 (by decide +kernel)
private theorem row987 : Certified 987 := certify 987 364 412 (by decide +kernel)
private theorem row988 : Certified 988 := certify 988 355 411 (by decide +kernel)
private theorem row989 : Certified 989 := certify 989 354 417 (by decide +kernel)
private theorem row990 : Certified 990 := certify 990 311 373 (by decide +kernel)
private theorem row991 : Certified 991 := certify 991 319 377 (by decide +kernel)
private theorem row992 : Certified 992 := certify 992 380 429 (by decide +kernel)
private theorem row993 : Certified 993 := certify 993 398 446 (by decide +kernel)
private theorem row994 : Certified 994 := certify 994 365 412 (by decide +kernel)
private theorem row995 : Certified 995 := certify 995 348 399 (by decide +kernel)
private theorem row996 : Certified 996 := certify 996 367 416 (by decide +kernel)
private theorem row997 : Certified 997 := certify 997 319 382 (by decide +kernel)
private theorem row998 : Certified 998 := certify 998 342 387 (by decide +kernel)
private theorem row999 : Certified 999 := certify 999 346 394 (by decide +kernel)
private theorem row1000 : Certified 1000 := certify 1000 347 407 (by decide +kernel)
private theorem row1001 : Certified 1001 := certify 1001 349 399 (by decide +kernel)
private theorem row1002 : Certified 1002 := certify 1002 380 437 (by decide +kernel)
private theorem row1003 : Certified 1003 := certify 1003 330 394 (by decide +kernel)
private theorem row1004 : Certified 1004 := certify 1004 349 399 (by decide +kernel)
private theorem row1005 : Certified 1005 := certify 1005 351 407 (by decide +kernel)
private theorem row1006 : Certified 1006 := certify 1006 370 437 (by decide +kernel)
private theorem row1007 : Certified 1007 := certify 1007 334 382 (by decide +kernel)
private theorem row1008 : Certified 1008 := certify 1008 322 391 (by decide +kernel)
private theorem row1009 : Certified 1009 := certify 1009 342 392 (by decide +kernel)
private theorem row1010 : Certified 1010 := certify 1010 313 351 (by decide +kernel)
private theorem row1011 : Certified 1011 := certify 1011 303 357 (by decide +kernel)
private theorem row1012 : Certified 1012 := certify 1012 314 369 (by decide +kernel)
private theorem row1013 : Certified 1013 := certify 1013 377 436 (by decide +kernel)
private theorem row1014 : Certified 1014 := certify 1014 362 412 (by decide +kernel)
private theorem row1015 : Certified 1015 := certify 1015 367 415 (by decide +kernel)
private theorem row1016 : Certified 1016 := certify 1016 316 380 (by decide +kernel)
private theorem row1017 : Certified 1017 := certify 1017 375 437 (by decide +kernel)
private theorem row1018 : Certified 1018 := certify 1018 336 394 (by decide +kernel)
private theorem row1019 : Certified 1019 := certify 1019 346 386 (by decide +kernel)
private theorem row1020 : Certified 1020 := certify 1020 340 393 (by decide +kernel)
private theorem row1021 : Certified 1021 := certify 1021 320 383 (by decide +kernel)
private theorem row1022 : Certified 1022 := certify 1022 366 422 (by decide +kernel)
private theorem row1023 : Certified 1023 := certify 1023 332 388 (by decide +kernel)

private theorem group960 (i : Fin 64) : Certified (960+i.val) := by
  fin_cases i
  · exact row960
  · exact row961
  · exact row962
  · exact row963
  · exact row964
  · exact row965
  · exact row966
  · exact row967
  · exact row968
  · exact row969
  · exact row970
  · exact row971
  · exact row972
  · exact row973
  · exact row974
  · exact row975
  · exact row976
  · exact row977
  · exact row978
  · exact row979
  · exact row980
  · exact row981
  · exact row982
  · exact row983
  · exact row984
  · exact row985
  · exact row986
  · exact row987
  · exact row988
  · exact row989
  · exact row990
  · exact row991
  · exact row992
  · exact row993
  · exact row994
  · exact row995
  · exact row996
  · exact row997
  · exact row998
  · exact row999
  · exact row1000
  · exact row1001
  · exact row1002
  · exact row1003
  · exact row1004
  · exact row1005
  · exact row1006
  · exact row1007
  · exact row1008
  · exact row1009
  · exact row1010
  · exact row1011
  · exact row1012
  · exact row1013
  · exact row1014
  · exact row1015
  · exact row1016
  · exact row1017
  · exact row1018
  · exact row1019
  · exact row1020
  · exact row1021
  · exact row1022
  · exact row1023

private theorem row1024 : Certified 1024 := certify 1024 353 397 (by decide +kernel)
private theorem row1025 : Certified 1025 := certify 1025 412 457 (by decide +kernel)
private theorem row1026 : Certified 1026 := certify 1026 361 427 (by decide +kernel)
private theorem row1027 : Certified 1027 := certify 1027 374 429 (by decide +kernel)
private theorem row1028 : Certified 1028 := certify 1028 359 422 (by decide +kernel)
private theorem row1029 : Certified 1029 := certify 1029 307 372 (by decide +kernel)
private theorem row1030 : Certified 1030 := certify 1030 357 415 (by decide +kernel)
private theorem row1031 : Certified 1031 := certify 1031 346 399 (by decide +kernel)
private theorem row1032 : Certified 1032 := certify 1032 349 401 (by decide +kernel)
private theorem row1033 : Certified 1033 := certify 1033 369 425 (by decide +kernel)
private theorem row1034 : Certified 1034 := certify 1034 323 390 (by decide +kernel)
private theorem row1035 : Certified 1035 := certify 1035 363 425 (by decide +kernel)
private theorem row1036 : Certified 1036 := certify 1036 401 453 (by decide +kernel)
private theorem row1037 : Certified 1037 := certify 1037 327 374 (by decide +kernel)
private theorem row1038 : Certified 1038 := certify 1038 339 391 (by decide +kernel)
private theorem row1039 : Certified 1039 := certify 1039 397 448 (by decide +kernel)
private theorem row1040 : Certified 1040 := certify 1040 367 424 (by decide +kernel)
private theorem row1041 : Certified 1041 := certify 1041 351 404 (by decide +kernel)
private theorem row1042 : Certified 1042 := certify 1042 369 418 (by decide +kernel)
private theorem row1043 : Certified 1043 := certify 1043 379 429 (by decide +kernel)
private theorem row1044 : Certified 1044 := certify 1044 370 426 (by decide +kernel)
private theorem row1045 : Certified 1045 := certify 1045 401 446 (by decide +kernel)
private theorem row1046 : Certified 1046 := certify 1046 352 418 (by decide +kernel)
private theorem row1047 : Certified 1047 := certify 1047 389 443 (by decide +kernel)
private theorem row1048 : Certified 1048 := certify 1048 407 462 (by decide +kernel)
private theorem row1049 : Certified 1049 := certify 1049 366 420 (by decide +kernel)
private theorem row1050 : Certified 1050 := certify 1050 418 462 (by decide +kernel)
private theorem row1051 : Certified 1051 := certify 1051 358 439 (by decide +kernel)
private theorem row1052 : Certified 1052 := certify 1052 319 379 (by decide +kernel)
private theorem row1053 : Certified 1053 := certify 1053 400 457 (by decide +kernel)
private theorem row1054 : Certified 1054 := certify 1054 393 442 (by decide +kernel)
private theorem row1055 : Certified 1055 := certify 1055 357 408 (by decide +kernel)
private theorem row1056 : Certified 1056 := certify 1056 356 392 (by decide +kernel)
private theorem row1057 : Certified 1057 := certify 1057 369 417 (by decide +kernel)
private theorem row1058 : Certified 1058 := certify 1058 360 411 (by decide +kernel)
private theorem row1059 : Certified 1059 := certify 1059 353 386 (by decide +kernel)
private theorem row1060 : Certified 1060 := certify 1060 375 450 (by decide +kernel)
private theorem row1061 : Certified 1061 := certify 1061 407 449 (by decide +kernel)
private theorem row1062 : Certified 1062 := certify 1062 361 416 (by decide +kernel)
private theorem row1063 : Certified 1063 := certify 1063 353 405 (by decide +kernel)
private theorem row1064 : Certified 1064 := certify 1064 392 446 (by decide +kernel)
private theorem row1065 : Certified 1065 := certify 1065 354 411 (by decide +kernel)
private theorem row1066 : Certified 1066 := certify 1066 400 470 (by decide +kernel)
private theorem row1067 : Certified 1067 := certify 1067 419 479 (by decide +kernel)
private theorem row1068 : Certified 1068 := certify 1068 356 395 (by decide +kernel)
private theorem row1069 : Certified 1069 := certify 1069 372 424 (by decide +kernel)
private theorem row1070 : Certified 1070 := certify 1070 364 413 (by decide +kernel)
private theorem row1071 : Certified 1071 := certify 1071 371 414 (by decide +kernel)
private theorem row1072 : Certified 1072 := certify 1072 367 429 (by decide +kernel)
private theorem row1073 : Certified 1073 := certify 1073 339 393 (by decide +kernel)
private theorem row1074 : Certified 1074 := certify 1074 386 437 (by decide +kernel)
private theorem row1075 : Certified 1075 := certify 1075 345 414 (by decide +kernel)
private theorem row1076 : Certified 1076 := certify 1076 370 413 (by decide +kernel)
private theorem row1077 : Certified 1077 := certify 1077 417 484 (by decide +kernel)
private theorem row1078 : Certified 1078 := certify 1078 363 434 (by decide +kernel)
private theorem row1079 : Certified 1079 := certify 1079 387 449 (by decide +kernel)
private theorem row1080 : Certified 1080 := certify 1080 380 430 (by decide +kernel)
private theorem row1081 : Certified 1081 := certify 1081 351 398 (by decide +kernel)
private theorem row1082 : Certified 1082 := certify 1082 391 438 (by decide +kernel)
private theorem row1083 : Certified 1083 := certify 1083 355 409 (by decide +kernel)
private theorem row1084 : Certified 1084 := certify 1084 366 415 (by decide +kernel)
private theorem row1085 : Certified 1085 := certify 1085 358 404 (by decide +kernel)
private theorem row1086 : Certified 1086 := certify 1086 371 419 (by decide +kernel)
private theorem row1087 : Certified 1087 := certify 1087 406 448 (by decide +kernel)

private theorem group1024 (i : Fin 64) : Certified (1024+i.val) := by
  fin_cases i
  · exact row1024
  · exact row1025
  · exact row1026
  · exact row1027
  · exact row1028
  · exact row1029
  · exact row1030
  · exact row1031
  · exact row1032
  · exact row1033
  · exact row1034
  · exact row1035
  · exact row1036
  · exact row1037
  · exact row1038
  · exact row1039
  · exact row1040
  · exact row1041
  · exact row1042
  · exact row1043
  · exact row1044
  · exact row1045
  · exact row1046
  · exact row1047
  · exact row1048
  · exact row1049
  · exact row1050
  · exact row1051
  · exact row1052
  · exact row1053
  · exact row1054
  · exact row1055
  · exact row1056
  · exact row1057
  · exact row1058
  · exact row1059
  · exact row1060
  · exact row1061
  · exact row1062
  · exact row1063
  · exact row1064
  · exact row1065
  · exact row1066
  · exact row1067
  · exact row1068
  · exact row1069
  · exact row1070
  · exact row1071
  · exact row1072
  · exact row1073
  · exact row1074
  · exact row1075
  · exact row1076
  · exact row1077
  · exact row1078
  · exact row1079
  · exact row1080
  · exact row1081
  · exact row1082
  · exact row1083
  · exact row1084
  · exact row1085
  · exact row1086
  · exact row1087

private theorem row1088 : Certified 1088 := certify 1088 411 454 (by decide +kernel)
private theorem row1089 : Certified 1089 := certify 1089 381 421 (by decide +kernel)
private theorem row1090 : Certified 1090 := certify 1090 376 430 (by decide +kernel)
private theorem row1091 : Certified 1091 := certify 1091 394 463 (by decide +kernel)
private theorem row1092 : Certified 1092 := certify 1092 388 436 (by decide +kernel)
private theorem row1093 : Certified 1093 := certify 1093 342 380 (by decide +kernel)
private theorem row1094 : Certified 1094 := certify 1094 389 462 (by decide +kernel)
private theorem row1095 : Certified 1095 := certify 1095 385 448 (by decide +kernel)
private theorem row1096 : Certified 1096 := certify 1096 354 415 (by decide +kernel)
private theorem row1097 : Certified 1097 := certify 1097 404 472 (by decide +kernel)
private theorem row1098 : Certified 1098 := certify 1098 371 427 (by decide +kernel)
private theorem row1099 : Certified 1099 := certify 1099 399 448 (by decide +kernel)
private theorem row1100 : Certified 1100 := certify 1100 367 406 (by decide +kernel)
private theorem row1101 : Certified 1101 := certify 1101 393 445 (by decide +kernel)
private theorem row1102 : Certified 1102 := certify 1102 408 459 (by decide +kernel)
private theorem row1103 : Certified 1103 := certify 1103 377 428 (by decide +kernel)
private theorem row1104 : Certified 1104 := certify 1104 407 446 (by decide +kernel)
private theorem row1105 : Certified 1105 := certify 1105 373 422 (by decide +kernel)
private theorem row1106 : Certified 1106 := certify 1106 417 466 (by decide +kernel)
private theorem row1107 : Certified 1107 := certify 1107 411 468 (by decide +kernel)
private theorem row1108 : Certified 1108 := certify 1108 362 428 (by decide +kernel)
private theorem row1109 : Certified 1109 := certify 1109 316 376 (by decide +kernel)
private theorem row1110 : Certified 1110 := certify 1110 373 427 (by decide +kernel)
private theorem row1111 : Certified 1111 := certify 1111 373 435 (by decide +kernel)
private theorem row1112 : Certified 1112 := certify 1112 409 456 (by decide +kernel)
private theorem row1113 : Certified 1113 := certify 1113 341 409 (by decide +kernel)
private theorem row1114 : Certified 1114 := certify 1114 449 487 (by decide +kernel)
private theorem row1115 : Certified 1115 := certify 1115 409 463 (by decide +kernel)
private theorem row1116 : Certified 1116 := certify 1116 381 428 (by decide +kernel)
private theorem row1117 : Certified 1117 := certify 1117 424 471 (by decide +kernel)
private theorem row1118 : Certified 1118 := certify 1118 379 419 (by decide +kernel)
private theorem row1119 : Certified 1119 := certify 1119 401 457 (by decide +kernel)
private theorem row1120 : Certified 1120 := certify 1120 372 410 (by decide +kernel)
private theorem row1121 : Certified 1121 := certify 1121 452 518 (by decide +kernel)
private theorem row1122 : Certified 1122 := certify 1122 390 476 (by decide +kernel)
private theorem row1123 : Certified 1123 := certify 1123 427 494 (by decide +kernel)
private theorem row1124 : Certified 1124 := certify 1124 409 482 (by decide +kernel)
private theorem row1125 : Certified 1125 := certify 1125 403 457 (by decide +kernel)
private theorem row1126 : Certified 1126 := certify 1126 357 407 (by decide +kernel)
private theorem row1127 : Certified 1127 := certify 1127 369 425 (by decide +kernel)
private theorem row1128 : Certified 1128 := certify 1128 372 436 (by decide +kernel)
private theorem row1129 : Certified 1129 := certify 1129 400 456 (by decide +kernel)
private theorem row1130 : Certified 1130 := certify 1130 370 425 (by decide +kernel)
private theorem row1131 : Certified 1131 := certify 1131 405 454 (by decide +kernel)
private theorem row1132 : Certified 1132 := certify 1132 377 420 (by decide +kernel)
private theorem row1133 : Certified 1133 := certify 1133 395 476 (by decide +kernel)
private theorem row1134 : Certified 1134 := certify 1134 460 514 (by decide +kernel)
private theorem row1135 : Certified 1135 := certify 1135 421 475 (by decide +kernel)
private theorem row1136 : Certified 1136 := certify 1136 384 440 (by decide +kernel)
private theorem row1137 : Certified 1137 := certify 1137 385 446 (by decide +kernel)
private theorem row1138 : Certified 1138 := certify 1138 411 463 (by decide +kernel)
private theorem row1139 : Certified 1139 := certify 1139 399 457 (by decide +kernel)
private theorem row1140 : Certified 1140 := certify 1140 386 428 (by decide +kernel)
private theorem row1141 : Certified 1141 := certify 1141 401 447 (by decide +kernel)
private theorem row1142 : Certified 1142 := certify 1142 424 471 (by decide +kernel)
private theorem row1143 : Certified 1143 := certify 1143 393 435 (by decide +kernel)
private theorem row1144 : Certified 1144 := certify 1144 365 404 (by decide +kernel)
private theorem row1145 : Certified 1145 := certify 1145 387 438 (by decide +kernel)
private theorem row1146 : Certified 1146 := certify 1146 385 445 (by decide +kernel)
private theorem row1147 : Certified 1147 := certify 1147 388 447 (by decide +kernel)
private theorem row1148 : Certified 1148 := certify 1148 350 397 (by decide +kernel)
private theorem row1149 : Certified 1149 := certify 1149 328 365 (by decide +kernel)
private theorem row1150 : Certified 1150 := certify 1150 440 494 (by decide +kernel)
private theorem row1151 : Certified 1151 := certify 1151 415 465 (by decide +kernel)

private theorem group1088 (i : Fin 64) : Certified (1088+i.val) := by
  fin_cases i
  · exact row1088
  · exact row1089
  · exact row1090
  · exact row1091
  · exact row1092
  · exact row1093
  · exact row1094
  · exact row1095
  · exact row1096
  · exact row1097
  · exact row1098
  · exact row1099
  · exact row1100
  · exact row1101
  · exact row1102
  · exact row1103
  · exact row1104
  · exact row1105
  · exact row1106
  · exact row1107
  · exact row1108
  · exact row1109
  · exact row1110
  · exact row1111
  · exact row1112
  · exact row1113
  · exact row1114
  · exact row1115
  · exact row1116
  · exact row1117
  · exact row1118
  · exact row1119
  · exact row1120
  · exact row1121
  · exact row1122
  · exact row1123
  · exact row1124
  · exact row1125
  · exact row1126
  · exact row1127
  · exact row1128
  · exact row1129
  · exact row1130
  · exact row1131
  · exact row1132
  · exact row1133
  · exact row1134
  · exact row1135
  · exact row1136
  · exact row1137
  · exact row1138
  · exact row1139
  · exact row1140
  · exact row1141
  · exact row1142
  · exact row1143
  · exact row1144
  · exact row1145
  · exact row1146
  · exact row1147
  · exact row1148
  · exact row1149
  · exact row1150
  · exact row1151

private theorem row1152 : Certified 1152 := certify 1152 401 453 (by decide +kernel)
private theorem row1153 : Certified 1153 := certify 1153 389 444 (by decide +kernel)
private theorem row1154 : Certified 1154 := certify 1154 404 461 (by decide +kernel)
private theorem row1155 : Certified 1155 := certify 1155 427 483 (by decide +kernel)
private theorem row1156 : Certified 1156 := certify 1156 430 467 (by decide +kernel)
private theorem row1157 : Certified 1157 := certify 1157 420 476 (by decide +kernel)
private theorem row1158 : Certified 1158 := certify 1158 406 456 (by decide +kernel)
private theorem row1159 : Certified 1159 := certify 1159 456 529 (by decide +kernel)
private theorem row1160 : Certified 1160 := certify 1160 391 445 (by decide +kernel)
private theorem row1161 : Certified 1161 := certify 1161 400 458 (by decide +kernel)
private theorem row1162 : Certified 1162 := certify 1162 433 487 (by decide +kernel)
private theorem row1163 : Certified 1163 := certify 1163 453 515 (by decide +kernel)
private theorem row1164 : Certified 1164 := certify 1164 439 490 (by decide +kernel)
private theorem row1165 : Certified 1165 := certify 1165 414 448 (by decide +kernel)
private theorem row1166 : Certified 1166 := certify 1166 407 453 (by decide +kernel)
private theorem row1167 : Certified 1167 := certify 1167 363 417 (by decide +kernel)
private theorem row1168 : Certified 1168 := certify 1168 408 458 (by decide +kernel)
private theorem row1169 : Certified 1169 := certify 1169 369 426 (by decide +kernel)
private theorem row1170 : Certified 1170 := certify 1170 404 453 (by decide +kernel)
private theorem row1171 : Certified 1171 := certify 1171 422 485 (by decide +kernel)
private theorem row1172 : Certified 1172 := certify 1172 386 446 (by decide +kernel)
private theorem row1173 : Certified 1173 := certify 1173 415 468 (by decide +kernel)
private theorem row1174 : Certified 1174 := certify 1174 400 448 (by decide +kernel)
private theorem row1175 : Certified 1175 := certify 1175 422 484 (by decide +kernel)
private theorem row1176 : Certified 1176 := certify 1176 393 456 (by decide +kernel)
private theorem row1177 : Certified 1177 := certify 1177 447 516 (by decide +kernel)
private theorem row1178 : Certified 1178 := certify 1178 396 446 (by decide +kernel)
private theorem row1179 : Certified 1179 := certify 1179 414 478 (by decide +kernel)
private theorem row1180 : Certified 1180 := certify 1180 395 463 (by decide +kernel)
private theorem row1181 : Certified 1181 := certify 1181 389 448 (by decide +kernel)
private theorem row1182 : Certified 1182 := certify 1182 382 448 (by decide +kernel)
private theorem row1183 : Certified 1183 := certify 1183 397 459 (by decide +kernel)
private theorem row1184 : Certified 1184 := certify 1184 442 497 (by decide +kernel)
private theorem row1185 : Certified 1185 := certify 1185 396 458 (by decide +kernel)
private theorem row1186 : Certified 1186 := certify 1186 422 461 (by decide +kernel)
private theorem row1187 : Certified 1187 := certify 1187 401 442 (by decide +kernel)
private theorem row1188 : Certified 1188 := certify 1188 388 449 (by decide +kernel)
private theorem row1189 : Certified 1189 := certify 1189 390 435 (by decide +kernel)
private theorem row1190 : Certified 1190 := certify 1190 409 460 (by decide +kernel)
private theorem row1191 : Certified 1191 := certify 1191 440 490 (by decide +kernel)
private theorem row1192 : Certified 1192 := certify 1192 460 519 (by decide +kernel)
private theorem row1193 : Certified 1193 := certify 1193 414 482 (by decide +kernel)
private theorem row1194 : Certified 1194 := certify 1194 424 472 (by decide +kernel)
private theorem row1195 : Certified 1195 := certify 1195 439 515 (by decide +kernel)
private theorem row1196 : Certified 1196 := certify 1196 493 539 (by decide +kernel)
private theorem row1197 : Certified 1197 := certify 1197 399 443 (by decide +kernel)
private theorem row1198 : Certified 1198 := certify 1198 425 479 (by decide +kernel)
private theorem row1199 : Certified 1199 := certify 1199 391 442 (by decide +kernel)
private theorem row1200 : Certified 1200 := certify 1200 436 504 (by decide +kernel)
private theorem row1201 : Certified 1201 := certify 1201 421 479 (by decide +kernel)
private theorem row1202 : Certified 1202 := certify 1202 417 469 (by decide +kernel)
private theorem row1203 : Certified 1203 := certify 1203 449 511 (by decide +kernel)
private theorem row1204 : Certified 1204 := certify 1204 402 463 (by decide +kernel)
private theorem row1205 : Certified 1205 := certify 1205 408 468 (by decide +kernel)
private theorem row1206 : Certified 1206 := certify 1206 415 455 (by decide +kernel)
private theorem row1207 : Certified 1207 := certify 1207 452 528 (by decide +kernel)
private theorem row1208 : Certified 1208 := certify 1208 459 512 (by decide +kernel)
private theorem row1209 : Certified 1209 := certify 1209 434 501 (by decide +kernel)
private theorem row1210 : Certified 1210 := certify 1210 465 527 (by decide +kernel)
private theorem row1211 : Certified 1211 := certify 1211 398 457 (by decide +kernel)
private theorem row1212 : Certified 1212 := certify 1212 404 483 (by decide +kernel)
private theorem row1213 : Certified 1213 := certify 1213 505 570 (by decide +kernel)
private theorem row1214 : Certified 1214 := certify 1214 459 515 (by decide +kernel)
private theorem row1215 : Certified 1215 := certify 1215 429 484 (by decide +kernel)

private theorem group1152 (i : Fin 64) : Certified (1152+i.val) := by
  fin_cases i
  · exact row1152
  · exact row1153
  · exact row1154
  · exact row1155
  · exact row1156
  · exact row1157
  · exact row1158
  · exact row1159
  · exact row1160
  · exact row1161
  · exact row1162
  · exact row1163
  · exact row1164
  · exact row1165
  · exact row1166
  · exact row1167
  · exact row1168
  · exact row1169
  · exact row1170
  · exact row1171
  · exact row1172
  · exact row1173
  · exact row1174
  · exact row1175
  · exact row1176
  · exact row1177
  · exact row1178
  · exact row1179
  · exact row1180
  · exact row1181
  · exact row1182
  · exact row1183
  · exact row1184
  · exact row1185
  · exact row1186
  · exact row1187
  · exact row1188
  · exact row1189
  · exact row1190
  · exact row1191
  · exact row1192
  · exact row1193
  · exact row1194
  · exact row1195
  · exact row1196
  · exact row1197
  · exact row1198
  · exact row1199
  · exact row1200
  · exact row1201
  · exact row1202
  · exact row1203
  · exact row1204
  · exact row1205
  · exact row1206
  · exact row1207
  · exact row1208
  · exact row1209
  · exact row1210
  · exact row1211
  · exact row1212
  · exact row1213
  · exact row1214
  · exact row1215

private theorem row1216 : Certified 1216 := certify 1216 420 467 (by decide +kernel)
private theorem row1217 : Certified 1217 := certify 1217 441 503 (by decide +kernel)
private theorem row1218 : Certified 1218 := certify 1218 439 483 (by decide +kernel)
private theorem row1219 : Certified 1219 := certify 1219 421 479 (by decide +kernel)
private theorem row1220 : Certified 1220 := certify 1220 414 463 (by decide +kernel)
private theorem row1221 : Certified 1221 := certify 1221 377 427 (by decide +kernel)
private theorem row1222 : Certified 1222 := certify 1222 433 490 (by decide +kernel)
private theorem row1223 : Certified 1223 := certify 1223 424 480 (by decide +kernel)
private theorem row1224 : Certified 1224 := certify 1224 382 445 (by decide +kernel)
private theorem row1225 : Certified 1225 := certify 1225 399 447 (by decide +kernel)
private theorem row1226 : Certified 1226 := certify 1226 407 463 (by decide +kernel)
private theorem row1227 : Certified 1227 := certify 1227 368 424 (by decide +kernel)
private theorem row1228 : Certified 1228 := certify 1228 480 535 (by decide +kernel)
private theorem row1229 : Certified 1229 := certify 1229 442 496 (by decide +kernel)
private theorem row1230 : Certified 1230 := certify 1230 462 509 (by decide +kernel)
private theorem row1231 : Certified 1231 := certify 1231 438 479 (by decide +kernel)
private theorem row1232 : Certified 1232 := certify 1232 393 449 (by decide +kernel)
private theorem row1233 : Certified 1233 := certify 1233 428 477 (by decide +kernel)
private theorem row1234 : Certified 1234 := certify 1234 418 465 (by decide +kernel)
private theorem row1235 : Certified 1235 := certify 1235 411 496 (by decide +kernel)
private theorem row1236 : Certified 1236 := certify 1236 429 479 (by decide +kernel)
private theorem row1237 : Certified 1237 := certify 1237 436 493 (by decide +kernel)
private theorem row1238 : Certified 1238 := certify 1238 399 449 (by decide +kernel)
private theorem row1239 : Certified 1239 := certify 1239 459 509 (by decide +kernel)
private theorem row1240 : Certified 1240 := certify 1240 414 496 (by decide +kernel)
private theorem row1241 : Certified 1241 := certify 1241 379 441 (by decide +kernel)
private theorem row1242 : Certified 1242 := certify 1242 406 471 (by decide +kernel)
private theorem row1243 : Certified 1243 := certify 1243 423 487 (by decide +kernel)
private theorem row1244 : Certified 1244 := certify 1244 403 444 (by decide +kernel)
private theorem row1245 : Certified 1245 := certify 1245 450 509 (by decide +kernel)
private theorem row1246 : Certified 1246 := certify 1246 403 460 (by decide +kernel)
private theorem row1247 : Certified 1247 := certify 1247 436 496 (by decide +kernel)
private theorem row1248 : Certified 1248 := certify 1248 441 515 (by decide +kernel)
private theorem row1249 : Certified 1249 := certify 1249 417 472 (by decide +kernel)
private theorem row1250 : Certified 1250 := certify 1250 374 424 (by decide +kernel)
private theorem row1251 : Certified 1251 := certify 1251 420 466 (by decide +kernel)
private theorem row1252 : Certified 1252 := certify 1252 469 513 (by decide +kernel)
private theorem row1253 : Certified 1253 := certify 1253 482 549 (by decide +kernel)
private theorem row1254 : Certified 1254 := certify 1254 491 533 (by decide +kernel)
private theorem row1255 : Certified 1255 := certify 1255 410 460 (by decide +kernel)
private theorem row1256 : Certified 1256 := certify 1256 463 518 (by decide +kernel)
private theorem row1257 : Certified 1257 := certify 1257 433 474 (by decide +kernel)
private theorem row1258 : Certified 1258 := certify 1258 387 445 (by decide +kernel)
private theorem row1259 : Certified 1259 := certify 1259 516 569 (by decide +kernel)
private theorem row1260 : Certified 1260 := certify 1260 398 447 (by decide +kernel)
private theorem row1261 : Certified 1261 := certify 1261 453 495 (by decide +kernel)
private theorem row1262 : Certified 1262 := certify 1262 456 523 (by decide +kernel)
private theorem row1263 : Certified 1263 := certify 1263 482 532 (by decide +kernel)
private theorem row1264 : Certified 1264 := certify 1264 436 490 (by decide +kernel)
private theorem row1265 : Certified 1265 := certify 1265 452 514 (by decide +kernel)
private theorem row1266 : Certified 1266 := certify 1266 410 478 (by decide +kernel)
private theorem row1267 : Certified 1267 := certify 1267 394 449 (by decide +kernel)
private theorem row1268 : Certified 1268 := certify 1268 437 486 (by decide +kernel)
private theorem row1269 : Certified 1269 := certify 1269 498 555 (by decide +kernel)
private theorem row1270 : Certified 1270 := certify 1270 436 494 (by decide +kernel)
private theorem row1271 : Certified 1271 := certify 1271 430 499 (by decide +kernel)
private theorem row1272 : Certified 1272 := certify 1272 400 448 (by decide +kernel)
private theorem row1273 : Certified 1273 := certify 1273 435 487 (by decide +kernel)
private theorem row1274 : Certified 1274 := certify 1274 409 452 (by decide +kernel)
private theorem row1275 : Certified 1275 := certify 1275 461 526 (by decide +kernel)
private theorem row1276 : Certified 1276 := certify 1276 425 473 (by decide +kernel)
private theorem row1277 : Certified 1277 := certify 1277 447 499 (by decide +kernel)
private theorem row1278 : Certified 1278 := certify 1278 421 479 (by decide +kernel)
private theorem row1279 : Certified 1279 := certify 1279 408 453 (by decide +kernel)

private theorem group1216 (i : Fin 64) : Certified (1216+i.val) := by
  fin_cases i
  · exact row1216
  · exact row1217
  · exact row1218
  · exact row1219
  · exact row1220
  · exact row1221
  · exact row1222
  · exact row1223
  · exact row1224
  · exact row1225
  · exact row1226
  · exact row1227
  · exact row1228
  · exact row1229
  · exact row1230
  · exact row1231
  · exact row1232
  · exact row1233
  · exact row1234
  · exact row1235
  · exact row1236
  · exact row1237
  · exact row1238
  · exact row1239
  · exact row1240
  · exact row1241
  · exact row1242
  · exact row1243
  · exact row1244
  · exact row1245
  · exact row1246
  · exact row1247
  · exact row1248
  · exact row1249
  · exact row1250
  · exact row1251
  · exact row1252
  · exact row1253
  · exact row1254
  · exact row1255
  · exact row1256
  · exact row1257
  · exact row1258
  · exact row1259
  · exact row1260
  · exact row1261
  · exact row1262
  · exact row1263
  · exact row1264
  · exact row1265
  · exact row1266
  · exact row1267
  · exact row1268
  · exact row1269
  · exact row1270
  · exact row1271
  · exact row1272
  · exact row1273
  · exact row1274
  · exact row1275
  · exact row1276
  · exact row1277
  · exact row1278
  · exact row1279

private theorem row1280 : Certified 1280 := certify 1280 453 512 (by decide +kernel)
private theorem row1281 : Certified 1281 := certify 1281 457 521 (by decide +kernel)
private theorem row1282 : Certified 1282 := certify 1282 464 527 (by decide +kernel)
private theorem row1283 : Certified 1283 := certify 1283 438 495 (by decide +kernel)
private theorem row1284 : Certified 1284 := certify 1284 489 549 (by decide +kernel)
private theorem row1285 : Certified 1285 := certify 1285 454 521 (by decide +kernel)
private theorem row1286 : Certified 1286 := certify 1286 470 512 (by decide +kernel)
private theorem row1287 : Certified 1287 := certify 1287 421 458 (by decide +kernel)
private theorem row1288 : Certified 1288 := certify 1288 450 488 (by decide +kernel)
private theorem row1289 : Certified 1289 := certify 1289 412 460 (by decide +kernel)
private theorem row1290 : Certified 1290 := certify 1290 386 431 (by decide +kernel)
private theorem row1291 : Certified 1291 := certify 1291 454 508 (by decide +kernel)
private theorem row1292 : Certified 1292 := certify 1292 486 561 (by decide +kernel)
private theorem row1293 : Certified 1293 := certify 1293 500 559 (by decide +kernel)
private theorem row1294 : Certified 1294 := certify 1294 464 521 (by decide +kernel)
private theorem row1295 : Certified 1295 := certify 1295 479 526 (by decide +kernel)
private theorem row1296 : Certified 1296 := certify 1296 476 529 (by decide +kernel)
private theorem row1297 : Certified 1297 := certify 1297 512 579 (by decide +kernel)
private theorem row1298 : Certified 1298 := certify 1298 492 532 (by decide +kernel)
private theorem row1299 : Certified 1299 := certify 1299 494 564 (by decide +kernel)
private theorem row1300 : Certified 1300 := certify 1300 430 514 (by decide +kernel)
private theorem row1301 : Certified 1301 := certify 1301 535 587 (by decide +kernel)
private theorem row1302 : Certified 1302 := certify 1302 476 550 (by decide +kernel)
private theorem row1303 : Certified 1303 := certify 1303 450 526 (by decide +kernel)
private theorem row1304 : Certified 1304 := certify 1304 440 484 (by decide +kernel)
private theorem row1305 : Certified 1305 := certify 1305 460 537 (by decide +kernel)
private theorem row1306 : Certified 1306 := certify 1306 450 498 (by decide +kernel)
private theorem row1307 : Certified 1307 := certify 1307 407 470 (by decide +kernel)
private theorem row1308 : Certified 1308 := certify 1308 366 421 (by decide +kernel)
private theorem row1309 : Certified 1309 := certify 1309 468 514 (by decide +kernel)
private theorem row1310 : Certified 1310 := certify 1310 412 491 (by decide +kernel)
private theorem row1311 : Certified 1311 := certify 1311 457 513 (by decide +kernel)
private theorem row1312 : Certified 1312 := certify 1312 460 519 (by decide +kernel)
private theorem row1313 : Certified 1313 := certify 1313 477 515 (by decide +kernel)
private theorem row1314 : Certified 1314 := certify 1314 473 525 (by decide +kernel)
private theorem row1315 : Certified 1315 := certify 1315 429 492 (by decide +kernel)
private theorem row1316 : Certified 1316 := certify 1316 438 492 (by decide +kernel)
private theorem row1317 : Certified 1317 := certify 1317 497 557 (by decide +kernel)
private theorem row1318 : Certified 1318 := certify 1318 458 515 (by decide +kernel)
private theorem row1319 : Certified 1319 := certify 1319 421 466 (by decide +kernel)
private theorem row1320 : Certified 1320 := certify 1320 438 484 (by decide +kernel)
private theorem row1321 : Certified 1321 := certify 1321 442 504 (by decide +kernel)
private theorem row1322 : Certified 1322 := certify 1322 467 520 (by decide +kernel)
private theorem row1323 : Certified 1323 := certify 1323 436 492 (by decide +kernel)
private theorem row1324 : Certified 1324 := certify 1324 462 497 (by decide +kernel)
private theorem row1325 : Certified 1325 := certify 1325 457 514 (by decide +kernel)
private theorem row1326 : Certified 1326 := certify 1326 454 502 (by decide +kernel)
private theorem row1327 : Certified 1327 := certify 1327 494 558 (by decide +kernel)
private theorem row1328 : Certified 1328 := certify 1328 450 516 (by decide +kernel)
private theorem row1329 : Certified 1329 := certify 1329 509 564 (by decide +kernel)
private theorem row1330 : Certified 1330 := certify 1330 471 523 (by decide +kernel)
private theorem row1331 : Certified 1331 := certify 1331 433 486 (by decide +kernel)
private theorem row1332 : Certified 1332 := certify 1332 443 496 (by decide +kernel)
private theorem row1333 : Certified 1333 := certify 1333 453 502 (by decide +kernel)
private theorem row1334 : Certified 1334 := certify 1334 513 568 (by decide +kernel)
private theorem row1335 : Certified 1335 := certify 1335 537 595 (by decide +kernel)
private theorem row1336 : Certified 1336 := certify 1336 487 546 (by decide +kernel)
private theorem row1337 : Certified 1337 := certify 1337 473 530 (by decide +kernel)
private theorem row1338 : Certified 1338 := certify 1338 417 488 (by decide +kernel)
private theorem row1339 : Certified 1339 := certify 1339 438 487 (by decide +kernel)
private theorem row1340 : Certified 1340 := certify 1340 479 521 (by decide +kernel)
private theorem row1341 : Certified 1341 := certify 1341 466 528 (by decide +kernel)
private theorem row1342 : Certified 1342 := certify 1342 471 550 (by decide +kernel)
private theorem row1343 : Certified 1343 := certify 1343 455 506 (by decide +kernel)

private theorem group1280 (i : Fin 64) : Certified (1280+i.val) := by
  fin_cases i
  · exact row1280
  · exact row1281
  · exact row1282
  · exact row1283
  · exact row1284
  · exact row1285
  · exact row1286
  · exact row1287
  · exact row1288
  · exact row1289
  · exact row1290
  · exact row1291
  · exact row1292
  · exact row1293
  · exact row1294
  · exact row1295
  · exact row1296
  · exact row1297
  · exact row1298
  · exact row1299
  · exact row1300
  · exact row1301
  · exact row1302
  · exact row1303
  · exact row1304
  · exact row1305
  · exact row1306
  · exact row1307
  · exact row1308
  · exact row1309
  · exact row1310
  · exact row1311
  · exact row1312
  · exact row1313
  · exact row1314
  · exact row1315
  · exact row1316
  · exact row1317
  · exact row1318
  · exact row1319
  · exact row1320
  · exact row1321
  · exact row1322
  · exact row1323
  · exact row1324
  · exact row1325
  · exact row1326
  · exact row1327
  · exact row1328
  · exact row1329
  · exact row1330
  · exact row1331
  · exact row1332
  · exact row1333
  · exact row1334
  · exact row1335
  · exact row1336
  · exact row1337
  · exact row1338
  · exact row1339
  · exact row1340
  · exact row1341
  · exact row1342
  · exact row1343

theorem certificates (t : ℕ) (lo : 768≤t) (hi : t<1344) : Certified t := by
  by_cases part768 : t<832
  · have h := group768 ⟨t-768,by omega⟩
    change Certified (768+(t-768)) at h
    rwa [Nat.add_sub_of_le (by omega : 768≤t)] at h
  by_cases part832 : t<896
  · have h := group832 ⟨t-832,by omega⟩
    change Certified (832+(t-832)) at h
    rwa [Nat.add_sub_of_le (by omega : 832≤t)] at h
  by_cases part896 : t<960
  · have h := group896 ⟨t-896,by omega⟩
    change Certified (896+(t-896)) at h
    rwa [Nat.add_sub_of_le (by omega : 896≤t)] at h
  by_cases part960 : t<1024
  · have h := group960 ⟨t-960,by omega⟩
    change Certified (960+(t-960)) at h
    rwa [Nat.add_sub_of_le (by omega : 960≤t)] at h
  by_cases part1024 : t<1088
  · have h := group1024 ⟨t-1024,by omega⟩
    change Certified (1024+(t-1024)) at h
    rwa [Nat.add_sub_of_le (by omega : 1024≤t)] at h
  by_cases part1088 : t<1152
  · have h := group1088 ⟨t-1088,by omega⟩
    change Certified (1088+(t-1088)) at h
    rwa [Nat.add_sub_of_le (by omega : 1088≤t)] at h
  by_cases part1152 : t<1216
  · have h := group1152 ⟨t-1152,by omega⟩
    change Certified (1152+(t-1152)) at h
    rwa [Nat.add_sub_of_le (by omega : 1152≤t)] at h
  by_cases part1216 : t<1280
  · have h := group1216 ⟨t-1216,by omega⟩
    change Certified (1216+(t-1216)) at h
    rwa [Nat.add_sub_of_le (by omega : 1216≤t)] at h
  have h := group1280 ⟨t-1280,by omega⟩
  change Certified (1280+(t-1280)) at h
  rwa [Nat.add_sub_of_le (by omega : 1280≤t)] at h

#print axioms certificates
end CollatzConjecture.PureConsecutiveUpper768
