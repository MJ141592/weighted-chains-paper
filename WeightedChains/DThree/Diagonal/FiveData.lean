import WeightedChains.DThree.Diagonal.FiniteCover

/-! An integer certificate for the 5-dimensional four-letter cube. Each seed
is one monotone path of seven words. A word is written in base four, with the
first coordinate in the units place. Coordinate permutations give labelled rows. -/

namespace WeightedChains.DThree.Diagonal.Five

open FiniteCover
abbrev Code := Fin 1024

def seeds : List (Row 1024) :=
  [
    ⟨4092, [1008, 1009, 1013, 1014, 1018, 1019, 1023]⟩,
    ⟨14916, [992, 993, 997, 998, 999, 1003, 1007]⟩,
    ⟨1452, [992, 993, 997, 998, 1002, 1003, 1007]⟩,
    ⟨12948, [928, 929, 930, 931, 935, 939, 943]⟩,
    ⟨6060, [928, 929, 930, 934, 935, 939, 943]⟩,
    ⟨1452, [928, 929, 930, 934, 938, 939, 943]⟩,
    ⟨1992, [672, 673, 674, 675, 679, 683, 687]⟩,
    ⟨12924, [672, 673, 674, 678, 679, 683, 687]⟩,
    ⟨4092, [672, 673, 674, 678, 682, 683, 687]⟩,
    ⟨17688, [976, 977, 978, 982, 983, 987, 991]⟩,
    ⟨2772, [976, 977, 981, 982, 986, 987, 991]⟩,
    ⟨25200, [912, 913, 914, 918, 919, 923, 927]⟩,
    ⟨47826, [912, 913, 917, 918, 922, 923, 927]⟩,
    ⟨8142, [656, 657, 658, 659, 663, 667, 671]⟩,
    ⟨3444, [656, 657, 658, 662, 666, 667, 671]⟩,
    ⟨19140, [848, 849, 850, 851, 855, 859, 863]⟩,
    ⟨4302, [592, 593, 594, 595, 599, 603, 607]⟩,
    ⟨3444, [592, 593, 594, 598, 599, 603, 607]⟩,
    ⟨17478, [592, 593, 594, 598, 602, 603, 607]⟩,
    ⟨16368, [592, 593, 597, 598, 602, 603, 607]⟩,
    ⟨14916, [336, 337, 338, 339, 343, 347, 351]⟩,
    ⟨4092, [336, 337, 341, 342, 343, 347, 351]⟩,
    ⟨36828, [960, 961, 962, 966, 967, 971, 975]⟩,
    ⟨9834, [896, 897, 898, 899, 903, 907, 911]⟩,
    ⟨54324, [896, 897, 898, 902, 903, 907, 911]⟩,
    ⟨13062, [896, 897, 898, 902, 906, 907, 911]⟩,
    ⟨5406, [896, 897, 901, 902, 906, 907, 911]⟩,
    ⟨5544, [640, 641, 642, 646, 647, 651, 655]⟩,
    ⟨35376, [640, 641, 645, 646, 647, 651, 655]⟩,
    ⟨5742, [832, 833, 834, 835, 839, 843, 847]⟩,
    ⟨44154, [832, 833, 837, 838, 839, 843, 847]⟩,
    ⟨3630, [832, 833, 837, 838, 842, 843, 847]⟩,
    ⟨30930, [576, 577, 578, 579, 583, 587, 591]⟩,
    ⟨22956, [576, 577, 578, 582, 583, 587, 591]⟩,
    ⟨3066, [576, 577, 581, 582, 586, 587, 591]⟩,
    ⟨24552, [320, 321, 325, 326, 330, 331, 335]⟩,
    ⟨36828, [768, 769, 773, 774, 775, 779, 783]⟩,
    ⟨16368, [512, 513, 517, 518, 522, 523, 527]⟩,
    ⟨8520, [256, 257, 258, 259, 263, 267, 271]⟩,
    ⟨7848, [256, 257, 261, 262, 263, 267, 271]⟩,
    ⟨4092, [0, 1, 2, 3, 7, 11, 15]⟩
  ]

def digit (v : Code) (i : ℕ) := v.val / 4^i % 4

def level (v : Code) : ℕ := digit v 0 + digit v 1 + digit v 2 + digit v 3 + digit v 4

def below (u v : Code) : Bool :=
  (Nat.ble (digit u 0) (digit v 0)) && (Nat.ble (digit u 1) (digit v 1)) &&
  (Nat.ble (digit u 2) (digit v 2)) && (Nat.ble (digit u 3) (digit v 3)) &&
  (Nat.ble (digit u 4) (digit v 4))

def layer (r : ℕ) := (List.finRange 1024).filter (fun v ↦ level v == r)

def edgeGroups : List (List (Row 1024)) :=
  (layer 7).map fun u ↦ ((layer 8).filter (below u)).map fun v ↦ ⟨8712,[u,v]⟩

def middle := edgeGroups.flatten

def rows : List (Row 1024) :=
  seeds.map (fun r ↦ ⟨120*r.weight,r.vertices⟩) ++ middle

def countDigit (v : Code) (j : ℕ) : ℕ :=
  (if digit v 0 = j then 1 else 0) + (if digit v 1 = j then 1 else 0) +
  (if digit v 2 = j then 1 else 0) + (if digit v 3 = j then 1 else 0) +
  (if digit v 4 = j then 1 else 0)

def key (v : Code) : Fin 216 :=
  Fin.ofNat 216 (countDigit v 0 + 6*countDigit v 1 + 36*countDigit v 2)

def typeRows := rows.map fun r ↦ (⟨r.weight,r.vertices.map key⟩ : Row 216)

def population : Vector ℕ 216 :=
  tally (Vector.replicate 216 0) [⟨1,(List.finRange 1024).map key⟩]

def scores : Vector ℕ 216 := tally (Vector.replicate 216 0) typeRows


def sepCost (a b : ℕ) : ℕ := if a = b then 0 else 1

def distance (u v : Code) : ℕ :=
  sepCost (digit u 0) (digit v 0) + sepCost (digit u 1) (digit v 1) +
  sepCost (digit u 2) (digit v 2) + sepCost (digit u 3) (digit v 3) +
  sepCost (digit u 4) (digit v 4)

def conflicts (u v : Code) : Bool := below u v && (u != v) && Nat.ble (distance u v) 2

def valid : List Code → Bool
  | [] => true
  | u :: us => us.all (conflicts u) && valid us

end WeightedChains.DThree.Diagonal.Five
