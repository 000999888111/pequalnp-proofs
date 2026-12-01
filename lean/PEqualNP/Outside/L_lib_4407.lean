import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4407_aux

theorem testBit_add_pow2_lt {s m j : Nat} (hj : j < m) :
    (s + 2 ^ m).testBit j = s.testBit j := by
  rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hj]

theorem testBit_add_pow2_eq {s m : Nat} (hs : s < 2 ^ m) :
    (s + 2 ^ m).testBit m = true := by
  have hm : 0 < 2 ^ m := Nat.pow_pos (by omega)
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.add_div_right s hm, Nat.div_eq_of_lt hs]
  decide

theorem code_spec : ∀ (m : Nat) (p : Fin m → Bool),
    (∑ i : Fin m, if p i = true then 2 ^ (i : Nat) else 0) < 2 ^ m ∧
    ∀ j : Fin m, (∑ i : Fin m, if p i = true then 2 ^ (i : Nat) else 0).testBit j.val = p j := by
  intro m
  induction m with
  | zero =>
    intro p
    refine ⟨by simp, fun j => j.elim0⟩
  | succ m ih =>
    intro p
    have hind := ih (fun i => p i.castSucc)
    have hlt := hind.1
    have htb := hind.2
    have hsplit : (∑ i : Fin (m + 1), if p i = true then 2 ^ (i : Nat) else 0) =
        (∑ i : Fin m, if p i.castSucc = true then 2 ^ (i : Nat) else 0) +
        (if p (Fin.last m) = true then 2 ^ m else 0) := by
      rw [Fin.sum_univ_castSucc]; rfl
    refine ⟨?_, ?_⟩
    · rw [hsplit]
      cases hb : p (Fin.last m) <;> simp [Nat.pow_succ] <;> omega
    · intro j
      rw [hsplit]
      refine Fin.lastCases ?_ ?_ j
      · cases hb : p (Fin.last m)
        · simp [Nat.testBit_eq_false_of_lt hlt]
        · simpa using testBit_add_pow2_eq hlt
      · intro i
        have hi : i.val < m := i.isLt
        cases hb : p (Fin.last m)
        · simpa using htb i
        · simpa [Fin.val_castSucc] using (testBit_add_pow2_lt hi).trans (htb i)

def decPt {n : Nat} (m : Nat) : Fin n → Bool := fun i => Nat.testBit m i.val

theorem decPt_code {n : Nat} (p : Fin n → Bool) :
    decPt (∑ i : Fin n, if p i = true then 2 ^ (i : Nat) else 0) = p := by
  funext j
  exact (code_spec n p).2 j

def codeNat (n m : Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc + if Nat.testBit m i then 2 ^ i else 0) 0

theorem sum_eq_fold_range : ∀ (n : Nat) (f : Nat → Nat),
    (∑ i : Fin n, f i.val) = (List.range n).foldl (fun acc i => acc + f i) 0 := by
  intro n
  induction n with
  | zero => intro f; simp
  | succ n ih =>
    intro f
    rw [Fin.sum_univ_castSucc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simpa [Fin.val_castSucc, Fin.val_last] using congrArg (· + f n) (ih f)

theorem code_decPt_eq {n m : Nat} (h : codeNat n m = m) :
    (∑ i : Fin n, if decPt (n := n) m i = true then 2 ^ (i : Nat) else 0) = m := by
  have hs := sum_eq_fold_range n (fun i => if Nat.testBit m i then 2 ^ i else 0)
  exact hs.trans h

theorem sum_eq_sum_wit {n k : Nat} {R : Finset (Fin n → Bool)}
    (ms : List Nat)
    (hnd : ms.Nodup)
    (hsub : ∀ m ∈ ms, decPt (n := n) m ∈ R ∧ codeNat n m = m)
    (f : (Fin n → Bool) → ZMod k)
    (hf0 : ∀ p ∈ R, (∑ i : Fin n, if p i = true then 2 ^ (i : Nat) else 0) ∉ ms → f p = 0) :
    (∑ p ∈ R, f p) = (ms.map (fun m => f (decPt m))).sum := by
  let S : Finset (Fin n → Bool) := (ms.map (decPt (n := n))).toFinset
  have hSR : S ⊆ R := by
    intro p hp
    simp only [S, List.mem_toFinset, List.mem_map] at hp
    obtain ⟨m, hm, rfl⟩ := hp
    exact (hsub m hm).1
  have hz : ∀ p ∈ R, p ∉ S → f p = 0 := by
    intro p hpR hpS
    apply hf0 p hpR
    intro hmem
    apply hpS
    simp only [S, List.mem_toFinset, List.mem_map]
    exact ⟨_, hmem, decPt_code p⟩
  rw [← Finset.sum_subset hSR hz]
  have hnodup : (ms.map (decPt (n := n))).Nodup := by
    refine List.Nodup.map_on ?_ hnd
    intro a ha b hb hab
    have hca := congrArg (fun p : Fin n → Bool => ∑ i : Fin n, if p i = true then 2 ^ (i : Nat) else 0) hab
    rw [code_decPt_eq (hsub a ha).2, code_decPt_eq (hsub b hb).2] at hca
    exact hca
  change (∑ p ∈ (ms.map (decPt (n := n))).toFinset, f p) = _
  rw [List.sum_toFinset _ hnodup, List.map_map]
  rfl

theorem coeff_zero (wit : List (Nat × Nat)) (q : Nat) (h : q ∉ wit.map Prod.fst) :
    (wit.find? (fun pc => Nat.beq pc.1 q)).elim 0 Prod.snd = 0 := by
  have hnone : wit.find? (fun pc => Nat.beq pc.1 q) = none := by
    refine List.find?_eq_none.mpr fun pc hpc => ?_
    simp only [Nat.beq_eq]
    exact fun he => h (List.mem_map.mpr ⟨pc, hpc, he⟩)
  rw [hnone]; rfl

theorem list_sum_cast (k : Nat) (f : Nat → Nat) : ∀ (l : List Nat),
    (l.map (fun m => (f m : ZMod k))).sum = ((l.map f).sum : ZMod k)
  | [] => by simp
  | a :: t => by simp [list_sum_cast k f t]

theorem neg_bridge {n k : Nat} (rel : Finset (Fin n → Bool))
    (x0 : Fin n → Bool)
    (hxNot : x0 ∉ rel)
    (hxIn : ∃ c : (Fin n → Bool) → ZMod k,
      (∑ p ∈ rel, c p) = 1 ∧ ∀ i, (∑ p ∈ rel, c p * (if p i then (1 : ZMod k) else 0)) = (if x0 i then (1 : ZMod k) else 0))
    {d : DecidablePred (fun (x : Fin n → Bool) => ∃ c : (Fin n → Bool) → ZMod k,
      (∑ p ∈ rel, c p) = 1 ∧ ∀ i, (∑ p ∈ rel, c p * (if p i then (1 : ZMod k) else 0)) = (if x i then (1 : ZMod k) else 0))}
    (hEq : @Finset.filter (Fin n → Bool)
      (fun x => ∃ c : (Fin n → Bool) → ZMod k,
        (∑ p ∈ rel, c p) = 1 ∧ ∀ i, (∑ p ∈ rel, c p * (if p i then (1 : ZMod k) else 0)) = (if x i then (1 : ZMod k) else 0))
      d Finset.univ = rel) : False := by
  have hxMem : x0 ∈ rel := by
    rw [← hEq, Finset.mem_filter]
    exact ⟨Finset.mem_univ x0, hxIn⟩
  exact hxNot hxMem

def wit : List (Nat × Nat) := [(3, 1), (5, 1), (7, 3)]
def ms : List Nat := wit.map Prod.fst
def coeff (q : Nat) : Nat := (wit.find? (fun pc => Nat.beq pc.1 q)).elim 0 Prod.snd
theorem hNd : ms.Nodup := by decide
theorem hCodeX : codeNat 3 1 = 1 := by decide
theorem hNotIn : ¬ (1 ∈ ({1, 6} : Finset Nat) ↔ (0 : Nat) = 1) := by decide
theorem hCodes : ms.all (fun m => decide (m ∈ ({1, 6} : Finset Nat) ↔ (0 : Nat) = 1) && Nat.beq (codeNat 3 m) m) = true := by decide
theorem hSum1 : (ms.map coeff).sum % 4 = 1 % 4 := by decide
theorem hSumBits : (List.range 3).all (fun idx => Nat.beq ((ms.map (fun m => if Nat.testBit m idx then coeff m else 0)).sum % 4) ((if Nat.testBit 1 idx then 1 else 0) % 4)) = true := by decide

end PEqualNP.Outside.L_lib_4407_aux

theorem PEqualNP.Outside.L_lib_4407 :
    ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
       let InHull : (k : Nat) → Finset (Fin 3 → Bool) → (Fin 3 → Bool) → Prop := fun k R x =>
         ∃ c : (Fin 3 → Bool) → ZMod k,
           (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
       let hull : (k : Nat) → Finset (Fin 3 → Bool) → Finset (Fin 3 → Bool) := fun k R =>
         @Finset.filter (Fin 3 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
           Finset.univ
       let rel : Finset (Fin 3 → Bool) :=
         Finset.univ.filter (fun p => ((∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 6} : Finset Nat) ↔ (0 : Nat) = 1))
       rel = hull 4 rel) := by
  intro hEq
  let rel : Finset (Fin 3 → Bool) := Finset.univ.filter (fun p => ((∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 6} : Finset Nat) ↔ (0 : Nat) = 1))
  let x0 : Fin 3 → Bool := PEqualNP.Outside.L_lib_4407_aux.decPt 1
  have hxNot : x0 ∉ rel := by
    intro hxMem
    simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and] at hxMem
    rw [PEqualNP.Outside.L_lib_4407_aux.code_decPt_eq PEqualNP.Outside.L_lib_4407_aux.hCodeX] at hxMem
    exact PEqualNP.Outside.L_lib_4407_aux.hNotIn (by simp [hxMem])
  have hsub : ∀ m ∈ PEqualNP.Outside.L_lib_4407_aux.ms, PEqualNP.Outside.L_lib_4407_aux.decPt (n := 3) m ∈ rel ∧ PEqualNP.Outside.L_lib_4407_aux.codeNat 3 m = m := by
    intro m hm
    have hc := Bool.and_eq_true_iff.mp (List.all_eq_true.mp PEqualNP.Outside.L_lib_4407_aux.hCodes m hm)
    have hcn : PEqualNP.Outside.L_lib_4407_aux.codeNat 3 m = m := Nat.beq_eq.mp hc.2
    refine ⟨?_, hcn⟩
    simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [PEqualNP.Outside.L_lib_4407_aux.code_decPt_eq hcn]
    exact decide_eq_true_iff.mp hc.1
  let c : (Fin 3 → Bool) → ZMod 4 := fun p => (PEqualNP.Outside.L_lib_4407_aux.coeff (∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0) : ZMod 4)
  have hxIn : ∃ c : (Fin 3 → Bool) → ZMod 4, (∑ p ∈ rel, c p) = 1 ∧ ∀ i, (∑ p ∈ rel, c p * (if p i then (1 : ZMod 4) else 0)) = (if x0 i then (1 : ZMod 4) else 0) := by
    refine ⟨c, ?_, ?_⟩
    · have hs := PEqualNP.Outside.L_lib_4407_aux.sum_eq_sum_wit PEqualNP.Outside.L_lib_4407_aux.ms PEqualNP.Outside.L_lib_4407_aux.hNd hsub c (fun p _ hp => by simp only [c, PEqualNP.Outside.L_lib_4407_aux.coeff]; rw [PEqualNP.Outside.L_lib_4407_aux.coeff_zero PEqualNP.Outside.L_lib_4407_aux.wit _ hp]; simp)
      rw [hs]
      have hmap : (PEqualNP.Outside.L_lib_4407_aux.ms.map (fun m => c (PEqualNP.Outside.L_lib_4407_aux.decPt m))) = (PEqualNP.Outside.L_lib_4407_aux.ms.map (fun m => (PEqualNP.Outside.L_lib_4407_aux.coeff m : ZMod 4))) := by
        refine List.map_congr_left fun m hm => ?_
        simp only [c, PEqualNP.Outside.L_lib_4407_aux.code_decPt_eq (hsub m hm).2]
      rw [hmap, PEqualNP.Outside.L_lib_4407_aux.list_sum_cast 4 PEqualNP.Outside.L_lib_4407_aux.coeff PEqualNP.Outside.L_lib_4407_aux.ms]
      have hm := (ZMod.natCast_eq_natCast_iff' _ 1 4).mpr PEqualNP.Outside.L_lib_4407_aux.hSum1
      simpa using hm
    · intro i
      let fi : (Fin 3 → Bool) → ZMod 4 := fun p => c p * (if p i then (1 : ZMod 4) else 0)
      have hs := PEqualNP.Outside.L_lib_4407_aux.sum_eq_sum_wit PEqualNP.Outside.L_lib_4407_aux.ms PEqualNP.Outside.L_lib_4407_aux.hNd hsub fi (fun p _ hp => by simp only [fi, c, PEqualNP.Outside.L_lib_4407_aux.coeff]; rw [PEqualNP.Outside.L_lib_4407_aux.coeff_zero PEqualNP.Outside.L_lib_4407_aux.wit _ hp]; simp)
      change (∑ p ∈ rel, fi p) = (if x0 i then (1 : ZMod 4) else 0)
      rw [hs]
      have hmap : (PEqualNP.Outside.L_lib_4407_aux.ms.map (fun m => fi (PEqualNP.Outside.L_lib_4407_aux.decPt m))) = (PEqualNP.Outside.L_lib_4407_aux.ms.map (fun m => ((if Nat.testBit m i.val then PEqualNP.Outside.L_lib_4407_aux.coeff m else 0 : Nat) : ZMod 4))) := by
        refine List.map_congr_left fun m hm => ?_
        dsimp only [fi, c]
        rw [PEqualNP.Outside.L_lib_4407_aux.code_decPt_eq (hsub m hm).2]
        by_cases hb : Nat.testBit m i.val = true <;> simp [PEqualNP.Outside.L_lib_4407_aux.decPt, hb]
      rw [hmap, PEqualNP.Outside.L_lib_4407_aux.list_sum_cast 4 (fun m => if Nat.testBit m i.val then PEqualNP.Outside.L_lib_4407_aux.coeff m else 0) PEqualNP.Outside.L_lib_4407_aux.ms]
      have hbi := Nat.beq_eq.mp (List.all_eq_true.mp PEqualNP.Outside.L_lib_4407_aux.hSumBits i.val (List.mem_range.mpr i.isLt))
      have hm := (ZMod.natCast_eq_natCast_iff' _ (if Nat.testBit 1 i.val then 1 else 0) 4).mpr hbi
      simp only [x0, PEqualNP.Outside.L_lib_4407_aux.decPt]
      cases hb : Nat.testBit 1 i.val <;> simpa [hb] using hm
  exact PEqualNP.Outside.L_lib_4407_aux.neg_bridge rel x0 hxNot hxIn hEq.symm
