import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1513_aux
open Finset
variable {n : Nat}
private abbrev V (n : Nat) := Finset (Fin n)
private abbrev Pins (n : Nat) := Finset (Fin n × Bool)
private def covers (G : Finset (Fin n × Fin n)) (C : V n) :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
private def satisfies (P : Pins n) (C : V n) :=
  ∀ a ∈ P, decide (a.1 ∈ C) = a.2
private def bipart (G : Finset (Fin n × Fin n)) (D S : V n) :=
  ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)
private def feasible (G : Finset (Fin n × Fin n)) (D Z : V n) (P : Pins n) (C : V n) :=
  covers G C ∧ satisfies P C ∧ C ∩ D = Z
-- On one side take the union and on the other take the intersection.
private def mix (S A B : V n) := univ.filter fun v =>
  if v ∈ S then v ∈ A ∨ v ∈ B else v ∈ A ∧ v ∈ B
private theorem mem_mix (S A B : V n) (i : Fin n) :
    i ∈ mix S A B ↔ (if i ∈ S then i ∈ A ∨ i ∈ B else i ∈ A ∧ i ∈ B) := by simp [mix]
private theorem mix_ok {G : Finset (Fin n × Fin n)} {D Z S A B : V n} {P : Pins n}
    (hb : bipart G D S) (ha : feasible G D Z P A) (hc : feasible G D Z P B) :
    feasible G D Z P (mix S A B) := by
  obtain ⟨ca,pa,da⟩ := ha
  obtain ⟨cb,pb,db⟩ := hc
  have same (i : Fin n) (hi : i∈D) : i∈A ↔ i∈B := by
    have eq := da.trans db.symm
    have t : i∈A∩D ↔ i∈B∩D := by rw [eq]
    simpa [hi] using t
  refine ⟨?_,?_,?_⟩
  · intro e he
    have x := ca e he
    have y := cb e he
    simp only [mem_mix]
    by_cases h1 : e.1∈D
    · have z := same _ h1
      by_cases h2 : e.2∈D
      · have z' := same _ h2
        split_ifs <;> tauto
      · split_ifs <;> tauto
    · by_cases h2 : e.2∈D
      · have z := same _ h2
        split_ifs <;> tauto
      · have z := hb e he h1 h2
        split_ifs <;> tauto
  · intro a h
    have x := pa a h
    have y := pb a h
    by_cases ha : a.1∈A <;> by_cases hb : a.1∈B <;> by_cases hs : a.1∈S <;> simp_all [mix]
  · rw [←da]
    ext i
    simp only [mem_inter,mem_mix]
    by_cases hd : i∈D
    · have z := same i hd
      split_ifs <;> tauto
    · simp [hd]

private theorem cost_mix (S A B : V n) (w : Fin n → Nat) :
    (mix S A B).sum w + (mix (univ \ S) A B).sum w = A.sum w + B.sum w := by
  classical
  have cost (C : V n) : C.sum w = ∑ i : Fin n, if i∈C then w i else 0 := by
    rw [←Finset.sum_filter]; simp
  simp only [cost,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mem_mix,mem_sdiff,mem_univ,true_and]
  by_cases a : i∈A <;> by_cases b : i∈B <;> by_cases s : i∈S <;> simp [*]

private theorem bip_compl {G : Finset (Fin n × Fin n)} {D S : V n} (h : bipart G D S) :
    bipart G D (univ \ S) := by
  intro e he h1 h2
  have z := h e he h1 h2
  simp only [mem_sdiff,mem_univ,true_and,not_not]
  tauto

private def median (A B C : V n) := (A∩B) ∪ (A∩C) ∪ (B∩C)

private theorem median_opt {G : Finset (Fin n × Fin n)} {D Z S : V n} {P : Pins n}
    {w : Fin n → Nat} {k : Nat} (hb : bipart G D S)
    (floor : ∀ C, feasible G D Z P C → k ≤ C.sum w)
    (A B C : V n) (ha : feasible G D Z P A ∧ A.sum w = k)
    (hb' : feasible G D Z P B ∧ B.sum w = k)
    (hc : feasible G D Z P C ∧ C.sum w = k) :
    feasible G D Z P (median A B C) ∧ (median A B C).sum w = k := by
  let good := fun X => feasible G D Z P X ∧ X.sum w = k
  have joinMeet (X Y : V n) (hx : good X) (hy : good Y) :
      good (mix S X Y) ∧ good (mix (univ \ S) X Y) := by
    have fj := mix_ok hb hx.1 hy.1
    have fm := mix_ok (bip_compl hb) hx.1 hy.1
    have a := floor _ fj
    have b := floor _ fm
    have e := cost_mix S X Y w
    rw [hx.2,hy.2] at e
    exact ⟨⟨fj,by omega⟩,⟨fm,by omega⟩⟩
  have ab := joinMeet A B ha hb'
  have ac := (joinMeet (mix S A B) C ab.1 hc).2
  have z := (joinMeet (mix (univ \ S) A B) _ ab.2 ac).1
  have eq : mix S (mix (univ \ S) A B) (mix (univ \ S) (mix S A B) C) = median A B C := by
    ext i
    simp only [mem_mix,mem_sdiff,mem_univ,true_and,median,mem_union,mem_inter]
    by_cases hs : i∈S <;> simp [hs] <;> tauto
  rwa [eq] at z

private theorem median_vote (a : Fin n × Bool) (A B C : V n)
    (h : ((decide (a.1∈A)=a.2 ∧ decide (a.1∈B)=a.2) ∨
      (decide (a.1∈A)=a.2 ∧ decide (a.1∈C)=a.2) ∨
      (decide (a.1∈B)=a.2 ∧ decide (a.1∈C)=a.2))) :
    decide (a.1∈median A B C)=a.2 := by
  by_cases x : a.1∈A <;> by_cases y : a.1∈B <;> by_cases z : a.1∈C <;> simp_all [median]

-- Three covers, each omitting a different pin, have a majority satisfying all pins.
private theorem helly (F : V n → Prop) (med : ∀ A B C, F A → F B → F C → F (median A B C))
    (Q : Pins n) (bad : ¬ ∃ C, F C ∧ satisfies Q C) :
    ∃ T ⊆ Q, T.card ≤ 2 ∧ ¬ ∃ C, F C ∧ satisfies T C := by
  classical
  by_cases small : Q.card ≤ 2
  · exact ⟨Q,Subset.rfl,small,bad⟩
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp (by omega : 2<Q.card)
  by_cases fail : ∃ i∈Q, ¬ ∃ C, F C ∧ satisfies (Q.erase i) C
  · obtain ⟨i,hi,hn⟩ := fail
    obtain ⟨T,ht,sz,hh⟩ := helly F med (Q.erase i) hn
    exact ⟨T,ht.trans (erase_subset _ _),sz,hh⟩
  push Not at fail
  obtain ⟨A,oa,pa⟩ := fail a ha
  obtain ⟨B,ob,pb⟩ := fail b hb
  obtain ⟨C,oc,pc⟩ := fail c hc
  apply False.elim (bad ⟨_,med _ _ _ oa ob oc,?_⟩)
  intro v hv
  apply median_vote
  by_cases va : v=a
  · subst v
    exact Or.inr (Or.inr ⟨pb _ (mem_erase.mpr ⟨hab,ha⟩),pc _ (mem_erase.mpr ⟨hac,ha⟩)⟩)
  by_cases vb : v=b
  · subst v
    exact Or.inr (Or.inl ⟨pa _ (mem_erase.mpr ⟨va,hb⟩),pc _ (mem_erase.mpr ⟨hbc,hb⟩)⟩)
  exact Or.inl ⟨pa _ (mem_erase.mpr ⟨va,hv⟩),pb _ (mem_erase.mpr ⟨vb,hv⟩)⟩
termination_by Q.card
decreasing_by exact card_erase_lt_of_mem hi

private theorem sat_union (U W : Pins n) (C : V n) :
    satisfies (U∪W) C ↔ satisfies U C ∧ satisfies W C := by
  constructor
  · intro h
    exact ⟨fun a ha => h a (mem_union_left _ ha),fun a ha => h a (mem_union_right _ ha)⟩
  · rintro ⟨hu,hw⟩ a ha
    exact (mem_union.mp ha).elim (hu a) (hw a)

-- Ruling out every cover at the current cost raises the branch floor by one.
private theorem peel {G : Finset (Fin n × Fin n)} {D Z S : V n} (hb : bipart G D S)
    (w : Fin n → Nat) (Q : Pins n) (B t k : Nat) (P : Pins n)
    (floor : ∀ C, feasible G D Z P C → k ≤ C.sum w) (span : B < k+t)
    (bad : ¬∃ C, feasible G D Z P C ∧ satisfies Q C ∧ C.sum w ≤ B) :
    ∃ T ⊆ Q, T.card ≤ 2*t ∧ ¬∃ C, feasible G D Z P C ∧ satisfies T C ∧ C.sum w ≤ B := by
  classical
  by_cases over : B < k
  · refine ⟨∅,empty_subset _,by simp,?_⟩
    rintro ⟨C,fc,_,le⟩
    have := floor C fc
    omega
  cases t with
  | zero => omega
  | succ u =>
    let F := fun C => feasible G D Z P C ∧ C.sum w = k
    have noOpt : ¬ ∃ C, F C ∧ satisfies Q C := by
      rintro ⟨C,⟨fc,eq⟩,pc⟩
      exact bad ⟨C,fc,pc,by omega⟩
    obtain ⟨U,hU,szU,denied⟩ := helly F (median_opt hb floor) Q noOpt
    have split (C : V n) :
        feasible G D Z (P∪U) C ↔ feasible G D Z P C ∧ satisfies U C := by
      simp only [feasible,sat_union]
      tauto
    have nextFloor (C : V n) (fc : feasible G D Z (P∪U) C) : k+1 ≤ C.sum w := by
      obtain ⟨old,pu⟩ := (split C).mp fc
      have lo := floor C old
      have ne : C.sum w ≠ k := fun eq => denied ⟨C,⟨old,eq⟩,pu⟩
      omega
    have nextBad : ¬ ∃ C, feasible G D Z (P∪U) C ∧ satisfies Q C ∧ C.sum w ≤ B := by
      rintro ⟨C,fc,pq,le⟩
      exact bad ⟨C,((split C).mp fc).1,pq,le⟩
    obtain ⟨W,hW,szW,deniedW⟩ :=
      peel hb w Q B u (k+1) (P∪U) nextFloor (by omega) nextBad
    refine ⟨U∪W,union_subset hU hW,?_,?_⟩
    · have h := card_union_le U W
      omega
    · rintro ⟨C,fc,pins,le⟩
      obtain ⟨pu,pw⟩ := (sat_union U W C).mp pins
      exact deniedW ⟨C,(split C).mpr ⟨fc,pu⟩,pw,le⟩
termination_by t

end PEqualNP.Outside.L_lib_1513_aux

open Finset PEqualNP.Outside.L_lib_1513_aux in
theorem PEqualNP.Outside.L_lib_1513 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let cover := fun {N : Nat} (G : Finset (Fin N × Fin N)) (C : Finset (Fin N)) =>
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
let opt := fun {N : Nat} (G : Finset (Fin N × Fin N)) (w : Fin N → Nat) (C : Finset (Fin N)) =>
  cover G C ∧ ∀ B, cover G B → C.sum w ≤ B.sum w
let bip := fun {N : Nat} (G : Finset (Fin N × Fin N)) (D S : Finset (Fin N)) =>
  ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)
let view := fun {k N : Nat} (p : Fin k → Fin N) (C : Finset (Fin N)) =>
  Finset.univ.filter (fun i => p i ∈ C)
let pins := fun {n : Nat} (Q : Finset (Fin n × Bool)) (C : Finset (Fin n)) =>
  ∀ a ∈ Q, decide (a.1 ∈ C)=a.2
∀ (n r : Nat) (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
  (D S C0 : Finset (Fin n)) (P Q : Finset (Fin n × Bool)), bip G D S → opt G w C0 →
let B := C0.sum w+r
let ok := fun (T : Finset (Fin n × Bool)) => ∃ C, cover G C ∧ pins P C ∧ pins T C ∧ C.sum w ≤ B
let costs := fun (Z : Finset (Fin n)) =>
  (Finset.univ.filter (fun C : Finset (Fin n) => cover G C ∧ pins P C ∧ C ∩ D=Z)).image (fun C => C.sum w)
let allowance := fun (Z : Finset (Fin n)) =>
  if h : (costs Z).Nonempty then (B+1)-(costs Z).min' h else 0
¬ok Q → ∃ T ⊆ Q, ¬ok T ∧ T.card ≤ 2*D.powerset.sum allowance ∧
  T.card ≤ 2*(r+1)*2^D.card := by
  classical
  dsimp only
  intro n r G w D S C0 P Q hb ho
  change bipart G D S at hb
  let B := C0.sum w+r
  let ok (T : Pins n) := ∃ C, covers G C ∧ satisfies P C ∧ satisfies T C ∧ C.sum w ≤ B
  let costs (Z : V n) := (univ.filter (fun C : V n => feasible G D Z P C)).image (fun C => C.sum w)
  let allowance (Z : V n) := if h : (costs Z).Nonempty then (B+1)-(costs Z).min' h else 0
  suffices h : ¬ok Q → ∃ T ⊆ Q, ¬ok T ∧ T.card ≤ 2*D.powerset.sum allowance ∧ T.card ≤ 2*(r+1)*2^D.card by
    unfold ok allowance costs feasible covers satisfies B at h
    convert! h using 0; congr!
  intro denied
  have cost_mem (Z : V n) (k : Nat) : k∈costs Z ↔ ∃ C, feasible G D Z P C ∧ C.sum w=k := by
    simp only [costs,mem_image,mem_filter,mem_univ,true_and]
  have branch (Z : V n) : ∃ T ⊆ Q, T.card ≤ 2*allowance Z ∧
      ¬∃ C, feasible G D Z P C ∧ satisfies T C ∧ C.sum w≤B := by
    by_cases h : (costs Z).Nonempty
    · let k := (costs Z).min' h
      have floor (C : V n) (fc : feasible G D Z P C) : k ≤ C.sum w :=
        min'_le _ _ ((cost_mem _ _).mpr ⟨C,fc,rfl⟩)
      have bound : allowance Z = B+1-k := by simp [allowance,h,k]
      have span : B < k + allowance Z := by rw [bound]; omega
      apply peel hb w Q B (allowance Z) k P floor span
      rintro ⟨C,⟨cv,pp,_⟩,pq,le⟩
      exact denied ⟨C,cv,pp,pq,le⟩
    · refine ⟨∅,empty_subset _,by simp,?_⟩
      rintro ⟨C,fc,_,_⟩
      exact h ⟨_,(cost_mem _ _).mpr ⟨C,fc,rfl⟩⟩
  choose T sub size obs using branch
  let U := D.powerset.biUnion T
  have sumBound : U.card ≤ 2 * D.powerset.sum allowance := by
    calc U.card ≤ ∑ Z ∈ D.powerset, (T Z).card := card_biUnion_le
         _ ≤ ∑ Z ∈ D.powerset, 2 * allowance Z := sum_le_sum fun Z _ => size Z
         _ = _ := (mul_sum ..).symm
  refine ⟨U,?_,?_,sumBound,?_⟩
  · intro a ha
    obtain ⟨Z,_,hz⟩ := mem_biUnion.mp ha
    exact sub Z hz
  · rintro ⟨C,cv,pp,pu,le⟩
    let Z := C∩D
    have hz : Z∈D.powerset := mem_powerset.mpr inter_subset_right
    apply obs Z ⟨C,⟨cv,pp,rfl⟩,?_,le⟩
    intro a ha
    exact pu a (mem_biUnion.mpr ⟨Z,hz,ha⟩)
  · have cap (Z : V n) : allowance Z ≤ r+1 := by
      unfold allowance
      split
      next h =>
        obtain ⟨C,fc,eq⟩ := (cost_mem _ _).mp (min'_mem _ h)
        have lo := ho.2 C fc.1
        dsimp [B]
        omega
      next => omega
    have h := sum_le_sum (s:=D.powerset) (fun Z _ => cap Z)
    simp only [sum_const,nsmul_eq_mul,card_powerset] at h
    calc U.card ≤ 2 * D.powerset.sum allowance := sumBound
         _ ≤ 2 * (2^D.card * (r+1)) := Nat.mul_le_mul_left _ h
         _ = _ := by ring
