import PEqualNP.Defs


namespace PEqualNP.Outside.L_lib_16328_aux
variable {n : Nat}

def N (adj : Fin n → Fin n → Bool) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun w => adj v w = true)
def Nc (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3) (v : Fin n) (a : ZMod 3) :=
  Finset.univ.filter (fun w => adj v w = true ∧ c w = a)
def nb2 (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3) (v : Fin n) (a : ZMod 3) :=
  (Finset.univ.filter (fun p : Fin n × Fin n =>
    adj v p.1 = true ∧ adj p.1 p.2 = true ∧ p.2 ≠ v ∧ c p.2 = a)).card
def nb3 (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3) (v : Fin n) (a : ZMod 3) :=
  (Finset.univ.filter (fun t : Fin n × Fin n × Fin n =>
    adj v t.1 = true ∧ adj t.1 t.2.1 = true ∧ t.2.1 ≠ v ∧
    adj t.2.1 t.2.2 = true ∧ t.2.2 ≠ t.1 ∧ c t.2.2 = a)).card

private def tails (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3) (w : Fin n) (a : ZMod 3) :=
  Finset.univ.filter (fun p : Fin n × Fin n =>
    adj w p.1 = true ∧ adj p.1 p.2 = true ∧ p.2 ≠ w ∧ c p.2 = a)

private theorem good_count (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3) (v : Fin n) (a : ZMod 3) :
    nb3 adj c v a = ∑ w ∈ N adj v, ((tails adj c w a).filter (fun p => p.1≠v)).card := by
  classical
  simp only [nb3,N,tails,Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : adj v w = true
  · simp only [hw,true_and,ite_true]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : x=v <;> simp [h,and_assoc]
  · simp [hw]

private theorem bad_count (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3)
    (sym : ∀ v w, adj v w = adj w v) (v w : Fin n) (a : ZMod 3) (hw : w∈N adj v) :
    ((tails adj c w a).filter (fun p => ¬p.1≠v)).card = ((Nc adj c v a).erase w).card := by
  classical
  have edge : adj w v = true := (sym w v).trans (Finset.mem_filter.mp hw).2
  simp only [tails,Nc,Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_prod_type]
  have reduce (x : Fin n) : (∑ z : Fin n, if adj w x = true ∧ adj x z = true ∧ z ≠ w ∧ c z = a then
      if ¬x≠v then 1 else 0 else 0) =
      if x=v then (∑ z : Fin n, if adj v z = true ∧ z ≠ w ∧ c z = a then 1 else 0) else 0 := by
    by_cases eq : x=v; · subst x; simp [edge]
    · simp [eq]
  simp_rw [reduce]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  apply congrArg Finset.card
  ext i
  simp [and_comm,and_left_comm,and_assoc]

theorem walk_count (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3)
    (sym : ∀ v w, adj v w = adj w v) (v : Fin n) (a : ZMod 3) :
    nb3 adj c v a + ((N adj v).card-1) * (Nc adj c v a).card =
      ∑ w ∈ N adj v, nb2 adj c w a := by
  classical
  have bad : (∑ w ∈ N adj v, ((Nc adj c v a).erase w).card) =
      ((N adj v).card-1)*(Nc adj c v a).card := by
    calc
      _ = ∑ w ∈ N adj v, ∑ z ∈ Nc adj c v a, (if z ≠ w then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro w _
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
        congr 1
        ext z
        simp [and_comm]
      _ = ∑ z ∈ Nc adj c v a, ∑ w ∈ N adj v, (if z ≠ w then 1 else 0) := Finset.sum_comm
      _ = ∑ _z ∈ Nc adj c v a, ((N adj v).card-1) := by
        apply Finset.sum_congr rfl
        intro z hz
        have hmem : z ∈ N adj v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2.1⟩
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
        rw [← Finset.card_erase_of_mem hmem]
        apply congrArg Finset.card
        ext w
        simp [ne_comm,and_comm]
      _ = _ := by simp [Nat.mul_comm]
  rw [good_count, ←bad, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w hw
  rw [←bad_count adj c sym v w a hw]
  exact Finset.card_filter_add_card_filter_not _

end PEqualNP.Outside.L_lib_16328_aux

namespace PEqualNP.Outside.L_lib_16328_aux

theorem sum_choices {ι : Type} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (x y : Nat) :
    (∑ i ∈ s, if p i then x else y) =
    (s.filter p).card * x + (s.card - (s.filter p).card) * y := by
  rw [Finset.sum_ite]
  have partition := Finset.card_filter_add_card_filter_not (s:=s) p
  have complement : (s.filter (fun i => ¬p i)).card = s.card - (s.filter p).card := by omega
  simp [complement]

theorem other_three (k b : Nat)
    (h : b + (2*k-1)*k = k*(2*k*(k-1)) + (2*k-k)*(k*k)) :
    b = k*(k-1)*(3*k-1) := by
  by_cases zero : k=0
  · subst k
    simpa using h
  · have one : 1 ≤ k := by omega
    have two : 1 ≤ 2*k := by omega
    have three : 1 ≤ 3*k := by omega
    have sub : k ≤ 2*k := by omega
    zify [one,two,three,sub] at h ⊢
    nlinarith only [h]

theorem sign_gap (k : Nat) :
    (k * (k - 1) * (3 * k - 1) < 2 * k * k * k ↔ (1 ≤ k ∧ k ≤ 3)) ∧
    (4 ≤ k → 2 * k * k * k < k * (k - 1) * (3 * k - 1)) := by
  by_cases four : 4 ≤ k
  · have one : 1 ≤ k := by omega
    have three : 1 ≤ 3*k := by omega
    have h : (4 : ℤ) ≤ k := by exact_mod_cast four
    have gap : 2*k*k*k < k*(k-1)*(3*k-1) := by
      zify [one,three]
      have h₁ : 0 ≤ (k : ℤ)*((k : ℤ)-4) := mul_nonneg (by omega) (by omega)
      have h₂ : 0 ≤ (k : ℤ)*((k : ℤ)*((k : ℤ)-4)) := mul_nonneg (by omega) h₁
      nlinarith only [h,h₂]
    exact ⟨⟨fun z => by omega,fun z => by omega⟩,fun _ => gap⟩
  · interval_cases k <;> decide

end PEqualNP.Outside.L_lib_16328_aux

namespace PEqualNP.Outside.L_lib_16328_aux
variable {n k : Nat}

theorem neighborCount (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3)
    (proper : ∀ v w, adj v w = true → c v ≠ c w)
    (equit : ∀ (v : Fin n) (a : ZMod 3), a ≠ c v → (Nc adj c v a).card = k)
    (v : Fin n) (a : ZMod 3) : (Nc adj c v a).card = if a = c v then 0 else k := by
  by_cases h : a = c v
  · subst a
    have empty : Nc adj c v (c v) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨edge,eq⟩ := (Finset.mem_filter.mp hw).2
      exact proper v w edge eq.symm
    simp [empty]
  · simp [h,equit v a h]

theorem degreeCount (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3)
    (proper : ∀ v w, adj v w = true → c v ≠ c w)
    (equit : ∀ (v : Fin n) (a : ZMod 3), a ≠ c v → (Nc adj c v a).card = k)
    (v : Fin n) : (N adj v).card = 2*k := by
  classical
  have shifts : ∀ a b : ZMod 3, b ≠ a → b = a+1 ∨ b = a+2 := by decide +kernel
  have distinct : ∀ a : ZMod 3, a+1 ≠ a ∧ a+2 ≠ a ∧ a+1 ≠ a+2 := by decide +kernel
  have partition : N adj v = Nc adj c v (c v+1) ∪ Nc adj c v (c v+2) := by
    ext w
    simp only [N,Nc,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro hw
      rcases shifts (c v) (c w) (proper v w hw).symm with h | h
      · exact Or.inl ⟨hw,h⟩
      · exact Or.inr ⟨hw,h⟩
    · rintro (⟨hw,_⟩ | ⟨hw,_⟩) <;> exact hw
  have disjoint : Disjoint (Nc adj c v (c v+1)) (Nc adj c v (c v+2)) := by
    apply Finset.disjoint_left.mpr
    intro w h₁ h₂
    exact (distinct (c v)).2.2 (((Finset.mem_filter.mp h₁).2.2).symm.trans (Finset.mem_filter.mp h₂).2.2)
  rw [partition,Finset.card_union_of_disjoint disjoint,equit v _ (distinct (c v)).1,
    equit v _ (distinct (c v)).2.1]
  omega

private theorem twoFibers (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3)
    (v : Fin n) (a : ZMod 3) :
    nb2 adj c v a = ∑ w ∈ N adj v, ((Nc adj c w a).erase v).card := by
  classical
  have erased (w : Fin n) : (Nc adj c w a).erase v = (Nc adj c w a).filter (fun z => z ≠ v) := by
    ext z
    simp [and_comm]
  simp_rw [erased]
  simp only [nb2,N,Nc,Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  by_cases edge : adj v w = true
  · simp only [edge,true_and,ite_true]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : z = v <;> simp [h,and_assoc,and_comm,and_left_comm]
  · simp [edge]

theorem twoStep (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3)
    (sym : ∀ v w, adj v w = adj w v)
    (proper : ∀ v w, adj v w = true → c v ≠ c w)
    (equit : ∀ (v : Fin n) (a : ZMod 3), a ≠ c v → (Nc adj c v a).card = k)
    (v : Fin n) (a : ZMod 3) :
    nb2 adj c v a = if a = c v then 2*k*(k-1) else k*k := by
  classical
  rw [twoFibers]
  by_cases h : a = c v
  · subst a
    rw [if_pos rfl]
    calc
      _ = ∑ _w ∈ N adj v, (k-1) := by
        apply Finset.sum_congr rfl
        intro w hw
        have edge := (Finset.mem_filter.mp hw).2
        have mem : v ∈ Nc adj c w (c v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (sym w v).trans edge, rfl⟩
        rw [Finset.card_erase_of_mem mem, equit w (c v) (proper v w edge)]
      _ = _ := by simp [degreeCount adj c proper equit v]
  · rw [if_neg h]
    have plus : ((N adj v).filter (fun w => c w = a)).card = k := by
      simpa [N,Nc,Finset.filter_filter,and_comm] using equit v a h
    have complement : ((N adj v).filter (fun w => c w ≠ a)).card = k := by
      have count := Finset.card_filter_add_card_filter_not (s := N adj v) (fun w => c w = a)
      rw [plus,degreeCount adj c proper equit v] at count
      change k + ((N adj v).filter (fun w => c w ≠ a)).card = 2*k at count
      omega
    calc
      _ = ∑ w ∈ N adj v, (if c w ≠ a then k else 0) := by
        apply Finset.sum_congr rfl
        intro w _
        have absent : v ∉ Nc adj c w a := by
          intro hv
          exact h (Finset.mem_filter.mp hv).2.2.symm
        rw [Finset.erase_eq_of_notMem absent,neighborCount adj c proper equit]
        by_cases eq : c w = a
        · simp [eq]
        · simp [eq, Ne.symm eq]
      _ = _ := by rw [← Finset.sum_filter]; simp [complement]

end PEqualNP.Outside.L_lib_16328_aux

namespace PEqualNP.Outside.L_lib_16328_aux

theorem threeStep {n k : Nat} (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3)
    (sym : ∀ v w, adj v w = adj w v) (proper : ∀ v w, adj v w = true → c v ≠ c w)
    (reg : ∀ (v : Fin n) (a : ZMod 3), a ≠ c v →
      (Finset.univ.filter (fun w : Fin n => adj v w = true ∧ c w = a)).card = k)
    (v : Fin n) (a : ZMod 3) :
    nb3 adj c v a = if a = c v then 2*k*k*k else k*(k-1)*(3*k-1) := by
  classical
  have sets : (N adj v).filter (fun w => c w = a) = Nc adj c v a := by
    ext w
    simp [N,Nc]
  have total : (∑ w ∈ N adj v, nb2 adj c w a) =
      (Nc adj c v a).card*(2*k*(k-1)) + ((N adj v).card-(Nc adj c v a).card)*(k*k) := by
    calc
      _ = ∑ w ∈ N adj v, (if c w = a then 2*k*(k-1) else k*k) := by
        apply Finset.sum_congr rfl
        intro w _
        rw [twoStep adj c sym proper reg w a]
        by_cases h : a = c w
        · simp [h]
        · simp [h,Ne.symm h]
      _ = _ := by rw [sum_choices,sets]
  have h := walk_count adj c sym v a
  rw [total] at h
  simp only [degreeCount adj c proper reg,neighborCount adj c proper reg] at h
  by_cases same : a = c v
  · simp [same] at h ⊢
    nlinarith only [h]
  · simp only [same,ite_false] at h ⊢
    exact other_three k _ h

end PEqualNP.Outside.L_lib_16328_aux

theorem PEqualNP.Outside.L_lib_16328 : (∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3),
  (∀ v w : Fin n, adj v w = adj w v) →
  (∀ v w : Fin n, adj v w = true → c v ≠ c w) →
  (∀ (v : Fin n) (a : ZMod 3), a ≠ c v →
    (Finset.univ.filter (fun w : Fin n => adj v w = true ∧ c w = a)).card = k) →
  let nb2 : Fin n → ZMod 3 → ℕ := fun v a =>
    (Finset.univ.filter (fun p : Fin n × Fin n =>
      adj v p.1 = true ∧ adj p.1 p.2 = true ∧ p.2 ≠ v ∧ c p.2 = a)).card;
  let nb3 : Fin n → ZMod 3 → ℕ := fun v a =>
    (Finset.univ.filter (fun t : Fin n × Fin n × Fin n =>
      adj v t.1 = true ∧ adj t.1 t.2.1 = true ∧ t.2.1 ≠ v ∧
      adj t.2.1 t.2.2 = true ∧ t.2.2 ≠ t.1 ∧ c t.2.2 = a)).card;
  ∀ v : Fin n,
    nb2 v (c v) = 2 * k * (k - 1) ∧
    nb2 v (c v + 1) = k * k ∧
    nb2 v (c v + 2) = k * k ∧
    nb3 v (c v) = 2 * k * k * k ∧
    nb3 v (c v + 1) = k * (k - 1) * (3 * k - 1) ∧
    nb3 v (c v + 2) = k * (k - 1) * (3 * k - 1)) ∧
(∀ k : ℕ,
  (k * (k - 1) * (3 * k - 1) < 2 * k * k * k ↔ (1 ≤ k ∧ k ≤ 3)) ∧
  (4 ≤ k → 2 * k * k * k < k * (k - 1) * (3 * k - 1))) := by
  refine ⟨?_,PEqualNP.Outside.L_lib_16328_aux.sign_gap⟩
  intro n k adj c sym proper reg
  dsimp only
  intro v
  have shifts : ∀ x : ZMod 3, x+1 ≠ x ∧ x+2 ≠ x := by decide +kernel
  have h1 := (shifts (c v)).1
  have h2 := (shifts (c v)).2
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [PEqualNP.Outside.L_lib_16328_aux.nb2] using PEqualNP.Outside.L_lib_16328_aux.twoStep adj c sym proper reg v (c v)
  · simpa [PEqualNP.Outside.L_lib_16328_aux.nb2,h1] using PEqualNP.Outside.L_lib_16328_aux.twoStep adj c sym proper reg v (c v+1)
  · simpa [PEqualNP.Outside.L_lib_16328_aux.nb2,h2] using PEqualNP.Outside.L_lib_16328_aux.twoStep adj c sym proper reg v (c v+2)
  · simpa [PEqualNP.Outside.L_lib_16328_aux.nb3] using PEqualNP.Outside.L_lib_16328_aux.threeStep adj c sym proper reg v (c v)
  · simpa [PEqualNP.Outside.L_lib_16328_aux.nb3,h1] using PEqualNP.Outside.L_lib_16328_aux.threeStep adj c sym proper reg v (c v+1)
  · simpa [PEqualNP.Outside.L_lib_16328_aux.nb3,h2] using PEqualNP.Outside.L_lib_16328_aux.threeStep adj c sym proper reg v (c v+2)
