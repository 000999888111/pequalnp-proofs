import PEqualNP.Defs

open scoped BigOperators Polynomial

namespace PEqualNP.Outside.L_meta_61239_aux

open Polynomial

abbrev Poly := ℚ[X]

def Major (p q : Poly) : Prop := ∀ j, |p.coeff j| ≤ q.coeff j

theorem majAdd {p q r s : Poly} (h : Major p q) (g : Major r s) : Major (p+r) (q+s) := by
  intro j
  simp only [coeff_add]
  exact (abs_add_le ..).trans (add_le_add (h j) (g j))

theorem majMul {p q r s : Poly} (h : Major p q) (g : Major r s) : Major (p*r) (q*s) := by
  intro j
  simp only [coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _=>?_ )
  rw [abs_mul]
  exact mul_le_mul (h u.1) (g u.2) (abs_nonneg _) ((abs_nonneg _).trans (h u.1))

theorem majC {a b : ℚ} (h : |a|≤b) : Major (C a) (C b) := by
  intro j; cases j <;> simp [h]

theorem majX : Major (X : Poly) X := by
  intro j
  by_cases h : 1=j <;> simp [coeff_X,h]

theorem majOne : Major (1 : Poly) 1 := by simpa using majC (a:=1) (b:=1) (by norm_num)

theorem majZero : Major (0 : Poly) 0 := by intro j; simp

theorem majProd {A : Type} (s : Finset A) (p q : A→Poly)
    (h : ∀ a∈s, Major (p a) (q a)) : Major (∏ a∈s,p a) (∏ a∈s,q a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using majOne
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha]
    exact majMul (h a (Finset.mem_insert_self _ _)) (ih fun b hb=>h b (Finset.mem_insert_of_mem hb))

theorem majSum {A : Type} (s : Finset A) (p q : A→Poly)
    (h : ∀ a∈s, Major (p a) (q a)) : Major (∑ a∈s,p a) (∑ a∈s,q a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using majZero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact majAdd (h a (Finset.mem_insert_self _ _)) (ih fun b hb=>h b (Finset.mem_insert_of_mem hb))

theorem majLinear (a b : ℚ) (h : |a| ≤ b) :
    Major (1+C a*X) (1+C b*X : Poly) := majAdd majOne (majMul (majC h) majX)

theorem majDegree {p q : Poly} (h : Major p q) : p.natDegree≤q.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have z := h j
  rw [coeff_eq_zero_of_natDegree_lt hj] at z
  exact abs_nonpos_iff.mp z

theorem evalLimit {p q : Poly} {r : ℚ} (h : Major p q) (hr : 0≤r) (d : Nat) (hd : q.natDegree<d) :
    ∑ j ∈ Finset.range d, |p.coeff j| * r^j ≤ q.eval r := by
  rw [eval_eq_sum_range' hd]
  exact Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (h j) (pow_nonneg hr _))

theorem polyExpand (p : Poly) (d : Nat) (h : p.natDegree<d) :
    (∑ j ∈ Finset.range d, C (p.coeff j)*X^j) = p := by
  ext i
  simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow, mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq']
  by_cases hi : i<d
  · simp [hi]
  · have h' : p.natDegree < i := by omega
    simp [hi,coeff_eq_zero_of_natDegree_lt h']

theorem linDegree (a : ℚ) : (1+C a*X : Poly).natDegree≤1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have z : j≠0 := by omega
  have o : j≠1 := by omega
  simp [coeff_one,coeff_C_mul,coeff_X,z,o,Ne.symm z,Ne.symm o]

def slope (c : Fin 3) : ℚ := if c=0 then 2 else -1

noncomputable def weight (c : Fin 3) : Poly := 1+C (slope c)*X

def Proper {A : Type} (G : SimpleGraph A) (z : A→Fin 3) : Prop :=
  ∀ i j,G.Adj i j→z i≠z j

noncomputable def polyScore {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A) : Poly := by
  classical
  exact ∑ z : A→Fin 3, if Proper G z then ∏ i : A, weight (z i) else 0

noncomputable def score {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A) (r : ℚ) : ℚ :=
  (polyScore G).eval r

theorem evalWeight (c : Fin 3) (r : ℚ) : (weight c).eval r=if c=0 then 1+2*r else 1-r := by
  by_cases h : c=0 <;> simp [weight,slope,h,sub_eq_add_neg]

theorem scoreFilter {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A) (r : ℚ)
    [d : DecidablePred (Proper G)] :
    score G r = ((Finset.univ : Finset (A→Fin 3)).filter (Proper G)).sum
      (fun z=>∏ i : A, if z i=0 then 1+2*r else 1-r) := by
  classical
  unfold score polyScore
  rw [Finset.sum_filter,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : Proper G z <;> simp [h,eval_prod,evalWeight]

def Pull {A B : Type} (e : A→B) (G : SimpleGraph B) : SimpleGraph A where
  Adj x y := G.Adj (e x) (e y)
  symm := ⟨fun _ _ h=>G.symm.symm _ _ h⟩
  loopless := ⟨fun _ h=>G.loopless.irrefl _ h⟩

theorem polyPull {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A≃B) (G : SimpleGraph B) :
    polyScore (Pull e G)=polyScore G := by
  classical
  unfold polyScore
  let c := Equiv.arrowCongr e (Equiv.refl (Fin 3))
  rw [← Equiv.sum_comp c (fun z=>if Proper G z then ∏ i : B, weight (z i) else 0)]
  apply Finset.sum_congr rfl
  intro z _
  have he (a : A) : c z (e a)=z a := by
    change z (e.symm (e a))=_
    rw [e.symm_apply_apply]
  have ok : Proper (Pull e G) z ↔ Proper G (c z) := by
    constructor
    · intro h i j hj
      obtain ⟨i,rfl⟩ := e.surjective i
      obtain ⟨j,rfl⟩ := e.surjective j
      rw [he,he]; exact h i j hj
    · intro h i j hj
      rw [← he i,← he j]
      exact h (e i) (e j) hj
  rw [← Equiv.prod_comp e (fun b=>weight (c z b))]
  simp_rw [he]
  by_cases h : Proper (Pull e G) z <;> simp [h,← ok]

def DisjointGraph {A B : Type} (G : SimpleGraph A) (H : SimpleGraph B) : SimpleGraph (A⊕B) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inr a, .inr b => H.Adj a b
    | _,_ => False
  symm := ⟨by rintro (a|a) (b|b) h; exacts [G.symm.symm _ _ h,h,h,H.symm.symm _ _ h]⟩
  loopless := ⟨by rintro (a|a) h; exacts [G.loopless.irrefl _ h,H.loopless.irrefl _ h]⟩

theorem polyDisjoint {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : SimpleGraph A) (H : SimpleGraph B) :
    polyScore (DisjointGraph G H)=polyScore G*polyScore H := by
  classical
  unfold polyScore
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow A B (Fin 3)).symm
    (fun z=>if Proper (DisjointGraph G H) z then ∏ i : A⊕B, weight (z i) else 0),
    Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  change (if Proper (DisjointGraph G H) (Sum.elim f g) then _ else 0)=_
  have e : Proper (DisjointGraph G H) (Sum.elim f g) ↔ Proper G f ∧ Proper H g := by
    constructor
    · intro h
      exact ⟨fun i j=>h (Sum.inl i) (Sum.inl j),fun i j=>h (Sum.inr i) (Sum.inr j)⟩
    · rintro ⟨h,k⟩ (i|i) (j|j) e
      · exact h _ _ e
      · exact e.elim
      · exact e.elim
      · exact k _ _ e
  rw [Fintype.prod_sum_type]
  by_cases h : Proper G f <;> by_cases k : Proper H g <;> simp [e,h,k]

def Cluster {A : Type} (G : SimpleGraph A) : Prop :=
  (∀ i j l, G.Adj i j → G.Adj j l → i ≠ l → G.Adj i l) ∧
    ∀ i, ∃ a b, ∀ j, G.Adj i j → j=a ∨ j=b

theorem clusterPull {A B : Type} (e : A≃B) (G : SimpleGraph B) (h : Cluster G) :
    Cluster (Pull e G) := by
  refine ⟨fun i j k ij jk ne=>h.1 _ _ _ ij jk (fun eq=>ne (e.injective eq)),fun i=>?_⟩
  obtain ⟨a,b,hab⟩ := h.2 (e i)
  refine ⟨e.symm a,e.symm b,fun j ij=>(hab (e j) ij).imp ?_ ?_⟩
  all_goals intro he; simpa using congrArg e.symm he

theorem clusterDisjoint {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B}
    (g : Cluster G) (h : Cluster H) : Cluster (DisjointGraph G H) := by
  constructor
  · rintro (i|i) (j|j) (l|l) ij jl ne
    all_goals first | exact ij.elim | exact jl.elim |
      exact g.1 _ _ _ ij jl (fun eq=>ne (congrArg Sum.inl eq)) |
      exact h.1 _ _ _ ij jl (fun eq=>ne (congrArg Sum.inr eq))
  · rintro (i|i)
    · obtain ⟨a,b,ab⟩ := g.2 i
      refine ⟨Sum.inl a,Sum.inl b,?_⟩
      rintro (j|j) hj
      · exact (ab _ hj).imp (congrArg Sum.inl) (congrArg Sum.inl)
      · exact hj.elim
    · obtain ⟨a,b,ab⟩ := h.2 i
      refine ⟨Sum.inr a,Sum.inr b,?_⟩
      rintro (j|j) hj
      · exact hj.elim
      · exact (ab _ hj).imp (congrArg Sum.inr) (congrArg Sum.inr)

theorem clusterDegree {n : Nat} {G : SimpleGraph (Fin n)} (h : Cluster G)
    (i : Fin n) (d : DecidablePred (G.Adj i)) :
    ((Finset.univ : Finset (Fin n)).filter (G.Adj i)).card≤2 := by
  classical
  obtain ⟨a,b,ab⟩ := h.2 i
  refine (Finset.card_le_card (t:={a,b}) fun j hj=>?_).trans Finset.card_le_two
  simpa only [Finset.mem_insert,Finset.mem_singleton] using ab j (Finset.mem_filter.mp hj).2

def K (A : Type) : SimpleGraph A where
  Adj i j := i≠j
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨fun _ h=>h rfl⟩

theorem cluster2 : Cluster (K (Fin 2)) := by
  refine ⟨fun _ _ _ _ _ h=>h,fun _=>⟨0,1,fun j _=>?_⟩⟩
  fin_cases j <;> decide

theorem cluster3 : Cluster (K (Fin 3)) := by
  refine ⟨fun _ _ _ _ _ h=>h,?_⟩
  intro i
  fin_cases i
  · exact ⟨1,2,by intro j; fin_cases j <;> unfold K <;> decide⟩
  · exact ⟨0,2,by intro j; fin_cases j <;> unfold K <;> decide⟩
  · exact ⟨0,1,by intro j; fin_cases j <;> unfold K <;> decide⟩

theorem sumWeight : (∑ c : Fin 3, weight c)=C (3:ℚ) := by
  apply Polynomial.funext
  intro r
  rw [Fin.sum_univ_three]
  norm_num [weight,slope]
  ring

theorem polyEmpty {A : Type} [Fintype A] [DecidableEq A] :
    polyScore (⊥ : SimpleGraph A) = C ((3:ℚ)^Fintype.card A) := by
  classical
  have h (z : A→Fin 3) : Proper (⊥ : SimpleGraph A) z := fun _ _ f=>f.elim
  simp only [polyScore, h, ite_true]
  rw [← Fintype.prod_sum (fun (_ : A) (c : Fin 3)=>weight c)]
  simp [sumWeight,map_pow]

noncomputable def E : Poly := C (2/3:ℚ)*(1-X^2)

noncomputable def T : Poly := C (2/9:ℚ)*(1-C 3*X^2+C 2*X^3)

theorem twoProper (z : Fin 2→Fin 3) :
    Proper (K (Fin 2)) z ↔ z 0≠z 1 := by
  constructor
  · intro h
    exact h 0 1 (by unfold K; decide)
  · intro h i j e
    change i≠j at e
    fin_cases i <;> fin_cases j
    · exact (e rfl).elim
    · exact h
    · exact h.symm
    · exact (e rfl).elim

theorem polyTwo : polyScore (K (Fin 2)) = C ((3:ℚ)^2)*E := by
  classical
  unfold polyScore
  simp only [twoProper,Fin.prod_univ_two]
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 3)).symm
    (fun (z : Fin 2→Fin 3)=>if z 0≠z 1 then weight (z 0)*weight (z 1) else 0),Fintype.sum_prod_type]
  change (∑ a : Fin 3, ∑ b : Fin 3, if a≠b then weight a*weight b else 0)=_
  simp only [Fin.sum_univ_three]
  apply Polynomial.funext
  intro r
  norm_num [weight,slope,E,eval_sub]
  ring

theorem threeProper (z : Fin 3→Fin 3) :
    Proper (K (Fin 3)) z ↔ Function.Injective z := by
  constructor
  · intro h i j e
    by_contra n
    exact h i j n e
  · intro h i j n e
    exact n (h e)

theorem polyThree : polyScore (K (Fin 3)) = C ((3:ℚ)^3)*T := by
  classical
  unfold polyScore
  rw [← Finset.sum_filter]
  have q : ∑ z ∈ (Finset.univ : Finset (Fin 3→Fin 3)).filter (Proper (K (Fin 3))),
      ∏ i, weight (z i) = ∑ e : Equiv.Perm (Fin 3), ∏ i, weight (e i) := by
    symm
    apply Finset.sum_bij (s:=(Finset.univ : Finset (Equiv.Perm (Fin 3))))
      (t:=Finset.univ.filter (Proper (K (Fin 3)))) (fun e _ => (e : Fin 3→Fin 3))
    · intro e _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(threeProper _).mpr e.injective⟩
    · intro a _ b _ eq
      exact Equiv.ext (congrFun eq)
    · intro z hz
      have h := (threeProper z).mp (Finset.mem_filter.mp hz).2
      exact ⟨Equiv.ofBijective z ⟨h,Finite.surjective_of_injective h⟩,Finset.mem_univ _,rfl⟩
    · intros
      rfl
  rw [q]
  simp_rw [Equiv.prod_comp]
  rw [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,Nat.card_perm,Nat.card_fin]
  rw [Fin.prod_univ_three]
  apply Polynomial.funext
  intro r
  norm_num [T,weight,slope,eval_sub,Nat.factorial, nsmul_eq_mul]
  ring

theorem clusterEmpty {n : Nat} : Cluster (⊥ : SimpleGraph (Fin n)) :=
  ⟨fun _ _ _ a=>a.elim,fun i=>⟨i,i,fun _ a=>a.elim⟩⟩

theorem clusterExtend {u v w : Nat} (e : w=u+v) {G : SimpleGraph (Fin u)} {H : SimpleGraph (Fin v)}
    (hg : Cluster G) (hh : Cluster H) :
    ∃ J : SimpleGraph (Fin w), Cluster J ∧ polyScore J=polyScore G*polyScore H := by
  subst w
  let e := (finSumFinEquiv : Fin u⊕Fin v≃Fin (u+v)).symm
  exact ⟨Pull e (DisjointGraph G H),clusterPull e _ (clusterDisjoint hg hh),
    (polyPull e _).trans (polyDisjoint G H)⟩

theorem blocks (a b c : Nat) :
    ∃ G : SimpleGraph (Fin (2*a+3*b+c)), Cluster G ∧
      polyScore G=C ((3:ℚ)^(2*a+3*b+c))*E^a*T^b := by
  induction a with
  | zero =>
    induction b with
    | zero =>
      refine ⟨⊥,clusterEmpty,?_⟩
      simp [polyEmpty]
    | succ b ih =>
      obtain ⟨G,hg,h⟩ := ih
      obtain ⟨J,hj,j⟩ := clusterExtend
        (show 2*0+3*(b+1)+c=(2*0+3*b+c)+3 from by omega) hg cluster3
      refine ⟨J,hj,?_⟩
      rw [j,h,polyThree,show 2*0+3*(b+1)+c=(2*0+3*b+c)+3 from by omega]
      simp only [pow_add,map_mul,pow_succ,mul_zero,zero_add,pow_zero,map_one]
      ring
  | succ a ih =>
    obtain ⟨G,hg,h⟩ := ih
    obtain ⟨J,hj,j⟩ := clusterExtend
      (show 2*(a+1)+3*b+c=(2*a+3*b+c)+2 from by omega) hg cluster2
    refine ⟨J,hj,?_⟩
    rw [j,h,polyTwo,show 2*(a+1)+3*b+c=(2*a+3*b+c)+2 from by omega]
    simp only [pow_add,map_mul,pow_succ,pow_zero,map_one,mul_one,one_mul]
    ring

abbrev tau : ℚ := -(1:ℚ)/2

noncomputable def evalL (r : ℚ) : Poly →ₗ[ℚ] ℚ where
  toFun := eval r
  map_add' p q := eval_add
  map_smul' c p := by simp [smul_eq_C_mul]

noncomputable def err {k : Nat} (m : Nat) (w : Fin k→ℚ) : Poly→ₗ[ℚ] ℚ :=
  (∑ i, w i • evalL (tau^(m+i.val))) - evalL 0

theorem errApply {k : Nat} (m : Nat) (w : Fin k→ℚ) (p : Poly) :
    err m w p = (∑ i,w i*p.eval (tau^(m+i.val))) - p.eval 0 := by
  unfold err
  simp [evalL, LinearMap.sum_apply]

theorem mapC (L : Poly→ₗ[ℚ] ℚ) (c : ℚ) (p : Poly) : L (C c*p)=c*L p := by
  rw [← smul_eq_C_mul,map_smul]
  rfl

def Ok {n k : Nat} (m : Nat) (w : Fin k→ℚ) (G : SimpleGraph (Fin n)) : Prop :=
  2*|err m w (polyScore G)| < 1

theorem checkBlocks {n k : Nat} (m : Nat) (w : Fin k→ℚ)
    (ok : ∀ G : SimpleGraph (Fin n), Cluster G→Ok m w G)
    (a b : Nat) (h : 2*a+3*b≤n) :
    |err m w (E^a*T^b)| < (2*(3:ℚ)^n)⁻¹ := by
  obtain ⟨G,hG,e⟩ := blocks a b (n-(2*a+3*b))
  have eq : 2*a+3*b+(n-(2*a+3*b))=n := by omega
  let e' := finCongr eq.symm
  let J := Pull e' G
  have hJ : polyScore J = C ((3:ℚ)^n)*E^a*T^b := by
    calc
      polyScore J = _ := (polyPull e' G).trans e
      _ = _ := by rw [eq]
  have z := ok J (clusterPull e' G hG)
  unfold Ok at z
  rw [hJ, mul_assoc, mapC,abs_mul,abs_of_pos (pow_pos (by decide : (0:ℚ)<3) _),← mul_assoc] at z
  rw [← one_div]
  apply (lt_div_iff₀ (by positivity : 0<2*(3:ℚ)^n)).mpr
  rw [mul_comm]
  exact z

theorem xTwo : (X:Poly)^2 = 1-C (3/2:ℚ)*E := by
  apply Polynomial.funext
  intro r
  simp [E,eval_sub]
  ring

theorem xThree : (X:Poly)^3 = 1+C (9/4:ℚ)*T-C (9/4:ℚ)*E := by
  apply Polynomial.funext
  intro r
  simp [E,T,eval_sub]
  ring

theorem absDiff (a b : ℚ) : |a-b| ≤ |a|+|b| := by
  simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)

set_option maxHeartbeats 600000 in
theorem monomialLimit (L : Poly→ₗ[ℚ] ℚ) (δ : ℚ) (hd : 0<δ) (n : Nat)
    (good : ∀ a b,2*a+3*b≤n → |L (E^a*T^b)|<δ)
    (d a b : Nat) (h₁ : d≠1) (le : d+2*a+3*b≤n) :
    |L (X^d*E^a*T^b)| < (2:ℚ)^d*δ := by
  induction d using Nat.strong_induction_on generalizing a b with
  | ind d ih =>
    by_cases hz : d=0
    · subst d
      simpa using good a b (by omega)
    by_cases ht : d=3
    · subst d
      have u := good a b (by omega)
      have v := good a (b+1) (by omega)
      have w := good (a+1) b (by omega)
      have e : X^3*E^a*T^b = E^a*T^b + C (9/4:ℚ)*(E^a*T^(b+1)) -
          C (9/4:ℚ)*(E^(a+1)*T^b) := by
        rw [xThree]
        simp only [pow_succ]
        ring
      rw [e,map_sub,map_add,mapC,mapC]
      let a₀ := L (E^a*T^b)
      let a₁ := (9/4:ℚ)*L (E^a*T^(b+1))
      let a₂ := (9/4:ℚ)*L (E^(a+1)*T^b)
      have h : |a₀+a₁-a₂| ≤ |a₀|+|a₁|+|a₂| :=
        (absDiff _ _).trans (add_le_add (abs_add_le a₀ a₁) le_rfl)
      apply h.trans_lt
      dsimp only [a₀,a₁,a₂]
      rw [abs_mul,abs_mul]
      norm_num
      linarith
    let e := d-2
    have de : d=e+2 := by dsimp [e]; omega
    have h₀ : e≠1 := by omega
    have p := ih e (by omega) a b h₀ (by omega)
    have q := ih e (by omega) (a+1) b h₀ (by omega)
    have h : X^d*E^a*T^b = X^e*E^a*T^b-C (3/2:ℚ)*(X^e*E^(a+1)*T^b) := by
      rw [de,pow_add,xTwo,pow_succ]
      ring
    rw [h,map_sub,mapC]
    refine (absDiff _ _).trans_lt ?_
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℚ)≤3/2),
      show (2:ℚ)^d=(2:ℚ)^e*4 from by rw [de,pow_add]; norm_num]
    have nonneg : 0≤(2:ℚ)^e * δ := by positivity
    calc
      _ < (2:ℚ)^e*δ+(3/2)*((2:ℚ)^e*δ) := add_lt_add p (mul_lt_mul_of_pos_left q (by norm_num))
      _ = (5/2)*((2:ℚ)^e*δ) := by ring
      _ ≤ 4*((2:ℚ)^e*δ) := mul_le_mul_of_nonneg_right (by norm_num) nonneg
      _ = _ := by ring

theorem productLinearDegree {A : Type} (s : Finset A) (a : A→ℚ) :
    (∏ i ∈ s,(1+C (a i)*X : Poly)).natDegree ≤ s.card := by
  apply (natDegree_prod_le ..).trans
  simpa using (Finset.sum_le_sum (s:=s) (fun i _=>linDegree (a i)))

theorem linCoeffs {A : Type} (s : Finset A) (a : A→ℚ) :
    let p : Poly := ∏ i∈s,(1+C (a i)*X)
    p.coeff 0=1 ∧ p.coeff 1=∑ i∈s,a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.sum_empty,coeff_one,zero_ne_one,one_ne_zero,ite_true,
      ite_false,and_self]
  | insert i s hi ih =>
    dsimp only at ih ⊢
    rw [Finset.prod_insert hi,Finset.sum_insert hi,mul_coeff_zero,mul_coeff_one,ih.1,ih.2]
    simp only [coeff_add,coeff_one,coeff_C_mul_X,zero_ne_one,one_ne_zero,ite_true,ite_false,add_zero,
      zero_add,mul_one,one_mul,and_true,true_and]
    exact add_comm ..

noncomputable def Van (m k : Nat) : Poly :=
  (∏ i : Fin k, (1+C (-((-2:ℚ)^(m+i.val)))*X)) *
    (1+C (∑ i : Fin k, (-2:ℚ)^(m+i.val))*X)

noncomputable def VanMaj (m k : Nat) : Poly :=
  (∏ i : Fin k, (1+C ((2:ℚ)^(m+i.val))*X)) *
    (1+C |∑ i : Fin k, (-2:ℚ)^(m+i.val)| * X)

theorem vanish (m k : Nat) (i : Fin k) : (Van m k).eval (tau^(m+i.val))=0 := by
  unfold Van
  rw [eval_mul,eval_prod]
  have z : (1+C (-((-2:ℚ)^(m+i.val)))*X : Poly).eval (tau^(m+i.val)) = 0 := by
    simp only [eval_add,eval_one,eval_mul,eval_C,eval_X,neg_mul,← mul_pow]
    norm_num
  exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) z) _

theorem vanCoeffs (m k : Nat) : (Van m k).coeff 0=1 ∧ (Van m k).coeff 1=0 := by
  have e := linCoeffs (Finset.univ : Finset (Fin k)) (fun i=>-((-2:ℚ)^(m+i.val)))
  constructor
  · rw [Van,mul_coeff_zero,e.1]
    simp only [coeff_add,coeff_one,coeff_C_mul_X,zero_ne_one,ite_true,ite_false,add_zero,one_mul]
  · rw [Van,mul_coeff_one,e.1,e.2]
    simp only [coeff_add,coeff_one,coeff_C_mul_X,zero_ne_one,one_ne_zero,ite_true,ite_false,add_zero,
      zero_add,mul_one,one_mul,Finset.sum_neg_distrib,add_neg_cancel]

theorem vanMajor (m k : Nat) : Major (Van m k) (VanMaj m k) := by
  unfold Van VanMaj
  refine majMul (majProd _ _ _ (fun i _=>majLinear _ _ ?_)) (majLinear _ _ le_rfl)
  simp [abs_pow]

theorem vanDegree (m k : Nat) : (VanMaj m k).natDegree ≤ k+1 := by
  unfold VanMaj
  exact natDegree_mul_le.trans (add_le_add
    ((productLinearDegree _ _).trans_eq (by simp)) (linDegree _))

def indices (k : Nat) : Nat := ∑ d ∈ Finset.range (k-1), (d+2)

def exponent (m k : Nat) : Nat := (k+1)*m + indices k

theorem indicesFormula (k : Nat) (h : 1≤k) : indices k=(k-1)*(k+2)/2 := by
  obtain ⟨j,rfl⟩ : ∃ j,k=j+1 := ⟨k-1,by omega⟩
  have jk : j+1-1=j := by omega
  have eq := Finset.sum_range_id_mul_two j
  have aux : indices (j+1)*2 = (j+1-1)*(j+1+2) := by
    unfold indices
    rw [jk]
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    obtain rfl|a' := Nat.eq_zero_or_pos j
    · simp
    · have hsub : j-1+1=j := by omega
      nlinarith
  omega

theorem sumIndex (m k : Nat) (h : 1≤k) :
    (∑ i : Fin k, (m+i.val)) + (m+k-1) = exponent m k := by
  obtain ⟨j,rfl⟩ : ∃ j,k=j+1 := ⟨k-1,by omega⟩
  unfold exponent indices
  rw [Fin.sum_univ_eq_sum_range (fun i=>m+i),Finset.sum_range_succ]
  have hsub : j+1-1=j := by omega
  rw [hsub]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have em : m+(j+1)-1=m+j := by omega
  rw [em]
  have hl : (∑ i∈Finset.range j,(m+i)) = j*m + ∑ i∈Finset.range j,i := by
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    rfl
  rw [hl]
  simp only [Nat.cast_id]
  ring

theorem sumPow (m k : Nat) : (∑ i ∈ Finset.range k, (2:ℚ)^(m+i)) ≤ (2:ℚ)^(m+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,← add_assoc,pow_succ]
    linarith

theorem vanBound (m k : Nat) (hk : 1≤k) :
    (VanMaj m k).eval 2 ≤ 5*(3:ℚ)^k*(2:ℚ)^exponent m k := by
  unfold VanMaj
  simp only [eval_mul,eval_prod,eval_add,eval_one,eval_C,eval_X]
  let a := fun i : Fin k=>(2:ℚ)^(m+i.val)
  have base (i : Fin k) : 1≤a i := one_le_pow₀ (show (1:ℚ)≤2 from by decide)
  have f : (∏ i : Fin k, (1+a i*2)) ≤ ∏ i : Fin k, (3*a i) := by
    apply Finset.prod_le_prod₀
    · intro i _; have h:=base i; linarith
    · intro i _; have h:=base i; linarith
  have z : |∑ i : Fin k, (-2:ℚ)^(m+i.val)| ≤ (2:ℚ)^(m+k) :=
    (Finset.abs_sum_le_sum_abs (fun i : Fin k=>(-2:ℚ)^(m+i.val)) Finset.univ).trans (by
      simp only [abs_pow,show |(-2:ℚ)|=2 from by decide]
      rw [Fin.sum_univ_eq_sum_range (fun i=>(2:ℚ)^(m+i))]
      exact sumPow m k)
  let m' := (2:ℚ)^(m+k-1)
  have mp : 1≤m' := one_le_pow₀ (show (1:ℚ)≤2 from by decide)
  have em : (2:ℚ)^(m+k)=m'*2 := by
    rw [show m+k=(m+k-1)+1 from by omega,pow_succ]
  have q : 1+|∑ i : Fin k,(-2:ℚ)^(m+i.val)| * 2 ≤ 5*m' := by
    rw [em] at z
    linarith
  calc
    _ ≤ (∏ i : Fin k, (3*a i))*(5*m') := by
      exact mul_le_mul f q (by positivity) (Finset.prod_nonneg (fun _ _=>by positivity))
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      dsimp only [a,m']
      rw [Finset.prod_pow_eq_pow_sum]
      rw [show exponent m k=(∑ i : Fin k, (m+i.val))+(m+k-1) from (sumIndex m k hk).symm,pow_add]
      ring

theorem lower {n k : Nat} {m : Nat} (hk : 1≤k) (kn : k<n) (w : Fin k→ℚ)
    (ok : ∀ G : SimpleGraph (Fin n), Cluster G→Ok m w G) :
    2*3^n < 5*3^k*2^exponent m k := by
  let L := err m w
  let P := Van m k
  let δ := (2*(3:ℚ)^n)⁻¹
  have δpos : 0<δ := by positivity
  have qc := vanCoeffs m k
  have major := vanMajor m k
  have qdeg : (VanMaj m k).natDegree < k+2 := (vanDegree m k).trans_lt (by omega)
  have pd : P.natDegree < k+2 := (majDegree major).trans_lt qdeg
  have eval₀ : P.eval 0=1 := (coeff_zero_eq_eval_zero P).symm.trans qc.1
  have errEq : L P = -1 := by
    unfold L
    rw [errApply,eval₀]
    simp [P,vanish]
  have mono (j : Nat) (hj : j < k+2) (notOne : j≠1) : |L (X^j)| < (2:ℚ)^j*δ := by
    simpa using monomialLimit L δ δpos n (checkBlocks m w ok) j 0 0 notOne (by omega)
  have repr : L P = ∑ j ∈ Finset.range (k+2), (P.coeff j*L (X^j)) := by
    have eq (j : Nat) : P.coeff j * L (X^j) = L (C (P.coeff j)*X^j) := (mapC L _ _).symm
    simp_rw [eq]
    rw [← map_sum,polyExpand P _ pd]
  have strict :
      (∑ j ∈ Finset.range (k+2), |P.coeff j*L (X^j)|) <
        ∑ j ∈ Finset.range (k+2), (|P.coeff j| * (2:ℚ)^j*δ) := by
    apply Finset.sum_lt_sum
    · intro j hj
      rw [abs_mul,mul_assoc]
      by_cases h : j=1
      · subst j
        have z : P.coeff 1=0 := qc.2
        simp [z]
      · exact mul_le_mul_of_nonneg_left (mono j (Finset.mem_range.mp hj) h).le (abs_nonneg _)
    · refine ⟨0,Finset.mem_range.mpr (by omega),?_⟩
      have e : P.coeff 0=1 := qc.1
      rw [e,one_mul,abs_one,one_mul]
      exact mono 0 (by omega) (by decide)
  have le : (∑ j ∈ Finset.range (k+2), |P.coeff j| * (2:ℚ)^j) ≤ 5*(3:ℚ)^k*(2:ℚ)^exponent m k :=
    (evalLimit major (by decide) _ qdeg).trans (vanBound m k hk)
  have z : (1:ℚ) < (5*(3:ℚ)^k*(2:ℚ)^exponent m k)*δ := calc
    1 = |L P| := by rw [errEq]; norm_num
    _ ≤ _ := by rw [repr]; exact Finset.abs_sum_le_sum_abs _ _
    _ < _ := strict
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right le δpos.le
  have q := (lt_div_iff₀ (by positivity : 0<2*(3:ℚ)^n)).mp
    (show (1:ℚ) < (5*(3:ℚ)^k*(2:ℚ)^exponent m k)/(2*(3:ℚ)^n) from z)
  simp only [one_mul] at q
  exact_mod_cast q

def Active {A : Type} (G : SimpleGraph A) (a : A) : Prop := ∃ b,G.Adj a b

noncomputable def cells {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (s : Finset A) (z : A→Fin 3) : Finset (A→Fin 3) := by
  classical
  exact Finset.univ.filter (fun y=>Proper G y ∧ ∀ i,i∉s → y i=z i)

theorem memCells {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (s : Finset A) (z y : A→Fin 3) :
    y∈cells G s z ↔ Proper G y ∧ ∀ i,i∉s → y i=z i := by
  simp [cells]

theorem cellFiber {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (s : Finset A) (z : A→Fin 3) {i : A} (hi : i∈s) (c : Fin 3) :
    (cells G s z).filter (fun y=>y i=c) = cells G (s.erase i) (Function.update z i c) := by
  classical
  ext y
  simp only [Finset.mem_filter,memCells]
  constructor
  · rintro ⟨⟨a,b⟩,yc⟩
    refine ⟨a,fun j hj=>?_⟩
    by_cases h : j=i
    · subst j; simpa using yc
    · rw [Function.update_of_ne h]
      exact b j (fun hj'=>hj (Finset.mem_erase.mpr ⟨h,hj'⟩))
  · rintro ⟨a,b⟩
    refine ⟨⟨a,fun j hj=>?_⟩,?_⟩
    · have h : j≠i := fun e=>hj (e.symm ▸ hi)
      have ey := b j (fun he=>hj (Finset.mem_erase.mp he).2)
      rwa [Function.update_of_ne h] at ey
    · simpa using b i (Finset.notMem_erase i s)

theorem pairFiber {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (s : Finset A) (z : A→Fin 3) {i j : A} (hi : i∈s) (hj : j∈s.erase i) (c : Fin 3×Fin 3) :
    (cells G s z).filter (fun y=>(y i,y j)=c) =
      cells G ((s.erase i).erase j) (Function.update (Function.update z i c.1) j c.2) := by
  rw [← cellFiber G _ _ hj,← cellFiber G s z hi]
  ext y
  rcases c with ⟨a,b⟩
  simp only [Finset.mem_filter,Prod.mk.injEq,and_assoc]

theorem fiberBound {A B : Type} [DecidableEq A] [DecidableEq B]
    (s : Finset A) (t : Finset B) (f : A→B) (all : ∀ a∈s,f a∈t) (r : ℚ)
    (hb : ∀ b∈t, ((s.filter (fun a=>f a=b)).card:ℚ)*r ≤ 1) :
    (s.card:ℚ)*r ≤ t.card := by
  have e : s=t.biUnion (fun b=>s.filter (fun a=>f a=b)) := by
    ext a
    simp only [Finset.mem_biUnion,Finset.mem_filter]
    exact ⟨fun h=>⟨f a,all a h,h,rfl⟩,fun ⟨_,_,h,_⟩=>h⟩
  have d : (t : Set B).PairwiseDisjoint (fun b=>s.filter (fun a=>f a=b)) := by
    intro a ha b hb' ne
    apply Finset.disjoint_left.mpr
    intro x h g
    exact ne ((Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp g).2)
  have e' : s.card = ∑ b∈t,(s.filter (fun a=>f a=b)).card := by
    conv_lhs => rw [e]
    exact Finset.card_biUnion d
  rw [e',Nat.cast_sum,Finset.sum_mul]
  simpa using (Finset.sum_le_sum (s:=t) hb)

def unlike : Finset (Fin 3×Fin 3) := Finset.univ.filter (fun p=>p.1≠p.2)

theorem unlikeCard : unlike.card=6 := by decide +kernel

theorem mass {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A) (s : Finset A)
    (z : A→Fin 3) (ha : ∀ i∈s,Active G i) :
    ((cells G s z).card:ℚ)*(2/5:ℚ)^s.card ≤ 1 := by
  classical
  induction hs : s.card using Nat.strong_induction_on generalizing s z with
  | ind c ih =>
    by_cases h : s.Nonempty
    · by_cases exit : ∃ i∈s, ∃ j∉s, G.Adj i j
      · obtain ⟨i,hi,j,hj,adj⟩ := exit
        let t := (Finset.univ : Finset (Fin 3)).erase (z j)
        have tc : t.card=2 := by simp [t]
        have mem (y : A→Fin 3) (hy : y∈cells G s z) : y i∈t := by
          have h := (memCells _ _ _ _).mp hy
          simp only [t,Finset.mem_erase,Finset.mem_univ,and_true]
          rw [← h.2 j hj]
          exact h.1 i j adj
        have large : (s.erase i).card + 1 = c := by rw [← hs,Finset.card_erase_add_one hi]
        have b := fiberBound (cells G s z) t (fun y=>y i) mem ((2/5:ℚ)^(s.erase i).card) (by
          intro v hv
          rw [cellFiber G s z hi]
          exact ih _ (by omega) _ _ (fun j hj=>ha _ (Finset.mem_erase.mp hj).2) rfl)
        rw [tc] at b
        rw [← large,pow_succ,← mul_assoc]
        have q := mul_le_mul_of_nonneg_right b (by norm_num : (0:ℚ)≤2/5)
        norm_num at q
        linarith
      · obtain ⟨i,hi⟩ := h
        obtain ⟨j,ij⟩ := ha i hi
        have hj : j∈s := by
          by_contra g
          exact exit ⟨i,hi,j,g,ij⟩
        have ji : j≠i := fun e=>G.loopless.irrefl i (e ▸ ij)
        have hm : j∈s.erase i := Finset.mem_erase.mpr ⟨ji,hj⟩
        let u := (s.erase i).erase j
        have large : u.card + 2 = c := by
          have a := Finset.card_erase_add_one hi
          have b := Finset.card_erase_add_one hm
          dsimp [u]; omega
        have mem (y : A→Fin 3) (hy : y∈cells G s z) : (y i,y j)∈unlike := by
          simp only [unlike,Finset.mem_filter,Finset.mem_univ,true_and]
          exact ((memCells _ _ _ _).mp hy).1 _ _ ij
        have b := fiberBound (cells G s z) unlike (fun y=>(y i,y j)) mem ((2/5:ℚ)^u.card) (by
          intro v hv
          rw [pairFiber G s z hi hm]
          exact ih _ (by omega) _ _
            (fun j hj=>ha _ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2) rfl)
        rw [unlikeCard] at b
        rw [← large,pow_add,← mul_assoc]
        have q := mul_le_mul_of_nonneg_right b (by norm_num : (0:ℚ)≤(2/5)^2)
        norm_num at q
        linarith
    · have e := Finset.not_nonempty_iff_eq_empty.mp h
      subst s
      have sub : cells G ∅ z ⊆ {z} := by
        intro y hy
        apply Finset.mem_singleton.mpr
        exact funext fun i=>((memCells _ _ _ _).mp hy).2 i (by simp)
      have lc := Finset.card_le_card sub
      rw [Finset.card_singleton] at lc
      have hc : c=0 := by simpa using hs.symm
      rw [hc,pow_zero,mul_one]
      exact_mod_cast lc

theorem slopeMagnitude (c : Fin 3) : |slope c|≤2 := by
  by_cases e : c=0 <;> simp [slope,e]

theorem rawMajor {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (ha : ∀ i,Active G i) :
    ∃ q, Major (polyScore G) q ∧ q.natDegree≤Fintype.card A ∧ q.eval (1/10)≤(3:ℚ)^Fintype.card A := by
  classical
  let d := Fintype.card A
  let z : A→Fin 3 := fun _=>0
  let s := cells G Finset.univ z
  let p : Poly := ∏ _i : A,(1+C (2:ℚ)*X)
  have eq : (∑ y : A→Fin 3, if Proper G y then p else 0) = C (s.card:ℚ)*p := by
    rw [← Finset.sum_filter]
    have e : Finset.univ.filter (Proper G) = s := by ext y; simp [s,memCells]
    rw [e,Finset.sum_const,nsmul_eq_mul, map_natCast]
  refine ⟨C (s.card:ℚ)*p,?_ ,?_ ,?_⟩
  · rw [← eq,polyScore]
    refine majSum _ _ _ fun y _=>?_
    by_cases hp : Proper G y
    · simp only [hp,ite_true]
      exact majProd _ _ _ (fun i _=>majLinear _ _ (slopeMagnitude (y i)))
    · simpa only [hp,ite_false] using majZero
  · refine natDegree_mul_le.trans ?_
    simp only [natDegree_C,zero_add]
    exact (productLinearDegree _ (fun _ : A=>2)).trans_eq (by simp)
  · have m := mass G (Finset.univ : Finset A) z (fun i _=>ha i)
    simp only [Finset.card_univ] at m
    have e : p.eval (1/10) = (6/5:ℚ)^d := by
      unfold p
      simp only [eval_prod,eval_pow,eval_add,eval_one,eval_mul,eval_C,eval_X,Finset.prod_const,Finset.card_univ]
      have c : (1:ℚ)+2*(1/10)=6/5 := by norm_num
      rw [c]
    rw [eval_mul,eval_C,e]
    rw [show (6/5:ℚ)=3*(2/5) from by norm_num,mul_pow,← mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) m

theorem scoreMajor {n : Nat} (G : SimpleGraph (Fin n)) :
    ∃ q, Major (polyScore G) q ∧ q.natDegree≤n ∧ q.eval (1/10)≤(3:ℚ)^n := by
  classical
  let A := {i : Fin n // Active G i}
  let B := {i : Fin n // ¬Active G i}
  let e : A⊕B ≃ Fin n := Equiv.sumCompl (Active G)
  let g : SimpleGraph A := Pull Subtype.val G
  have same : Pull e G = DisjointGraph g (⊥ : SimpleGraph B) := by
    ext i j
    rcases i with ⟨i,hi⟩|⟨i,hi⟩ <;> rcases j with ⟨j,hj⟩|⟨j,hj⟩
    · rfl
    · exact ⟨fun h=>hj ⟨i,G.symm.symm _ _ h⟩,False.elim⟩
    · exact ⟨fun h=>hi ⟨j,h⟩,False.elim⟩
    · exact ⟨fun h=>hi ⟨j,h⟩,False.elim⟩
  have ag (i : A) : Active g i := by
    obtain ⟨j,ij⟩ := i.property
    exact ⟨⟨j,⟨i,G.symm.symm _ _ ij⟩⟩,ij⟩
  obtain ⟨q,hq,dq,ev⟩ := rawMajor g ag
  have cards : Fintype.card A+Fintype.card B=n := by
    simpa using Fintype.card_congr e
  have e' : polyScore G=polyScore g*C ((3:ℚ)^Fintype.card B) := by
    rw [← polyPull e G,same,polyDisjoint,polyEmpty]
  refine ⟨q*C ((3:ℚ)^Fintype.card B),?_ ,?_ ,?_⟩
  · rw [e']
    exact majMul hq (majC (abs_of_pos (by positivity)).le)
  · apply natDegree_mul_le.trans
    rw [natDegree_C,add_zero]
    exact (dq.trans (Nat.le_add_right _ _)).trans_eq cards
  · rw [eval_mul,eval_C,show (3:ℚ)^n = 3^Fintype.card A * 3^Fintype.card B from by rw [← pow_add,cards]]
    exact mul_le_mul_of_nonneg_right ev (by positivity)

theorem recolor {A : Type} (G : SimpleGraph A) (z : A→Fin 3) (s : Equiv.Perm (Fin 3)) :
    Proper G (s ∘ z) ↔ Proper G z := by
  constructor
  · intro h i j hj e
    exact h i j hj (congrArg s e)
  · intro h i j hj e
    exact h i j hj (s.injective e)

theorem slopeCycle (x : Fin 3) :
    slope x + slope ((Equiv.swap 0 1 : Equiv.Perm (Fin 3)) x) +
      slope ((Equiv.swap 0 2 : Equiv.Perm (Fin 3)) x)=0 := by
  fin_cases x <;> decide +kernel

theorem poleZero {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A) (i : A) :
    letI : DecidablePred (Proper G) := fun z=>Classical.propDecidable (Proper G z)
    (∑ z : A→Fin 3, if Proper G z then slope (z i) else 0)=0 := by
  classical
  let v (z : A→Fin 3) : ℚ := if Proper G z then slope (z i) else 0
  have eq (s : Equiv.Perm (Fin 3)) : (∑ z, v (s ∘ z)) = ∑ z, v z :=
    Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl A) s) v
  have z : (∑ z : A→Fin 3, (v z + v (Equiv.swap 0 1 ∘ z) + v (Equiv.swap 0 2 ∘ z)))=0 := by
    apply Finset.sum_eq_zero
    intro z _
    unfold v
    simp only [recolor]
    by_cases h : Proper G z
    · simpa only [h,ite_true,Function.comp_apply] using slopeCycle (z i)
    · simp [h]
  simp only [Finset.sum_add_distrib,eq] at z
  change (∑ z,v z)=0
  linarith

theorem linearZero {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A) :
    (polyScore G).coeff 1=0 := by
  classical
  unfold polyScore
  rw [finsetSum_coeff]
  calc
    _ = ∑ z : A→Fin 3,∑ i : A, if Proper G z then slope (z i) else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : Proper G z
      · simp only [h,ite_true]
        exact (linCoeffs _ (fun i=>slope (z i))).2
      · simp [h]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero (fun i _=>poleZero G i)

abbrev half : ℚ := 1/2

theorem powOrder {x : ℚ} (lo : 0≤x) (hi : x≤1) {a b : Nat} (h : a≤b) : x^b ≤ x^a := by
  have ix (d : Nat) : x^d ≤ 1 := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ]
      exact (mul_le_of_le_one_right (pow_nonneg lo d) hi).trans ih
  rw [show b=a+(b-a) from by omega,pow_add]
  exact mul_le_of_le_one_right (pow_nonneg lo a) (ix _)

theorem halfPow (a b : Nat) (h : a≤b) : half^b ≤ half^a :=
  powOrder (by norm_num [half]) (by norm_num [half]) h

theorem halfTau : |tau|=half := by norm_num [tau,half]

theorem denomPos (i : Nat) : 0<1-tau^(i+2) := by
  have h : |tau^(i+2)|≤half^2 := by rw [abs_pow,halfTau]; exact halfPow _ _ (by omega)
  have h' := (le_abs_self (tau^(i+2))).trans h
  rw [show half^2=(1/4:ℚ) from by norm_num [half]] at h'
  exact sub_pos.mpr (h'.trans_lt (by norm_num))

theorem geoTail (a b : Nat) : (∑ i∈Finset.range b, half^(a+i)) ≤ 2*half^a := by
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ']
    have eq : (∑ i ∈ Finset.range b, half^(a+(i+1))) =
        ∑ i ∈ Finset.range b, half^((a+1)+i) :=
      Finset.sum_congr rfl fun i _=>by rw [show a+(i+1)=(a+1)+i from by omega]
    rw [eq]
    have h := ih (a+1)
    rw [pow_succ] at h
    rw [add_zero]
    change (∑ i ∈ Finset.range b, half^(a+1+i)) + half^a ≤ _
    simp only [half] at h ⊢
    linarith

theorem geoReverse (a b : Nat) (h : b≤a) : (∑ i∈Finset.range b, half^(a-i)) ≤ half^(a-b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ]
    have p := ih (by omega)
    have e : a-b=(a-(b+1))+1 := by omega
    rw [e,pow_succ] at p ⊢
    simp only [half] at p ⊢
    linarith

theorem bernProduct {A : Type} (s : Finset A) (a : A→ℚ)
    (ha : ∀ i∈s,0≤a i ∧ a i≤1) :
    1-(∑ i∈s,a i) ≤ ∏ i∈s,(1-a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have h := ha i (Finset.mem_insert_self _ _)
    have hh j (hj : j∈s) := ha j (Finset.mem_insert_of_mem hj)
    calc
      _ ≤ (1-a i)*(1-∑ j∈s,a j) := by
        have p := mul_nonneg h.1 (Finset.sum_nonneg fun j hj=>(hh j hj).1)
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hh) (sub_nonneg.mpr h.2)

theorem plusProduct {A : Type} (s : Finset A) (a : A→ℚ)
    (ha : ∀ i∈s,0≤a i) (hs : ∑ i∈s,a i ≤ half) :
    (∏ i∈s,(1+a i)) ≤ 2 := by
  have u i (hi : i∈s) : a i ≤ 1 :=
    (Finset.single_le_sum (f:=a) (s:=s) (fun j hj=>ha j hj) hi).trans (hs.trans (by norm_num [half]))
  have d : half ≤ ∏ i∈s,(1-a i) := by
    apply le_trans _ (bernProduct s a (fun i hi=>⟨ha i hi,u i hi⟩))
    simp only [half] at hs ⊢
    linarith
  have nonneg : 0≤∏ i∈s,(1+a i) := Finset.prod_nonneg (fun i hi=>by linarith [ha i hi])
  have v : (∏ i∈s,(1+a i)) * ∏ i∈s,(1-a i) ≤ 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_one₀
    · intro i hi
      exact mul_nonneg (by linarith [ha i hi]) (sub_nonneg.mpr (u i hi))
    · intro i _
      nlinarith [sq_nonneg (a i)]
  have p := (mul_le_mul_of_nonneg_left d nonneg).trans v
  simp only [half] at p
  linarith

theorem numeratorProduct (j k : Nat) (ge : k+1≤j) :
    (∏ i∈Finset.range (k-1),(1+half^(j-(i+2)))) ≤ 3 := by
  cases h : k-1 with
  | zero => simp
  | succ l =>
    rw [Finset.prod_range_succ]
    have h' : (∑ i∈Finset.range l, half^(j-(i+2))) ≤ half := by
      have e : (∑ i∈Finset.range l, half^(j-(i+2))) = ∑ i∈Finset.range l, half^((j-2)-i) :=
        Finset.sum_congr rfl (fun i _=>by rw [show j-(i+2)=j-2-i from by omega])
      rw [e]
      exact (geoReverse (j-2) l (by omega)).trans
        (by simpa only [pow_one] using halfPow 1 (j-2-l) (by omega))
    have u := plusProduct (Finset.range l) (fun i=>half^(j-(i+2))) (fun _ _=>by positivity) h'
    have v : half^(j-(l+2)) ≤ (1/2:ℚ) := by
      simpa only [pow_one] using halfPow 1 (j-(l+2)) (by omega)
    exact (mul_le_mul u (show 1+half^(j-(l+2)) ≤ 3/2 from by linarith)
      (by positivity) (by norm_num)).trans_eq (by norm_num)

theorem denominatorProduct (k : Nat) : half ≤ ∏ i∈Finset.range (k-1),(1-half^(i+2)) := by
  have q := geoTail 2 (k-1)
  have h : (∑ i∈Finset.range (k-1), half^(i+2)) ≤ half := by
    have e : (∑ i∈Finset.range (k-1), half^(i+2)) = ∑ i∈Finset.range (k-1), half^(2+i) :=
      Finset.sum_congr rfl (fun i _=>by rw [Nat.add_comm i 2])
    rw [e]
    exact q.trans_eq (by norm_num)
  apply le_trans _ (bernProduct _ (fun i=>half^(i+2)) (fun i _=>⟨by positivity,?_⟩))
  · simp only [half] at h ⊢
    linarith
  · exact (halfPow 0 _ (Nat.zero_le _)).trans_eq (by norm_num)

noncomputable def factor (i : Nat) : Poly :=
  C ((1-tau^(i+2))⁻¹)*(X-C (tau^(i+2)))

noncomputable def filter (k : Nat) : Poly := ∏ i∈Finset.range (k-1),factor i

theorem filterDegree (k : Nat) (hk : 1≤k) : (filter k).natDegree < k := by
  unfold filter
  have h (i : Nat) : (factor i).natDegree≤1 := by
    unfold factor
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    exact (natDegree_sub_le (X:Poly) (C (tau^(i+2)))).trans (by simp)
  apply (natDegree_prod_le ..).trans_lt
  apply (Finset.sum_le_sum (g:=fun _=>1) (fun i _=>h i)).trans_lt
  simpa using (show k-1<k from by omega)

theorem filterEval (k : Nat) (x : ℚ) :
    (filter k).eval x=∏ i∈Finset.range (k-1),(x-tau^(i+2))/(1-tau^(i+2)) := by
  unfold filter
  rw [eval_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp [factor,eval_sub,div_eq_mul_inv,mul_comm]

theorem filterOne (k : Nat) : (filter k).eval 1=1 := by
  rw [filterEval]
  exact Finset.prod_eq_one (fun i _ => div_self (denomPos i).ne')

theorem filterRoot {d k : Nat} (lo : 2≤d) (hi : d≤k) : (filter k).eval (tau^d)=0 := by
  rw [filterEval]
  refine Finset.prod_eq_zero (i:=d-2) (Finset.mem_range.mpr (by omega)) ?_
  rw [show d-2+2=d from by omega,sub_self,zero_div]

theorem filterTail {j k : Nat} (ge : k+1≤j) :
    |(filter k).eval (tau^j)| ≤ 6*half^indices k := by
  rw [filterEval,Finset.abs_prod]
  let s := Finset.range (k-1)
  have f (i : Nat) (hi : i∈s) :
      |(tau^j-tau^(i+2))/(1-tau^(i+2))| ≤
      (half^(i+2)*(1+half^(j-(i+2))))/(1-half^(i+2)) := by
    have id : i+2 ≤ j := by
      have q := Finset.mem_range.mp hi
      omega
    have d : 0 < 1-half^(i+2) := by
      have z := halfPow 2 (i+2) (by omega)
      norm_num at z
      linarith
    rw [abs_div,abs_of_pos (denomPos i)]
    apply div_le_div₀ (by positivity) _ d _
    · refine (absDiff _ _).trans ?_
      rw [abs_pow,abs_pow,halfTau]
      have eq : half^j=half^(i+2)*half^(j-(i+2)) := by
        rw [← pow_add,show i+2+(j-(i+2))=j from by omega]
      rw [eq]
      ring_nf
      rfl
    · rw [← halfTau,← abs_pow]
      linarith [le_abs_self (tau^(i+2))]
  have num : (∏ i∈s,(1+half^(j-(i+2)))) ≤ 3 := numeratorProduct j k ge
  have den : half ≤ ∏ i∈s,(1-half^(i+2)) := denominatorProduct k
  have dp : 0 < ∏ i∈s,(1-half^(i+2)) := (by norm_num [half] : (0:ℚ)<half).trans_le den
  calc
    _ ≤ ∏ i∈s,(half^(i+2)*(1+half^(j-(i+2))))/(1-half^(i+2)) :=
      Finset.prod_le_prod₀ (fun _ _=>abs_nonneg _) f
    _ = half^indices k * (∏ i∈s,(1+half^(j-(i+2)))) / (∏ i∈s,(1-half^(i+2))) := by
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
      rfl
    _ ≤ _ := by
      apply (div_le_iff₀ dp).mpr
      calc
        _ ≤ half^indices k*3 := mul_le_mul_of_nonneg_left num (by positivity)
        _ = (6*half^indices k)*half := by unfold half; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left den (by positivity)

noncomputable def weights (k : Nat) (i : Fin k) : ℚ := (filter k).coeff i.val

theorem weightsMoment {k : Nat} (hk : 1≤k) (m d : Nat) :
    (∑ i : Fin k, weights k i*(tau^(m+i.val))^d) =
      tau^(m*d)*(filter k).eval (tau^d) := by
  rw [eval_eq_sum_range' (filterDegree k hk),Finset.mul_sum]
  change (∑ i : Fin k,(filter k).coeff i.val*(tau^(m+i.val))^d)=_
  rw [Fin.sum_univ_eq_sum_range (fun i=>(filter k).coeff i*(tau^(m+i))^d)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_mul,Nat.add_mul,pow_add,pow_mul]
  ring

theorem errorMoment {k : Nat} (hk : 1≤k) (m d : Nat) :
    err m (weights k) (X^d) =
      tau^(m*d)*(filter k).eval (tau^d)-(0:ℚ)^d := by
  rw [errApply]
  simp only [eval_pow,eval_X]
  rw [weightsMoment hk]

theorem errorSmall {k : Nat} (hk : 1≤k) (m d : Nat) (h : d≤k) (ne : d≠1) :
    err m (weights k) (X^d) = 0 := by
  rw [errorMoment hk]
  by_cases z : d=0
  · subst d
    simp [filterOne]
  · rw [filterRoot (by omega) h, mul_zero,zero_pow z,sub_zero]

theorem tailMass {m d k : Nat} (hm : 4≤m) (hd : k+1≤d) :
    half^(m*d) ≤ half^(m*(k+1))*(10:ℚ)^(k+1)*(1/10:ℚ)^d := by
  have hx : 0 ≤ (10:ℚ)*half^m := by positivity
  have hy : (10:ℚ)*half^m ≤ 1 := (mul_le_mul_of_nonneg_left (halfPow 4 _ hm) (by norm_num)).trans (by norm_num)
  calc
    half^(m*d) = ((10:ℚ)*half^m)^d*(1/10:ℚ)^d := by
      rw [mul_pow,← pow_mul]
      calc
        _ = ((10:ℚ)^d*(1/10:ℚ)^d)*half^(m*d) := by
          rw [← mul_pow]; norm_num
        _ = _ := by ring
    _ ≤ ((10:ℚ)*half^m)^(k+1)*(1/10:ℚ)^d :=
      mul_le_mul_of_nonneg_right (powOrder hx hy hd) (by positivity)
    _ = _ := by rw [mul_pow,← pow_mul]; ring

theorem errorTail {m k d : Nat} (hk : 1≤k) (hm : 4≤m) (hd : k+1≤d) :
    |err m (weights k) (X^d)| ≤
      (6*(10:ℚ)^(k+1)*half^exponent m k)*(1/10:ℚ)^d := by
  rw [errorMoment hk,zero_pow (show d≠0 from by omega),sub_zero,abs_mul,abs_pow,halfTau]
  have p := mul_le_mul (tailMass hm hd) (filterTail hd) (abs_nonneg _) (by positivity)
  refine p.trans_eq ?_
  unfold exponent
  rw [pow_add]
  have h : m*(k+1)=(k+1)*m := Nat.mul_comm ..
  rw [h]
  ring

theorem upper {n m k : Nat} (hk : 1≤k) (hm : 4≤m)
    (precision : 12*3^n*10^(k+1) < 2^exponent m k) :
    ∃ w : Fin k→ℚ, ∀ G : SimpleGraph (Fin n), Ok m w G := by
  refine ⟨weights k,fun G=>?_⟩
  let L := err m (weights k)
  let P := polyScore G
  let c := 6*(10:ℚ)^(k+1)*half^exponent m k
  have cp : 0≤c := by positivity
  obtain ⟨q,hq,dq,ev⟩ := scoreMajor G
  have pd : P.natDegree < n+1 := (majDegree hq).trans_lt (by omega)
  have repr : L P = ∑ j ∈ Finset.range (n+1), (P.coeff j*L (X^j)) := by
    have e (j : Nat) : P.coeff j * L (X^j) = L (C (P.coeff j)*X^j) := (mapC L _ _).symm
    simp_rw [e]
    rw [← map_sum,polyExpand P _ pd]
  have single (d : Nat) : |P.coeff d*L (X^d)| ≤ c*(|P.coeff d| * (1/10:ℚ)^d) := by
    by_cases h : d=1
    · subst d
      have z : P.coeff 1=0 := linearZero G
      simp [z]
    by_cases hm' : d≤k
    · have z : L (X^d)=0 := errorSmall hk m d hm' h
      simp only [z,mul_zero,abs_zero]
      exact mul_nonneg cp (by positivity)
    rw [abs_mul,mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (errorTail hk hm (by omega)) (abs_nonneg _)
  have b : |L P| ≤ c*(3:ℚ)^n := calc
    _ ≤ ∑ j ∈ Finset.range (n+1), |P.coeff j*L (X^j)| := by
      rw [repr]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (n+1), (c*(|P.coeff j| * (1/10:ℚ)^j)) :=
      Finset.sum_le_sum (fun j _=>single j)
    _ = c*(∑ j ∈ Finset.range (n+1), |P.coeff j| * (1/10:ℚ)^j) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left ((evalLimit hq (by norm_num) _ (by omega)).trans ev) cp
  change 2*|L P| < 1
  apply (mul_le_mul_of_nonneg_left b (by decide)).trans_lt
  have q' : (12:ℚ)*3^n*10^(k+1) < 2^exponent m k := by exact_mod_cast precision
  have r : 2*c*(3:ℚ)^n < 1 := by
    have e : half^exponent m k=((2:ℚ)^exponent m k)⁻¹ := by rw [← inv_pow, show half=(2:ℚ)⁻¹ from by simp [half,one_div]]
    unfold c
    rw [e]
    have eq : 2*(6*(10:ℚ)^(k+1)*((2:ℚ)^exponent m k)⁻¹)*3^n =
        (12*3^n*10^(k+1))/(2^exponent m k) := by rw [div_eq_mul_inv]; ring
    rw [eq]
    exact (div_lt_iff₀ (by positivity)).mpr (by simpa only [one_mul] using q')
  rwa [← mul_assoc]

end PEqualNP.Outside.L_meta_61239_aux

open PEqualNP.Outside.L_meta_61239_aux in
theorem PEqualNP.Outside.L_meta_61239 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ n : Nat, 2 ≤ n →
    let score := fun (G : SimpleGraph (Fin n)) (r : ℚ) =>
      ((Finset.univ : Finset (Fin n → Fin 3)).filter (fun z =>
        ∀ i j, G.Adj i j → z i ≠ z j)).sum (fun z =>
        (Finset.univ : Finset (Fin n)).prod (fun i =>
          if z i = 0 then 1+2*r else 1-r))
    let tests := fun (G : SimpleGraph (Fin n)) =>
      (∀ i j l, G.Adj i j → G.Adj j l → i ≠ l → G.Adj i l) ∧
      ∀ i, ((Finset.univ : Finset (Fin n)).filter (fun j => G.Adj i j)).card ≤ 2
    ∀ (m k : Nat), 1 ≤ m → 1 ≤ k → k < n →
      let D := (k+1)*m + (k-1)*(k+2)/2
      let ok := fun (w : Fin k → ℚ) (G : SimpleGraph (Fin n)) =>
        2 * |(Finset.univ : Finset (Fin k)).sum (fun i =>
          w i * score G ((-(1:ℚ)/2)^(m+i.val))) - score G 0| < 1
      ((∃ w, ∀ G, tests G → ok w G) → 2*3^n < 5*3^k*2^D) ∧
      (4 ≤ m → 12*3^n*10^(k+1) < 2^D → ∃ w, ∀ G, ok w G) := by
  intro n hn postedScore tests m k hm hk kn D ok
  have e : exponent m k = D := by
    dsimp only [exponent,D]
    rw [indicesFormula k hk]
  have val (G : SimpleGraph (Fin n)) (r : ℚ) : score G r=postedScore G r := by
    letI : DecidablePred (Proper G) := fun z=>Classical.propDecidable (Proper G z)
    refine (scoreFilter G r).trans ?_
    unfold postedScore
    apply Finset.sum_congr
    · ext z
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      rfl
    · intro z _
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : z i=0 <;> simp only [h,ite_true,ite_false]
  have eq (w : Fin k→ℚ) (G : SimpleGraph (Fin n)) : Ok m w G ↔ ok w G := by
    unfold Ok ok
    rw [errApply]
    change (2*|(∑ i, w i*score G (tau^(m+i.val)))-score G 0| < 1) ↔ _
    simp only [val]
  refine ⟨?_ ,?_⟩
  · rintro ⟨w,hw⟩
    rw [← e]
    apply lower hk kn w
    intro G hG
    apply (eq w G).mpr
    exact hw G ⟨hG.1,fun i=>clusterDegree hG i (fun j=>Classical.propDecidable (G.Adj i j))⟩
  · intro hm' h
    rw [← e] at h
    obtain ⟨w,hw⟩ := upper hk hm' h
    exact ⟨w,fun G=>(eq w G).mp (hw G)⟩
