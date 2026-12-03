import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_783_aux

open PEqualNP.AndCount

abbrev Event (n : ℕ) := Set (Finset (Fin n))

theorem stable {n} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    ∀ d e, i.val < d → i.val < e → C.gateValFuel U d i = C.gateValFuel U e i := by
  intro d
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    rintro (_ | e) hd he <;> try omega
    simp only [AndCountCircuit.gateValFuel,AndCountCircuit.sideTrue]
    have h (B : Finset (Fin n)) (F : Finset (Fin C.size)) :
        ((∃ v ∈ B, v ∈ U) ∨ ∃ j ∈ F, j < i ∧ C.gateValFuel U d j = true) ↔
        ((∃ v ∈ B, v ∈ U) ∨ ∃ j ∈ F, j < i ∧ C.gateValFuel U e j = true) := by
      apply or_congr_right
      exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun hj =>
        by rw [ih j e (by omega) (by omega)]
    simp only [propext (h _ _)]

def wire {n} (C : AndCountCircuit n) : Fin n ⊕ Fin C.size → Event n
  | .inl i => {U | i ∈ U}
  | .inr i => {U | C.gateVal U i = true}

def side {n} (C : AndCountCircuit n) (V : Finset (Fin n)) (F : Finset (Fin C.size)) : Event n :=
  {U | (∃ v ∈ V, v ∈ U) ∨ ∃ i ∈ F, U ∈ wire C (.inr i)}

theorem gate_eq {n} (C : AndCountCircuit n) (wf : C.WellFormed) (i : Fin C.size) :
    wire C (.inr i) = side C (C.leftVars i) (C.leftGates i) ∩ side C (C.rightVars i) (C.rightGates i) := by
  ext U
  change C.gateValFuel U C.size i = true ↔ _
  rw [stable C U i _ (C.size + 1) i.isLt (by omega)]
  simp only [AndCountCircuit.gateValFuel, Bool.and_eq_true, AndCountCircuit.sideTrue,decide_eq_true_eq]
  change ((_ ∨ ∃ j ∈ _, j < i ∧ _) ∧ (_ ∨ ∃ j ∈ _, j < i ∧ _)) ↔ ((_ ∨ _) ∧ (_ ∨ _))
  have h (F : Finset (Fin C.size)) (hF : ∀ j ∈ F, j < i) :
      (∃ j ∈ F, j < i ∧ C.gateValFuel U C.size j = true) ↔ ∃ j ∈ F, U ∈ wire C (.inr j) := by
    change _ ↔ ∃ j ∈ F, C.gateValFuel U C.size j = true
    grind
  rw [h _ (wf i).1,h _ (wf i).2]

def rep {n} (C : AndCountCircuit n) (P : Event n) : Prop :=
  P = Set.univ ∨ ∀ U ∈ P, ∃ w, U ∈ wire C w ∧ wire C w ⊆ P

theorem atom {n} (C : AndCountCircuit n) (w) : rep C (wire C w) :=
  Or.inr (fun _ h => ⟨w,h,Set.Subset.rfl⟩)

theorem rep_empty {n} (C : AndCountCircuit n) : rep C ∅ := Or.inr (by simp)

theorem rep_join {n} (C : AndCountCircuit n) {ι : Type} (P : ι → Event n) (h : ∀ i, rep C (P i)) :
    rep C {U | ∃ i, U ∈ P i} := by
  by_cases he : ∃ i, P i = Set.univ
  · obtain ⟨i,hi⟩ := he
    left; apply Set.eq_univ_of_forall; intro U; exact ⟨i,hi ▸ Set.mem_univ U⟩
  · right
    rintro U ⟨i,hi⟩
    obtain ⟨w,hw,hs⟩ := ((h i).resolve_left (fun e => he ⟨i,e⟩)) U hi
    exact ⟨w,hw,fun V hv => ⟨i,hs hv⟩⟩

theorem rep_side {n m} (C : AndCountCircuit m) (D : AndCountCircuit n)
    (r : Finset (Fin n) → Finset (Fin m)) (V F)
    (hv : ∀ i ∈ V, rep D (r ⁻¹' wire C (.inl i))) (hf : ∀ i ∈ F, rep D (r ⁻¹' wire C (.inr i))) :
    rep D (r ⁻¹' side C V F) := by
  let P : V ⊕ F → Event n := Sum.elim (fun i => r ⁻¹' wire C (.inl i.val)) (fun i => r ⁻¹' wire C (.inr i.val))
  have eqn : r ⁻¹' side C V F = {U | ∃ i, U ∈ P i} := by
    ext U
    change ((_ ∨ _) ↔ ∃ i, U ∈ P i)
    constructor
    · rintro (⟨i,hi,hu⟩ | ⟨i,hi,hu⟩)
      · exact ⟨.inl ⟨i,hi⟩,hu⟩
      · exact ⟨.inr ⟨i,hi⟩,hu⟩
    · rintro ⟨i | i,hi⟩
      · exact Or.inl ⟨_,i.property,hi⟩
      · exact Or.inr ⟨_,i.property,hi⟩
  rw [eqn]
  apply rep_join
  rintro (i | i)
  · exact hv _ i.property
  · exact hf _ i.property

noncomputable def varsOf {n} (C : AndCountCircuit n) (P : Event n) : Finset (Fin n) :=
  haveI := Classical.propDecidable
  Finset.univ.filter (fun i => wire C (.inl i) ⊆ P)

noncomputable def gatesOf {n} (C : AndCountCircuit n) (P : Event n) : Finset (Fin C.size) :=
  haveI := Classical.propDecidable
  Finset.univ.filter (fun i => wire C (.inr i) ⊆ P)

theorem rep_exact {n} (C : AndCountCircuit n) (P : Event n) (h : rep C P) (hp : P ≠ Set.univ) :
    side C (varsOf C P) (gatesOf C P) = P := by
  classical
  ext U
  constructor
  · rintro (⟨i,hi,hu⟩ | ⟨i,hi,hu⟩)
    · exact (Finset.mem_filter.mp hi).2 hu
    · exact (Finset.mem_filter.mp hi).2 hu
  · intro hu
    obtain ⟨i | i,hi,hs⟩ := h.resolve_left hp U hu
    · exact Or.inl ⟨i,by simp [varsOf,hs],hi⟩
    · exact Or.inr ⟨i,by simp [gatesOf,hs],hi⟩

def blank (n : ℕ) : AndCountCircuit n :=
  ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,∅,∅⟩

abbrev grow {n} (C : AndCountCircuit n) (L R : Finset (Fin n)) (A B : Finset (Fin C.size)) : AndCountCircuit n :=
  ⟨C.size+1,Fin.lastCases L C.leftVars,
    Fin.lastCases (A.map Fin.castSuccEmb) (fun i => (C.leftGates i).map Fin.castSuccEmb),Fin.lastCases R C.rightVars,
    Fin.lastCases (B.map Fin.castSuccEmb) (fun i => (C.rightGates i).map Fin.castSuccEmb),∅,∅⟩

theorem grow_wf {n} {C : AndCountCircuit n} (wf : C.WellFormed) (L R A B) :
    (grow C L R A B).WellFormed := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [grow,Finset.mem_map]
  · simpa [grow,Finset.mem_map] using wf j

theorem grow_old {n} (C : AndCountCircuit n) (L R A B) (U) (d) (i : Fin C.size) :
    (grow C L R A B).gateValFuel U d i.castSucc = C.gateValFuel U d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    simp only [AndCountCircuit.gateValFuel, AndCountCircuit.sideTrue, grow, Fin.lastCases_castSucc]
    simp [Finset.mem_map,ih]

theorem old_wire {n} (C : AndCountCircuit n) (L R A B) (i : Fin C.size) :
    wire (grow C L R A B) (.inr i.castSucc) = wire C (.inr i) := by
  ext U
  change (grow C L R A B).gateValFuel U (C.size+1) i.castSucc = true ↔ C.gateValFuel U C.size i = true
  rw [grow_old,stable C U i _ C.size (by omega) i.isLt]

theorem old_rep {n} (C : AndCountCircuit n) (L R A B) (P) (h : rep C P) : rep (grow C L R A B) P := by
  rcases h with h | h
  · left; exact h
  · right; intro U hu
    obtain ⟨i | i,hi,hs⟩ := h U hu
    · exact ⟨.inl i,hi,hs⟩
    · exact ⟨.inr i.castSucc,by rwa [old_wire],by rwa [old_wire]⟩

theorem grow_last {n} (C : AndCountCircuit n) (wf : C.WellFormed) (L R A B) :
    wire (grow C L R A B) (.inr (Fin.last C.size)) = side C L A ∩ side C R B := by
  rw [gate_eq _ (grow_wf wf L R A B) (Fin.last C.size)]
  ext U
  simp [side,Finset.mem_map,grow,old_wire C L R A B]

open Classical in
theorem merge {n} (C : AndCountCircuit n) (wf : C.WellFormed) (P Q : Event n)
    (hp : rep C P) (hq : rep C Q) :
    ∃ D : AndCountCircuit n, D.WellFormed ∧ D.size ≤ C.size + (if P = Set.univ ∨ Q = Set.univ then 0 else 1) ∧
      (∀ E, rep C E → rep D E) ∧ rep D (P ∩ Q) := by
  classical
  by_cases h : P = Set.univ ∨ Q = Set.univ
  · refine ⟨C,wf,by simp [h],fun _ h => h,?_⟩
    rcases h with rfl | rfl <;> simpa
  · let D := grow C (varsOf C P) (varsOf C Q) (gatesOf C P) (gatesOf C Q)
    refine ⟨D,grow_wf wf _ _ _ _,by simp [D,h],old_rep C _ _ _ _,?_⟩
    have e := grow_last C wf (varsOf C P) (varsOf C Q) (gatesOf C P) (gatesOf C Q)
    rw [rep_exact C P hp (fun hp => h (Or.inl hp)),rep_exact C Q hq (fun hq => h (Or.inr hq))] at e
    rw [← e]
    exact atom _ _

def leftE {n} (C : AndCountCircuit n) (i : Fin C.size) := side C (C.leftVars i) (C.leftGates i)
def rightE {n} (C : AndCountCircuit n) (i : Fin C.size) := side C (C.rightVars i) (C.rightGates i)
def outE {n} (C : AndCountCircuit n) := side C C.outVars C.outGates

theorem out_iff {n} (C : AndCountCircuit n) (U) : U ∈ outE C ↔ C.eval U = true :=
  by simp only [AndCountCircuit.eval,decide_eq_true_eq]; rfl

theorem translate {n m} (C : AndCountCircuit m) (wf : C.WellFormed)
    (r : Finset (Fin n) → Finset (Fin m)) (q : ℕ)
    (hskip : ∀ i : Fin C.size, i.val = q → r ⁻¹' leftE C i = Set.univ ∨ r ⁻¹' rightE C i = Set.univ)
    (hvar : ∀ i, rep (blank n) (r ⁻¹' wire C (.inl i))) :
    ∃ D : AndCountCircuit n, D.WellFormed ∧ D.size + (if q < C.size then 1 else 0) ≤ C.size ∧
      rep D (r ⁻¹' outE C) := by
  classical
  have aux (t : ℕ) (ht : t ≤ C.size) : ∃ D : AndCountCircuit n, D.WellFormed ∧
      D.size + (if q < t then 1 else 0) ≤ t ∧ (∀ i, rep D (r ⁻¹' wire C (.inl i))) ∧
      ∀ i : Fin C.size, i.val < t → rep D (r ⁻¹' wire C (.inr i)) := by
    induction t with
    | zero => exact ⟨blank n,fun i => i.elim0,by simp [blank],hvar,by simp⟩
    | succ t ih =>
      obtain ⟨D,hd,hs,hv,hg⟩ := ih (by omega)
      let i : Fin C.size := ⟨t,by omega⟩
      have hL := rep_side C D r (C.leftVars i) (C.leftGates i) (fun j _ => hv j)
        (fun j hj => hg j ((wf i).1 j hj))
      have hR := rep_side C D r (C.rightVars i) (C.rightGates i) (fun j _ => hv j)
        (fun j hj => hg j ((wf i).2 j hj))
      obtain ⟨E,hw,hsz,hin,hr⟩ := merge D hd (r ⁻¹' leftE C i) (r ⁻¹' rightE C i) hL hR
      refine ⟨E,hw,?_,fun j => hin _ (hv j),?_⟩
      · by_cases he : t = q
        · simp only [ite_eq_left (hskip i he),Nat.add_zero] at hsz
          simp [he] at hs ⊢
          omega
        · split at hsz <;> split <;> split at hs <;> omega
      · intro j hj
        by_cases he : j.val = t
        · have eqn : j = i := Fin.ext he
          rw [eqn,gate_eq C wf]
          exact hr
        · exact hin _ (hg j (by omega))
  obtain ⟨D,hw,hs,hv,hg⟩ := aux C.size le_rfl
  exact ⟨D,hw,hs,rep_side C D r _ _ (fun j _ => hv j) (fun j _ => hg j j.isLt)⟩

noncomputable abbrev finish {n} (C : AndCountCircuit n) (P : Event n) : AndCountCircuit n :=
  {C with outVars := varsOf C P, outGates := gatesOf C P}

theorem finish_ok {n} (C : AndCountCircuit n) (P : Event n) (h : rep C P) (hn : P ≠ Set.univ) :
    ∀ U, (finish C P).eval U = true ↔ U ∈ P := by
  intro U
  have eqn (d : ℕ) (i : Fin C.size) : (finish C P).gateValFuel U d i = C.gateValFuel U d i := by
    induction d generalizing i with
    | zero => rfl
    | succ d ih => simp only [AndCountCircuit.gateValFuel,AndCountCircuit.sideTrue,finish,ih]
  calc
    _ ↔ U ∈ side C (varsOf C P) (gatesOf C P) := by
      simp only [AndCountCircuit.eval, decide_eq_true_eq, finish, AndCountCircuit.gateVal,
        eqn,side,Set.mem_ofPred_eq,wire]
    _ ↔ _ := by rw [rep_exact C P h hn]

abbrev old {n : ℕ} (i : Fin n) : Fin (n+2) := i.castSucc.castSucc
abbrev ea (n : ℕ) := (Fin.last n).castSucc
abbrev eb (n : ℕ) := Fin.last (n+1)
def proj {n : ℕ} (J : Finset (Fin (n+2))) : Finset (Fin n) := Finset.univ.filter (fun i => old i ∈ J)
def liftI {n : ℕ} (z : Fin (n+2)) (I : Finset (Fin n)) := insert z (I.map (Fin.castSuccEmb.trans Fin.castSuccEmb))

def MIS {n} (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) :=
  (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) ∧ (∀ u : Fin n, u ∉ I → ∃ a ∈ I, G.Adj u a)

theorem exists_mis {n} (G : SimpleGraph (Fin n)) : ∃ I, MIS G I := by
  classical
  let S := Finset.univ.filter (fun I : Finset (Fin n) => ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b)
  have empty : ∅ ∈ S := by simp [S]
  obtain ⟨I,hi,hmax⟩ := Finset.exists_max_image S Finset.card ⟨_,empty⟩
  have hind := (Finset.mem_filter.mp hi).2
  refine ⟨I,hind,?_⟩
  intro u hu
  by_contra! h
  have he : insert u I ∈ S := by
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    rintro a (rfl | ha) b (rfl | hb)
    · exact G.loopless.irrefl _
    · exact h _ hb
    · exact fun e => h _ ha e.symm
    · exact hind _ ha _ hb
  have := hmax _ he
  rw [Finset.card_insert_of_notMem hu] at this
  omega

theorem casesV {n} (i : Fin (n+2)) : (∃ j : Fin n, i = old j) ∨ i = ea n ∨ i = eb n := by
  refine Fin.lastCases (by simp [eb]) (fun k => ?_) i
  refine Fin.lastCases (motive := fun k => (∃ j, k.castSucc = old j) ∨ k.castSucc = ea n ∨ k.castSucc = eb n)
    (by simp [ea]) (fun j => Or.inl ⟨j,rfl⟩) k

theorem shape {n} (G : SimpleGraph (Fin (n+2))) (he : G.Adj (eb n) (ea n))
    (ho : ∀ i : Fin n, ¬ G.Adj (eb n) (old i) ∧ ¬ G.Adj (ea n) (old i)) (J : Finset (Fin (n+2))) :
    MIS G J ↔ MIS (G.comap old) (proj J) ∧ (ea n ∈ J ↔ eb n ∉ J) := by
  have mp (i : Fin n) : i ∈ proj J ↔ old i ∈ J := by simp [proj]
  have fa (u) (h : G.Adj (ea n) u) : u = eb n := by
    rcases casesV u with ⟨i,rfl⟩ | rfl | rfl
    · exact ((ho i).2 h).elim
    · exact (G.irrefl h).elim
    · rfl
  have fb (u) (h : G.Adj (eb n) u) : u = ea n := by
    rcases casesV u with ⟨i,rfl⟩ | rfl | rfl
    · exact ((ho i).1 h).elim
    · rfl
    · exact (G.irrefl h).elim
  constructor
  · rintro ⟨hi,hm⟩
    refine ⟨⟨fun i h j h' => hi _ ((mp _).mp h) _ ((mp _).mp h'),?_⟩,?_⟩
    · intro i hu
      obtain ⟨a,ha,hadj⟩ := hm (old i) (fun h => hu ((mp i).mpr h))
      rcases casesV a with ⟨j,rfl⟩ | rfl | rfl
      · exact ⟨j,(mp _).mpr ha,hadj⟩
      · exact ((ho i).2 hadj.symm).elim
      · exact ((ho i).1 hadj.symm).elim
    · constructor
      · exact fun a b => hi _ b _ a he
      · intro h
        obtain ⟨v,hv,hb⟩ := hm _ h
        rwa [← fb _ hb]
  · rintro ⟨⟨hi,hm⟩,hh⟩
    constructor
    · intro u hu v hv h
      rcases casesV u with ⟨i,rfl⟩ | rfl | rfl
      · rcases casesV v with ⟨j,rfl⟩ | rfl | rfl
        · exact hi i ((mp _).mpr hu) j ((mp _).mpr hv) h
        · exact (ho i).2 h.symm
        · exact (ho i).1 h.symm
      · exact hh.mp hu (fa _ h ▸ hv)
      · exact hh.mp (fb _ h ▸ hv) hu
    · intro u hu
      rcases casesV u with ⟨i,rfl⟩ | rfl | rfl
      · obtain ⟨j,hj,h⟩ := hm i (fun h => hu ((mp i).mp h))
        exact ⟨old j,(mp _).mp hj,h⟩
      · exact ⟨eb n,by tauto,he.symm⟩
      · exact ⟨ea n,hh.mpr hu,he⟩

theorem unused {n} (C : AndCountCircuit n) (a : Fin n) (h : ∀ i, a ∉ C.leftVars i ∧ a ∉ C.rightVars i)
    (ho : a ∉ C.outVars) (U : Finset (Fin n)) : C.eval (insert a U) = C.eval U := by
  have hv (V : Finset (Fin n)) (ha : a ∉ V) :
      (∃ i ∈ V, i ∈ insert a U) ↔ ∃ i ∈ V, i ∈ U := by simp only [Finset.mem_insert]; grind
  have hh (d : ℕ) (i : Fin C.size) : C.gateValFuel (insert a U) d i = C.gateValFuel U d i := by
    induction d generalizing i with
    | zero => rfl
    | succ d ih =>
      simp only [AndCountCircuit.gateValFuel,AndCountCircuit.sideTrue,hv _ (h i).1,hv _ (h i).2,ih]
  apply decide_eq_decide.mpr
  simp only [hv _ ho,AndCountCircuit.gateVal,hh]

theorem fresh_neq (n : ℕ) : ea n ≠ eb n := Fin.castSucc_ne_last _
theorem old_a {n} (i : Fin n) : old i ≠ ea n := fun h => Fin.castSucc_ne_last i (Fin.castSucc_injective _ h)
theorem old_b {n} (i : Fin n) : old i ≠ eb n := Fin.castSucc_ne_last _

theorem in_lift {n} (a : Fin (n+2)) (I : Finset (Fin n)) (v) :
    v ∈ liftI a I ↔ v = a ∨ ∃ j ∈ I, old j = v := by
  simp [liftI,Finset.mem_map]

theorem lift_props {n} (z : Fin (n+2)) (hz : z = ea n ∨ z = eb n) (I : Finset (Fin n)) :
    proj (liftI z I) = I ∧ (ea n ∈ liftI z I ↔ z = ea n) ∧ (eb n ∈ liftI z I ↔ z = eb n) := by
  have no (i : Fin n) : old i ≠ z := by rcases hz with rfl | rfl; exact old_a i; exact old_b i
  refine ⟨?_,?_,?_⟩
  · ext i; simp [proj,in_lift,no]
  · simp [in_lift,eq_comm (a := ea n)]
  · simp [in_lift,eq_comm (a := eb n)]

theorem lift_old_insert {n} (z : Fin (n+2)) (I : Finset (Fin n)) (u : Fin n) :
    liftI z (insert u I) = insert (old u) (liftI z I) := by
  ext v; simp [in_lift,or_and_right,exists_or]; tauto

def good {n} (G : SimpleGraph (Fin n)) (C : AndCountCircuit n) : Prop :=
  ∀ I, MIS G I → C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true

theorem removeEdge {n} (G : SimpleGraph (Fin (n+2))) (he : G.Adj (eb n) (ea n))
    (ho : ∀ i : Fin n, ¬ G.Adj (eb n) (old i) ∧ ¬ G.Adj (ea n) (old i))
    (C : AndCountCircuit (n+2)) (wf : C.WellFormed) (hgood : good G C) :
    ∃ D : AndCountCircuit n, D.WellFormed ∧ D.size + 1 ≤ C.size ∧ good (G.comap old) D := by
  classical
  let H := G.comap old
  have hmis (z : Fin (n+2)) (hz : z = ea n ∨ z = eb n) (I) (hI : MIS H I) : MIS G (liftI z I) := by
    obtain ⟨hp,ha,hb⟩ := lift_props z hz I
    apply (shape G he ho _).mpr
    rw [hp,ha,hb]
    exact ⟨hI,by rcases hz with rfl | rfl <;> simp [Ne.symm (fresh_neq n)]⟩
  obtain ⟨I,hI⟩ := exists_mis H
  have h1 := hgood _ (hmis _ (Or.inl rfl) I hI)
  have h2 := hgood _ (hmis _ (Or.inr rfl) I hI)
  have hdiff := h1.2 (eb n) (by simp [in_lift,Ne.symm (fresh_neq n)])
  have hout : eb n ∉ C.outVars := by
    intro hn
    have hh : liftI (eb n) I ∈ outE C := Or.inl ⟨_,hn,(in_lift _ _ _).mpr (Or.inl rfl)⟩
    have := (out_iff _ _).mp hh
    simp [h2.1] at this
  have used : ∃ i, eb n ∈ C.leftVars i ∨ eb n ∈ C.rightVars i := by
    by_contra! hh
    rw [unused C (eb n) hh hout,h1.1] at hdiff
    contradiction
  obtain ⟨q,hq⟩ := used
  let r := liftI (eb n)
  have skip (i : Fin C.size) (h : i.val = q.val) :
      r ⁻¹' leftE C i = Set.univ ∨ r ⁻¹' rightE C i = Set.univ := by
    obtain rfl : i = q := Fin.ext h
    rcases hq with hq | hq
    · left; apply Set.eq_univ_of_forall; intro U
      exact Or.inl ⟨_,hq,(in_lift _ _ _).mpr (Or.inl rfl)⟩
    · right; apply Set.eq_univ_of_forall; intro U
      exact Or.inl ⟨_,hq,(in_lift _ _ _).mpr (Or.inl rfl)⟩
  have hvar (v : Fin (n+2)) : rep (blank n) (r ⁻¹' wire C (.inl v)) := by
    rcases casesV v with ⟨j,rfl⟩ | rfl | rfl
    · have e : r ⁻¹' wire C (.inl (old j)) = wire (blank n) (.inl j) := by
        ext U; change old j ∈ liftI (eb n) U ↔ j ∈ U; simp [in_lift]
      rw [e]; exact atom _ _
    · have e : r ⁻¹' wire C (.inl (ea n)) = ∅ := by ext U; change ea n ∈ liftI (eb n) U ↔ False; simp [in_lift]
      rw [e]; exact rep_empty _
    · left; apply Set.eq_univ_of_forall; intro U; exact (in_lift _ _ _).mpr (Or.inl rfl)
  obtain ⟨D,hw,hs,hr⟩ := translate C wf r q.val skip hvar
  have hn : r ⁻¹' outE C ≠ Set.univ := by
    intro e
    have hmem : I ∈ r ⁻¹' outE C := e ▸ Set.mem_univ I
    have hh := (out_iff C (r I)).mp hmem
    exact Bool.noConfusion (h2.1.symm.trans hh)
  refine ⟨finish D (r ⁻¹' outE C),hw,by simpa [q.isLt] using hs,?_⟩
  intro J hJ
  have hh := hgood _ (hmis _ (Or.inr rfl) J hJ)
  have equivalent (U) : (finish D (r ⁻¹' outE C)).eval U = true ↔ C.eval (r U) = true :=
    (finish_ok D _ hr hn U).trans (out_iff C (r U))
  constructor
  · have := equivalent J
    simp [r,hh.1] at this
    exact this
  · intro u hu
    apply (equivalent _).mpr
    change C.eval (liftI _ (insert u J)) = true
    rw [lift_old_insert]
    apply hh.2
    simpa [in_lift,old_b] using hu

theorem rep_union {n} (C : AndCountCircuit n) (P Q : Event n) (hp : rep C P) (hq : rep C Q) :
    rep C (P ∪ Q) := by
  rcases hp with rfl | hp
  · left; simp
  rcases hq with rfl | hq
  · left; simp
  right
  rintro U (hu | hu)
  · obtain ⟨w,hw,hs⟩ := hp U hu
    exact ⟨w,hw,fun _ h => Or.inl (hs h)⟩
  · obtain ⟨w,hw,hs⟩ := hq U hu
    exact ⟨w,hw,fun _ h => Or.inr (hs h)⟩

theorem addEdge {n} (G : SimpleGraph (Fin (n+2))) (he : G.Adj (eb n) (ea n))
    (ho : ∀ i : Fin n, ¬ G.Adj (eb n) (old i) ∧ ¬ G.Adj (ea n) (old i))
    (C : AndCountCircuit n) (wf : C.WellFormed) (hgood : good (G.comap old) C) :
    ∃ D : AndCountCircuit (n+2), D.WellFormed ∧ D.size ≤ C.size + 1 ∧ good G D := by
  classical
  have hv (i : Fin n) : rep (blank (n+2)) (proj ⁻¹' wire C (.inl i)) := by
    have eqn : proj ⁻¹' wire C (.inl i) = wire (blank (n+2)) (.inl (old i)) := by
      ext U; change i ∈ proj U ↔ old i ∈ U; simp [proj]
    rw [eqn]; exact atom _ _
  obtain ⟨D,hw,hs,hr⟩ := translate C wf proj C.size (fun i h => by omega) hv
  let P := wire D (.inl (ea n))
  let Q := wire D (.inl (eb n))
  let E := (proj ⁻¹' outE C) ∪ (P ∩ Q)
  obtain ⟨D',hw',hs',hinc,hpq⟩ := merge D hw P Q (atom D _) (atom D _)
  have hr' := rep_union D' _ _ (hinc _ hr) hpq
  have neg (U) (hU : MIS G U) : U ∉ E := by
    obtain ⟨hm,hh⟩ := (shape G he ho _).mp hU
    have hc := (hgood (proj U) hm).1
    rintro (h | ⟨ha,hb⟩)
    · have ht := (out_iff C (proj U)).mp h
      rw [hc] at ht; contradiction
    · exact hh.mp ha hb
  obtain ⟨I,hI⟩ := exists_mis G
  have hn : E ≠ Set.univ := fun e => neg I hI (e ▸ Set.mem_univ I)
  refine ⟨finish D' E,hw',?_,?_⟩
  · change D'.size ≤ _
    simp only [lt_self_iff_false,ite_false,Nat.add_zero] at hs
    split at hs' <;> omega
  · intro U hu
    have hh := (shape G he ho _).mp hu
    have hm := hgood (proj U) hh.1
    have hval := finish_ok D' E hr' hn
    constructor
    · simpa using mt (hval U).mp (neg U hu)
    · intro v hv
      apply (hval _).mpr
      rcases casesV v with ⟨j,rfl⟩ | rfl | rfl
      · left
        apply (out_iff C _).mpr
        have eqn : proj (insert (old j) U) = insert j (proj U) := by ext; simp [proj]
        rw [eqn]
        exact hm.2 j (by simpa [proj] using hv)
      · right
        change ea n ∈ insert _ U ∧ eb n ∈ insert _ U
        exact ⟨Finset.mem_insert_self _ _,Finset.mem_insert_of_mem (by tauto)⟩
      · right
        exact ⟨Finset.mem_insert_of_mem (hh.2.mpr hv),Finset.mem_insert_self _ _⟩

end PEqualNP.Outside.L_meta_783_aux

theorem PEqualNP.Outside.L_meta_783 :
∀ PF : (m : ℕ) → SimpleGraph (Fin m) → ℕ → Prop,
  (∀ (m : ℕ) (G : SimpleGraph (Fin m)) (k : ℕ), PF m G k ↔
    ∃ C : PEqualNP.AndCount.AndCountCircuit m, C.WellFormed ∧ C.size ≤ k ∧
      ∀ I : Finset (Fin m),
        ((∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) ∧ (∀ u : Fin m, u ∉ I → ∃ a ∈ I, G.Adj u a)) →
        C.eval I = false ∧ ∀ u : Fin m, u ∉ I → C.eval (insert u I) = true) →
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 2))),
    G.Adj (Fin.last (n + 1)) (Fin.castSucc (Fin.last n)) →
    (∀ i : Fin n, ¬ G.Adj (Fin.last (n + 1)) (Fin.castSucc (Fin.castSucc i)) ∧
      ¬ G.Adj (Fin.castSucc (Fin.last n)) (Fin.castSucc (Fin.castSucc i))) →
    ∀ k : ℕ, PF (n + 2) G k ↔
      ∃ j : ℕ, j + 1 ≤ k ∧
        PF n (SimpleGraph.comap (fun i : Fin n => Fin.castSucc (Fin.castSucc i)) G) j := by
  intro PF hPF n G he ho k
  constructor
  · intro h
    obtain ⟨C,hw,hs,hc⟩ := (hPF _ _ _).mp h
    obtain ⟨D,hd,hsize,hg⟩ := PEqualNP.Outside.L_meta_783_aux.removeEdge G he ho C hw hc
    exact ⟨D.size,by omega,(hPF _ _ _).mpr ⟨D,hd,le_rfl,hg⟩⟩
  · rintro ⟨j,hj,h⟩
    obtain ⟨C,hw,hs,hc⟩ := (hPF _ _ _).mp h
    obtain ⟨D,hd,hsize,hg⟩ := PEqualNP.Outside.L_meta_783_aux.addEdge G he ho C hw hc
    exact (hPF _ _ _).mpr ⟨D,hd,by omega,hg⟩
