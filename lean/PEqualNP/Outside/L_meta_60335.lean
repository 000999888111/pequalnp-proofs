import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60335_aux
open PEqualNP GraphInversionSeeds CircuitLowerBounds MetaComplexity

abbrev V (n : ℕ) := Fin n × Bool
abbrev X (n : ℕ) := Finset (V n)

noncomputable section
variable {n : ℕ}

def bitV (v : V n) (x : X n) : Bool :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  decide (v ∈ x)
def negV (v : V n) (x : X n) : Bool := !(bitV v x)
def sameV (j : Fin n) (x : X n) : Bool :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  bitV (j,false) x == bitV (j,true) x

variable (n) in
def rawV : Finset (X n → Bool) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  {fun _ => false, fun _ => true} ∪
    Finset.univ.image bitV ∪ Finset.univ.image sameV ∪ Finset.univ.image (fun j x => !(sameV j x))

variable (n) in
def needV : Finset (X n → Bool) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.image negV ∪
    Finset.univ.image (fun j x => negV (j,false) x && negV (j,true) x) ∪
    Finset.univ.image (fun j x => bitV (j,false) x && negV (j,true) x) ∪
    Finset.univ.image (fun j x => negV (j,false) x && bitV (j,true) x)

def LV (S : Finset (V n)) : List (X n → Bool) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (rawV n ∪ S.image negV).toList

def fitsV (A : Finset (X n)) (S : Finset (V n)) (g : ℕ) : Prop :=
  ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack (LV S).length C ∧
    C.output < (LV S).length+C.size ∧ C.size ≤ g ∧ ∀ target ∈ needV n, ∃ t < (LV S).length+C.size,
      ∀ x ∈ A, (C.wires ((LV S).map (fun col => col x))).getD t false = target x

variable (n) in
def phi : V n ≃ Fin (n*2) := (Equiv.prodCongr (Equiv.refl (Fin n)) finTwoEquiv.symm).trans finProdFinEquiv

theorem phiVal (v : V n) : ((phi n v) : ℕ) = (if v.2 then 1 else 0) + 2*v.1 := by
  rcases v with ⟨j,b⟩
  cases b <;> simp [phi,finProdFinEquiv] <;> rfl

variable (n) in
def EE : Finset (Fin (n*2) × Fin (n*2)) := Finset.univ.image (fun j => (phi n (j,false), phi n (j,true)))

variable (n) in
def col (i : Fin (n*2)) : Fin n := ((phi n).symm i).1

def asV (f : F (n*2)) : X n → Bool := fun x => f (fun i => (phi n).symm i ∈ x)

theorem asVInj : Function.Injective (@asV n) := by
  intro f g h
  funext b
  have e := congrFun h (Finset.univ.filter (fun v => b (phi n v) = true))
  simp only [asV] at e
  convert e using 2 <;> funext i <;> simp

end
end PEqualNP.Outside.L_meta_60335_aux

namespace PEqualNP.Outside.L_meta_60335_aux
open PEqualNP GraphInversionSeeds CircuitLowerBounds MetaComplexity GraphPriceCalibration

noncomputable section
variable {n : ℕ}

theorem bitVeq (v : V n) (x : X n) : bitV v x = decide (v ∈ x) := by
  unfold bitV; congr
theorem negVeq (v : V n) (x : X n) : negV v x = !decide (v ∈ x) := by
  unfold negV; rw [bitVeq]
theorem sameVeq (j : Fin n) (x : X n) : sameV j x = decide ((j,false) ∈ x ↔ (j,true) ∈ x) := by
  unfold sameV; rw [bitVeq, bitVeq]
  by_cases a : (j,false) ∈ x <;> by_cases b : (j,true) ∈ x <;> simp [a,b]

theorem phiFst (i : Fin (n*2)) : ((phi n).symm i) = (col n i, ((phi n).symm i).2) := rfl

theorem sortedE : ∀ e ∈ EE n, e.1 < e.2 := by
  intro e he
  simp only [EE, Finset.mem_image, Finset.mem_univ, true_and] at he
  obtain ⟨j, rfl⟩ := he
  show ((phi n (j,false)) : ℕ) < phi n (j,true)
  rw [phiVal, phiVal]
  simp

theorem colPhi (v : V n) : col n (phi n v) = v.1 := by simp [col]

theorem partE : ∀ Z : Finset (Fin (n*2)), (∀ e ∈ EE n, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
    ∀ i k, col n i = col n k → (i ∈ Z ↔ k ∈ Z) := by
  intro Z
  constructor
  · intro h i k eq
    have key (j : Fin n) (b : Bool) : phi n (j,b) ∈ Z ↔ phi n (j,false) ∈ Z := by
      cases b
      · exact Iff.rfl
      · exact (h (phi n (j,false), phi n (j,true)) (Finset.mem_image_of_mem _ (Finset.mem_univ j))).symm
    have hi : i = phi n ((phi n).symm i) := by simp
    have hk : k = phi n ((phi n).symm k) := by simp
    have ei : col n i = ((phi n).symm i).1 := rfl
    have ek : col n k = ((phi n).symm k).1 := rfl
    have key' (v : V n) : phi n v ∈ Z ↔ phi n (v.1,false) ∈ Z := key v.1 v.2
    rw [hi, hk, key' ((phi n).symm i), key' ((phi n).symm k), ← ei, ← ek, eq]
  · intro h e he
    simp only [EE, Finset.mem_image, Finset.mem_univ, true_and] at he
    obtain ⟨j, rfl⟩ := he
    exact h _ _ (by simp [colPhi])

theorem colOnto : Function.Surjective (col n) := fun j => ⟨phi n (j,false), by simp [colPhi]⟩

theorem EEcard : (EE n).card = n := by
  rw [EE, Finset.card_image_of_injective]
  · simp
  · intro a b h
    have := congrArg Prod.fst h
    have := congrArg (fun i => ((phi n).symm i).1) this
    simpa using this

theorem asVpos (i : Fin (n*2)) : asV (pos i) = bitV ((phi n).symm i) := by
  funext x; rw [bitVeq]; rfl
theorem asVneg (i : Fin (n*2)) : asV (neg i) = negV ((phi n).symm i) := by
  funext x; rw [negVeq]; rfl
theorem asVnegPhi (v : V n) : asV (neg (phi n v)) = negV v := by
  rw [asVneg, Equiv.symm_apply_apply]

theorem rawMem (h : X n → Bool) : h ∈ rawV n ↔ ∃ f ∈ raw (EE n), asV f = h := by
  simp only [rawV, raw, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and, EE]
  constructor
  · rintro ((((rfl|rfl)|⟨v,rfl⟩)|⟨j,rfl⟩)|⟨j,rfl⟩)
    · exact ⟨_, Or.inl (Or.inl (Or.inl (Or.inl rfl))), rfl⟩
    · exact ⟨_, Or.inl (Or.inl (Or.inl (Or.inr rfl))), rfl⟩
    · refine ⟨pos (phi n v), Or.inl (Or.inl (Or.inr ⟨_, rfl⟩)), ?_⟩
      rw [asVpos, Equiv.symm_apply_apply]
    · refine ⟨eqBit (phi n (j,false), phi n (j,true)), Or.inl (Or.inr ⟨_, ⟨j, rfl⟩, rfl⟩), ?_⟩
      funext x
      simp [asV, bitVeq, negVeq, sameVeq, eqBit]
    · refine ⟨xorBit (phi n (j,false), phi n (j,true)), Or.inr ⟨_, ⟨j, rfl⟩, rfl⟩, ?_⟩
      funext x
      simp only [asV, xorBit, Equiv.symm_apply_apply, sameVeq]
      by_cases a : (j,false) ∈ x <;> by_cases b : (j,true) ∈ x <;> simp [a,b]
  · rintro ⟨f, hf, rfl⟩
    rcases hf with (((rfl|rfl)|⟨i,rfl⟩)|⟨e,⟨j,rfl⟩,rfl⟩)|⟨e,⟨j,rfl⟩,rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
    · exact Or.inl (Or.inl (Or.inr ⟨_, (asVpos i).symm⟩))
    · refine Or.inl (Or.inr ⟨j, ?_⟩)
      funext x
      simp [asV, bitVeq, negVeq, sameVeq, eqBit]
    · refine Or.inr ⟨j, ?_⟩
      funext x
      simp only [asV, xorBit, Equiv.symm_apply_apply, sameVeq]
      by_cases a : (j,false) ∈ x <;> by_cases b : (j,true) ∈ x <;> simp [a,b]

theorem needMem (h : X n → Bool) : h ∈ needV n ↔ ∃ f ∈ target (EE n), asV f = h := by
  simp only [needV, target, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, EE]
  constructor
  · rintro (((⟨v,rfl⟩|⟨j,rfl⟩)|⟨j,rfl⟩)|⟨j,rfl⟩)
    · exact ⟨neg (phi n v), Or.inl (Or.inl (Or.inl ⟨_, rfl⟩)), asVnegPhi v⟩
    · refine ⟨zz (phi n (j,false), phi n (j,true)), Or.inl (Or.inl (Or.inr ⟨_, ⟨j, rfl⟩, rfl⟩)), ?_⟩
      funext x; simp [asV, bitVeq, negVeq, sameVeq, zz]
    · refine ⟨oz (phi n (j,false), phi n (j,true)), Or.inl (Or.inr ⟨_, ⟨j, rfl⟩, rfl⟩), ?_⟩
      funext x; simp [asV, bitVeq, negVeq, sameVeq, oz]
    · refine ⟨zo (phi n (j,false), phi n (j,true)), Or.inr ⟨_, ⟨j, rfl⟩, rfl⟩, ?_⟩
      funext x; simp [asV, bitVeq, negVeq, sameVeq, zo]
  · rintro ⟨f, hf, rfl⟩
    rcases hf with (((⟨i,rfl⟩|⟨e,⟨j,rfl⟩,rfl⟩)|⟨e,⟨j,rfl⟩,rfl⟩)|⟨e,⟨j,rfl⟩,rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨_, (asVneg i).symm⟩))
    · refine Or.inl (Or.inl (Or.inr ⟨j, ?_⟩)); funext x; simp [asV, bitVeq, negVeq, sameVeq, zz]
    · refine Or.inl (Or.inr ⟨j, ?_⟩); funext x; simp [asV, bitVeq, negVeq, sameVeq, oz]
    · refine Or.inr ⟨j, ?_⟩; funext x; simp [asV, bitVeq, negVeq, sameVeq, zo]

theorem targetCard : (target (EE n)).card = n*2 + 3*n := by
  classical
  have eq := countTargets (EE n) sortedE ∅
  simp only [Finset.image_empty, Finset.union_empty, Finset.card_empty, Nat.sub_zero, EEcard] at eq
  have a := Finset.card_union_le (Finset.univ.image (@neg (n*2))) ((EE n).image zz)
  have b := Finset.card_union_le (Finset.univ.image (@neg (n*2)) ∪ (EE n).image zz) ((EE n).image oz)
  have d := Finset.card_union_le (Finset.univ.image (@neg (n*2)) ∪ (EE n).image zz ∪ (EE n).image oz)
    ((EE n).image zo)
  have h1 := Finset.card_image_le (s:=EE n) (f:=zz)
  have h2 := Finset.card_image_le (s:=EE n) (f:=oz)
  have h3 := Finset.card_image_le (s:=EE n) (f:=zo)
  have hi := Finset.card_image_le (s:=(Finset.univ : Finset (Fin (n*2)))) (f:=neg)
  simp only [Finset.card_univ, Fintype.card_fin, EEcard] at hi h1 h2 h3
  have lo := Finset.card_le_card (show target (EE n) \ raw (EE n) ⊆ target (EE n) from Finset.sdiff_subset)
  unfold target at lo eq ⊢
  omega

theorem targetRawDisj : ∀ f ∈ target (EE n), f ∉ raw (EE n) := by
  intro f hf hr
  have eq := countTargets (EE n) sortedE ∅
  simp only [Finset.image_empty, Finset.union_empty, Finset.card_empty, Nat.sub_zero, EEcard] at eq
  rw [← targetCard] at eq
  have := Finset.eq_of_subset_of_card_le (Finset.sdiff_subset (s := target (EE n)) (t := raw (EE n))) (by omega)
  rw [← this] at hf
  exact (Finset.mem_sdiff.mp hf).2 hr

def enum (A : Finset (X n)) : Fin A.card ≃ A :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card A = A.card)).symm
abbrev words (A : Finset (X n)) (k : Fin A.card) : X n := (enum A k).val
abbrev xrow (A : Finset (X n)) (k : Fin A.card) (i : Fin (n*2)) : Bool :=
  decide ((phi n).symm i ∈ words A k)
abbrev readWord (A : Finset (X n)) (h : X n → Bool) (k : Fin A.card) : Bool := h (words A k)

def Bj (j : Fin n) : X n := {(j,false),(j,true)}

theorem pureOf (A : Finset (X n)) (hz : ∅ ∈ A) (hB : ∀ j, Bj j ∈ A) : pure (xrow A) (col n) := by
  intro j
  obtain ⟨a,ha⟩ := (enum A).surjective ⟨∅,hz⟩
  obtain ⟨b,hb⟩ := (enum A).surjective ⟨Bj j,hB j⟩
  have memB (i : Fin (n*2)) : (phi n).symm i ∈ Bj j ↔ col n i = j := by
    rw [phiFst i]
    obtain ⟨c,d⟩ := (phi n).symm i
    cases d <;> simp [Bj]
  refine ⟨a,b,?_,?_⟩
  · intro i hi
    simp only [xrow, words, ha, hb]
    simp [memB, hi]
  · intro i hi
    simp only [xrow, words, ha, hb]
    simp [memB, hi]

def inputsA (A : Finset (X n)) (S : Finset (Fin (n*2))) : List (Fin A.card → Bool) :=
  (LV (S.map (phi n).symm.toEmbedding)).map (readWord A)

theorem readAs (A : Finset (X n)) (f : F (n*2)) : readWord A (asV f) = proj (xrow A) f := rfl

theorem negMem (S : Finset (Fin (n*2))) (h : X n → Bool) :
    h ∈ (S.map (phi n).symm.toEmbedding).image negV ↔ ∃ i ∈ S, asV (neg i) = h := by
  simp only [Finset.mem_image, Finset.mem_map_equiv, Equiv.symm_symm]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_, hv, asVnegPhi v⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨(phi n).symm i, by simpa using hi, (asVneg i).symm⟩

theorem inputsEq (A : Finset (X n)) (S : Finset (Fin (n*2))) :
    (inputsA A S).toFinset = GraphPriceCalibration.bank (xrow A) (EE n) S := by
  ext t
  simp only [inputsA, LV, List.mem_toFinset, List.mem_map, Finset.mem_toList, Finset.mem_union,
    GraphPriceCalibration.bank, R, N, Finset.mem_image]
  constructor
  · rintro ⟨h,hh,rfl⟩
    rcases hh with hr|hn
    · obtain ⟨f,hf,rfl⟩ := (rawMem h).mp hr
      exact Or.inl ⟨f,hf,rfl⟩
    · obtain ⟨i,hi,rfl⟩ := (negMem S h).mp (Finset.mem_image.mpr hn)
      exact Or.inr ⟨i,hi,rfl⟩
  · rintro (⟨f,hf,rfl⟩|⟨i,hi,rfl⟩)
    · exact ⟨asV f, Or.inl ((rawMem _).mpr ⟨f,hf,rfl⟩), rfl⟩
    · exact ⟨asV (neg i), Or.inr (Finset.mem_image.mp ((negMem S _).mpr ⟨i,hi,rfl⟩)), rfl⟩

theorem mapBack (S : Finset (V n)) : (S.map (phi n).toEmbedding).map (phi n).symm.toEmbedding = S := by
  ext v; simp

theorem fitEq (A : Finset (X n)) (S : Finset (V n)) (p : ℕ) :
    fitsV A S p ↔ sampleFits (inputsA A (S.map (phi n).toEmbedding)) (T (xrow A) (EE n)) p := by
  simp only [fitsV, sampleFits, inputsA, mapBack, List.length_map, sampleRow, List.map_map,
    Function.comp_def]
  constructor
  · rintro ⟨C,hm,hr,ho,hs,h⟩
    refine ⟨C,hm,hr,ho,hs,?_⟩
    rintro g hg
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨j,hj,v⟩ := h _ ((needMem _).mpr ⟨f,hf,rfl⟩)
    exact ⟨j,hj,fun k => v _ (enum A k).property⟩
  · rintro ⟨C,hm,hr,ho,hs,h⟩
    refine ⟨C,hm,hr,ho,hs,?_⟩
    rintro g hg
    obtain ⟨f,hf,rfl⟩ := (needMem g).mp hg
    obtain ⟨j,hj,v⟩ := h _ (Finset.mem_image_of_mem (proj (xrow A)) hf)
    refine ⟨j,hj,?_⟩
    intro u hu
    obtain ⟨k,hk⟩ := (enum A).surjective ⟨u,hu⟩
    have val := v k
    change (C.wires ((LV S).map (fun g => g (enum A k).val))).getD j false =
      asV f (enum A k).val at val
    simpa only [hk] using val

def sepV (A : Finset (X n)) : Prop :=
  (∀ f ∈ needV n, ∀ g ∈ needV n, f ≠ g → ∃ x ∈ A, f x ≠ g x) ∧
  ∀ f ∈ needV n, ∀ g ∈ rawV n, ∃ x ∈ A, f x ≠ g x

theorem rankTest (A : Finset (X n)) :
    ((T (xrow A) (EE n)) \ R (xrow A) (EE n)).card = (target (EE n)).card ↔ sepV A := by
  let p := proj (xrow A)
  have agree (f g : F (n*2)) : p f = p g ↔ ∀ u∈A, asV f u=asV g u := by
    constructor
    · intro h u hu
      obtain ⟨k,hk⟩ := (enum A).surjective ⟨u,hu⟩
      have val := congrFun h k
      change asV f (enum A k).val = asV g (enum A k).val at val
      simpa only [hk] using val
    · intro h
      exact funext (fun k => h _ (enum A k).property)
  have alg : ((target (EE n)).image p \ (raw (EE n)).image p).card = (target (EE n)).card ↔
      Set.InjOn p (target (EE n)) ∧ Disjoint ((target (EE n)).image p) ((raw (EE n)).image p) := by
    constructor
    · intro h
      have small : (target (EE n)).image p \ (raw (EE n)).image p ⊆ (target (EE n)).image p :=
        Finset.sdiff_subset
      have le := Finset.card_le_card small
      have upper := Finset.card_image_le (s:=target (EE n)) (f:=p)
      exact ⟨Finset.card_image_iff.mp (by omega), Finset.sdiff_eq_self_iff_disjoint.mp
        (Finset.eq_of_subset_of_card_le small (by omega))⟩
    · rintro ⟨inj,dis⟩
      rw [Finset.sdiff_eq_self_of_disjoint dis,Finset.card_image_of_injOn inj]
  change ((target (EE n)).image p \ (raw (EE n)).image p).card = (target (EE n)).card ↔ _
  rw [alg]
  constructor
  · rintro ⟨inj, dis⟩
    constructor
    · intro f hf g hg ne
      obtain ⟨f',hf',rfl⟩ := (needMem f).mp hf
      obtain ⟨g',hg',rfl⟩ := (needMem g).mp hg
      by_contra! h
      exact ne (congrArg asV (inj hf' hg' ((agree _ _).mpr h)))
    · intro f hf g hg
      obtain ⟨f',hf',rfl⟩ := (needMem f).mp hf
      obtain ⟨g',hg',rfl⟩ := (rawMem g).mp hg
      by_contra! h
      exact Finset.disjoint_left.mp dis (Finset.mem_image_of_mem p hf')
        ((agree _ _).mpr h ▸ Finset.mem_image_of_mem p hg')
  · rintro ⟨diff,rawDiff⟩
    constructor
    · intro f hf g hg eq
      by_contra ne
      obtain ⟨u,hu,h⟩ := diff _ ((needMem _).mpr ⟨f,hf,rfl⟩) _ ((needMem _).mpr ⟨g,hg,rfl⟩)
        (fun e => ne (asVInj e))
      exact h ((agree _ _).mp eq u hu)
    · apply Finset.disjoint_left.mpr
      intro v ht hr
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨g,hg,eq⟩ := Finset.mem_image.mp hr
      obtain ⟨u,hu,h⟩ := rawDiff _ ((needMem _).mpr ⟨f,hf,rfl⟩) _ ((rawMem _).mpr ⟨g,hg,rfl⟩)
      exact h ((agree _ _).mp eq.symm u hu)

def keepsV (A : Finset (X n)) : Prop :=
  ∀ S p, fitsV A S p ↔ (∀ j, ∃ v ∈ S, v.1 = j) ∧ n*2+3*n-S.card ≤ p

theorem coverEq (S : Finset (V n)) :
    serves (col n) (S.map (phi n).toEmbedding) ↔ ∀ j, ∃ v ∈ S, v.1 = j := by
  simp only [serves, Finset.mem_map_equiv]
  constructor
  · intro h j
    obtain ⟨i,hi,e⟩ := h j
    exact ⟨_, hi, by simpa [col] using e⟩
  · intro h j
    obtain ⟨v,hv,e⟩ := h j
    exact ⟨phi n v, by simpa using hv, by simpa [colPhi] using e⟩

theorem core (A : Finset (X n)) (hz : ∅ ∈ A) (hB : ∀ j, Bj j ∈ A) : keepsV A ↔ sepV A := by
  let K := Finset.univ.image (fun j : Fin n => phi n (j,false))
  have transv (j : Fin n) : ∃! i, i∈K ∧ col n i=j := by
    refine ⟨phi n (j,false),⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),colPhi _⟩,?_⟩
    rintro v ⟨hv,hj⟩
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hv
    simp only [colPhi] at hj
    subst hj; rfl
  have cov : serves (col n) K := fun j => ⟨_,(transv j).exists.choose_spec⟩
  have kc : K.card = n := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h
      have := congrArg (fun i => ((phi n).symm i).1) h
      simpa using this
  let K' := K.map (phi n).symm.toEmbedding
  have kk : K'.map (phi n).toEmbedding = K := by ext v; simp [K']
  have kc' : K'.card = n := by simp [K', kc]
  have cal := GraphPriceCalibration.criterion (n*2) A.card n (EE n) (col n) (xrow A) sortedE partE
    (pureOf A hz hB) K transv (inputsA A) (inputsEq A)
  have pk (p : Nat) : sampleFits (inputsA A K) (T (xrow A) (EE n)) p ↔
      price (xrow A) (EE n) K ≤ p := by
    exact (cal.1 K p).trans (and_iff_right cov)
  have rank := cal.2.1 ∅
  change price (xrow A) (EE n) ∅ + (N (xrow A) ∅).card = price (xrow A) (EE n) K + K.card at rank
  simp only [price,GraphPriceCalibration.bank,N,Finset.image_empty,Finset.union_empty,
    Finset.card_empty,Nat.add_zero] at rank
  rw [←rankTest,targetCard]
  constructor
  · intro h
    have small : sampleFits (inputsA A (K'.map (phi n).toEmbedding)) (T (xrow A) (EE n))
        (price (xrow A) (EE n) K) := by
      rw [kk]; exact (pk _).mpr le_rfl
    have lb := ((h K' _).mp ((fitEq _ _ _).mpr small)).2
    have cov' : serves (col n) (K'.map (phi n).toEmbedding) := by rw [kk]; exact cov
    have ub0 := (fitEq _ _ _).mp ((h K' _).mpr ⟨(coverEq K').mp cov',le_rfl⟩)
    rw [kk] at ub0
    have ub := (pk _).mp ub0
    change _ = price (xrow A) (EE n) K + K.card at rank
    rw [kc'] at lb ub
    rw [kc] at rank
    omega
  · intro card
    have cost : price (xrow A) (EE n) K=n*2+3*(EE n).card-K.card := by
      change _ = price (xrow A) (EE n) K + K.card at rank
      rw [EEcard]
      omega
    have all := cal.2.2.mp (fun p => (pk p).trans (by rw [cost]))
    intro S p
    rw [fitEq]
    refine (all _ p).trans ?_
    show serves (col n) (S.map (phi n).toEmbedding) ∧
      n*2+3*(EE n).card-(S.map (phi n).toEmbedding).card ≤ p ↔ _
    rw [coverEq, EEcard, Finset.card_map]

end
end PEqualNP.Outside.L_meta_60335_aux

namespace PEqualNP.Outside.L_meta_60335_aux
open PEqualNP GraphInversionSeeds CircuitLowerBounds MetaComplexity GraphPriceCalibration

noncomputable section
variable {n : ℕ}

def validV (D : ℕ) (w : X n → ℕ) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ loss : X n → ℕ, (∑ x, loss x) < D → ∀ (seeds : Finset (V n)) (gates : ℕ),
    (fitsV (Finset.univ.filter (fun x : X n => loss x < w x)) seeds gates ↔ fitsV Finset.univ seeds gates)

def marg (w : X n → ℕ) (f g : X n → Bool) : ℕ := (Finset.univ.filter (fun x => f x ≠ g x)).sum w

theorem needNotRaw (f : X n → Bool) (hf : f ∈ needV n) (g : X n → Bool) (hg : g ∈ rawV n) : f ≠ g := by
  obtain ⟨f',hf',rfl⟩ := (needMem f).mp hf
  obtain ⟨g',hg',rfl⟩ := (rawMem g).mp hg
  intro e
  exact targetRawDisj f' hf' (asVInj e ▸ hg')

theorem sepUniv : sepV (Finset.univ : Finset (X n)) := by
  constructor
  · intro f _ g _ ne
    by_contra! h
    exact ne (funext fun x => h x (Finset.mem_univ x))
  · intro f hf g hg
    by_contra! h
    exact needNotRaw f hf g hg (funext fun x => h x (Finset.mem_univ x))

theorem keepsUniv : keepsV (Finset.univ : Finset (X n)) :=
  (core Finset.univ (Finset.mem_univ _) (fun j => Finset.mem_univ _)).mpr sepUniv

theorem lossLemma (w : X n → ℕ) (D : ℕ) (P : X n → Prop) [DecidablePred P] :
    (∀ loss : X n → ℕ, (∑ x, loss x) < D → ∃ x, P x ∧ loss x < w x) ↔
      D ≤ (Finset.univ.filter P).sum w := by
  constructor
  · intro h
    by_contra! lt
    let loss := fun x => if P x then w x else 0
    have tot : (∑ x, loss x) = (Finset.univ.filter P).sum w := by
      simp only [loss]; rw [Finset.sum_filter]
    obtain ⟨x,px,hx⟩ := h loss (by omega)
    simp [loss, px] at hx
  · intro h loss tot
    by_contra! none
    have le : (Finset.univ.filter P).sum w ≤ (Finset.univ.filter P).sum loss :=
      Finset.sum_le_sum (fun x hx => none x (Finset.mem_filter.mp hx).2)
    have le2 : (Finset.univ.filter P).sum loss ≤ ∑ x, loss x :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega

theorem validIff (D : ℕ) (w : X n → ℕ) (hz : D ≤ w ∅) (hB : ∀ j, D ≤ w (Bj j)) :
    validV D w ↔ (∀ f ∈ needV n, ∀ g ∈ needV n, f ≠ g → D ≤ marg w f g) ∧
      (∀ f ∈ needV n, ∀ g ∈ rawV n, D ≤ marg w f g) := by
  have memA (loss : X n → ℕ) (x : X n) :
      x ∈ (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
        Finset.univ.filter (fun x : X n => loss x < w x)) ↔ loss x < w x := by
    simp
  have small (loss : X n → ℕ) (tot : (∑ x, loss x) < D) (x : X n) : loss x ≤ ∑ y, loss y :=
    Finset.single_le_sum (fun y _ => Nat.zero_le (loss y)) (Finset.mem_univ x)
  have step1 : validV D w ↔ ∀ loss : X n → ℕ, (∑ x, loss x) < D →
      sepV (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
        Finset.univ.filter (fun x : X n => loss x < w x)) := by
    unfold validV
    apply forall_congr'; intro loss
    apply forall_congr'; intro tot
    have hz' : ∅ ∈ (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
        Finset.univ.filter (fun x : X n => loss x < w x)) := by
      rw [memA]; have := small loss tot ∅; omega
    have hB' : ∀ j, Bj j ∈ (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
        Finset.univ.filter (fun x : X n => loss x < w x)) := by
      intro j; rw [memA]; have := small loss tot (Bj j); have := hB j; omega
    rw [← core _ hz' hB']
    unfold keepsV
    constructor
    · intro h S p
      exact (h S p).trans (keepsUniv S p)
    · intro h S p
      exact (h S p).trans (keepsUniv S p).symm
  rw [step1]
  unfold sepV
  simp only [memA]
  have conv (f g : X n → Bool) : (∀ loss : X n → ℕ, (∑ x, loss x) < D → ∃ x, loss x < w x ∧ f x ≠ g x) ↔
      D ≤ marg w f g := by
    rw [marg, ← lossLemma]
    constructor
    · intro h loss tot
      obtain ⟨x,a,b⟩ := h loss tot
      exact ⟨x,b,a⟩
    · intro h loss tot
      obtain ⟨x,a,b⟩ := h loss tot
      exact ⟨x,b,a⟩
  constructor
  · intro h
    constructor
    · intro f hf g hg ne
      exact (conv f g).mp (fun loss tot => (h loss tot).1 f hf g hg ne)
    · intro f hf g hg
      exact (conv f g).mp (fun loss tot => (h loss tot).2 f hf g hg)
  · rintro ⟨h1,h2⟩ loss tot
    constructor
    · intro f hf g hg ne
      exact (conv f g).mpr (h1 f hf g hg ne) loss tot
    · intro f hf g hg
      exact (conv f g).mpr (h2 f hf g hg) loss tot

end
end PEqualNP.Outside.L_meta_60335_aux

namespace PEqualNP.Outside.L_meta_60335_aux
open PEqualNP GraphInversionSeeds

noncomputable section
variable {n : ℕ}

def ev (j : Fin n) (ψ : Bool → Bool → Bool) (x : X n) : Bool := ψ (decide ((j,false) ∈ x)) (decide ((j,true) ∈ x))

def mx (s : Fin n → Bool) : X n := Finset.univ.filter (fun v => v.2 = !(s v.1))

def cnt {ι : Type} [Fintype ι] (W : ι → X n) (x : X n) : ℕ := (Finset.univ.filter (fun i => W i = x)).card

def notXor (ψ : Bool → Bool → Bool) : Prop := ¬ (ψ false false = ψ true true ∧ ψ true false = ψ false true)

theorem evZero (j : Fin n) (ψ : Bool → Bool → Bool) : ev j ψ ∅ = ψ false false := by simp [ev]

theorem evB (j l : Fin n) (ψ : Bool → Bool → Bool) :
    ev j ψ (Bj l) = if l = j then ψ true true else ψ false false := by
  by_cases h : l = j
  · subst h; simp [ev, Bj]
  · have h' : j ≠ l := fun e => h e.symm
    simp [ev, Bj, h, h']

theorem evMx (j : Fin n) (ψ : Bool → Bool → Bool) (s : Fin n → Bool) :
    ev j ψ (mx s) = ψ (s j) (!s j) := by
  cases h : s j <;> simp [ev, mx, h]

def twoPt (j : Fin n) (a b : Bool) : Fin n → Bool := fun i => if i = j then a else b

theorem agree (j k : Fin n) (ψ ψ' : Bool → Bool → Bool) (hψ : notXor ψ)
    (h0 : ev j ψ ∅ = ev k ψ' ∅) (hB : ∀ l, ev j ψ (Bj l) = ev k ψ' (Bj l))
    (hM : ∀ s, ev j ψ (mx s) = ev k ψ' (mx s)) : ev j ψ = ev k ψ' := by
  rw [evZero, evZero] at h0
  by_cases jk : j = k
  · subst jk
    have hb := hB j
    rw [evB, evB] at hb
    simp only [if_true] at hb
    have m1 := hM (fun _ => true)
    have m2 := hM (fun _ => false)
    rw [evMx, evMx] at m1 m2
    simp only [Bool.not_true, Bool.not_false] at m1 m2
    have all : ∀ a b, ψ a b = ψ' a b := by
      intro a b; cases a <;> cases b <;> assumption
    funext x
    simp only [ev, all]
  · exfalso
    apply hψ
    have hb := hB j
    rw [evB, evB, if_pos rfl, if_neg jk] at hb
    have m (a b : Bool) := hM (twoPt j a b)
    have mm (a b : Bool) : ψ a (!a) = ψ' b (!b) := by
      have := m a b
      rw [evMx, evMx] at this
      simpa [twoPt, Ne.symm jk] using this
    have e1 := mm true true
    have e2 := mm false true
    simp only [Bool.not_true, Bool.not_false] at e1 e2
    exact ⟨h0.trans hb.symm, e1.trans e2.symm⟩

theorem affine1 : ∀ p q r s : Bool, (∃ a : Bool, (if a then p else q) ≠ (if a then r else s)) →
    (∃ a : Bool, (if a then p else q) = (if a then r else s)) →
    ∃ c : Bool, ∀ a : Bool, ((if a then p else q) ≠ (if a then r else s)) ↔ a = c := by decide

theorem affine2 : ∀ p q r s : Bool, (∃ a b : Bool, (if a then p else q) ≠ (if b then r else s)) →
    (∃ a b : Bool, (if a then p else q) = (if b then r else s)) →
    ∃ c : Bool, (∀ a b : Bool, ((if a then p else q) ≠ (if b then r else s)) ↔ a = c) ∨
      (∀ a b : Bool, ((if a then p else q) ≠ (if b then r else s)) ↔ b = c) ∨
      (∀ a b : Bool, ((if a then p else q) ≠ (if b then r else s)) ↔ xor a b = c) := by decide

theorem asIf (χ : Bool → Bool) (a : Bool) : χ a = if a then χ true else χ false := by
  cases a <;> rfl

def balanced {ι : Type} [Fintype ι] (τ : ι → Fin n → Bool) (N : ℕ) : Prop :=
  (∀ j c, N ≤ (Finset.univ.filter (fun i => τ i j = c)).card) ∧
  ∀ j k, j ≠ k → ∀ c, N ≤ (Finset.univ.filter (fun i => xor (τ i j) (τ i k) = c)).card

theorem mixCount {ι : Type} [Fintype ι] (τ : ι → Fin n → Bool) (N : ℕ) (bal : balanced τ N)
    (j k : Fin n) (ψ ψ' : Bool → Bool → Bool)
    (yes : ∃ s : Fin n → Bool, ψ (s j) (!s j) ≠ ψ' (s k) (!s k))
    (no : ∃ s : Fin n → Bool, ψ (s j) (!s j) = ψ' (s k) (!s k)) :
    N ≤ (Finset.univ.filter (fun i => ψ (τ i j) (!τ i j) ≠ ψ' (τ i k) (!τ i k))).card := by
  let χ := fun a : Bool => ψ a (!a)
  let χ' := fun a : Bool => ψ' a (!a)
  have hχ (a : Bool) : ψ a (!a) = if a then χ true else χ false := asIf χ a
  have hχ' (a : Bool) : ψ' a (!a) = if a then χ' true else χ' false := asIf χ' a
  simp only [hχ, hχ'] at yes no ⊢
  by_cases jk : j = k
  · subst jk
    obtain ⟨s1,h1⟩ := yes
    obtain ⟨s2,h2⟩ := no
    obtain ⟨c,hc⟩ := affine1 _ _ _ _ ⟨_,h1⟩ ⟨_,h2⟩
    have eq : Finset.univ.filter (fun i => (if τ i j then χ true else χ false) ≠
        (if τ i j then χ' true else χ' false)) = Finset.univ.filter (fun i => τ i j = c) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hc _
    rw [eq]; exact bal.1 j c
  · obtain ⟨s1,h1⟩ := yes
    obtain ⟨s2,h2⟩ := no
    obtain ⟨c,hc|hc|hc⟩ := affine2 _ _ _ _ ⟨_,_,h1⟩ ⟨_,_,h2⟩
    · have eq : Finset.univ.filter (fun i => (if τ i j then χ true else χ false) ≠
          (if τ i k then χ' true else χ' false)) = Finset.univ.filter (fun i => τ i j = c) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hc _ _
      rw [eq]; exact bal.1 j c
    · have eq : Finset.univ.filter (fun i => (if τ i j then χ true else χ false) ≠
          (if τ i k then χ' true else χ' false)) = Finset.univ.filter (fun i => τ i k = c) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hc _ _
      rw [eq]; exact bal.1 k c
    · have eq : Finset.univ.filter (fun i => (if τ i j then χ true else χ false) ≠
          (if τ i k then χ' true else χ' false)) =
          Finset.univ.filter (fun i => xor (τ i j) (τ i k) = c) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hc _ _
      rw [eq]; exact bal.2 j k jk c

theorem margAdd (v1 v2 : X n → ℕ) (f g : X n → Bool) :
    marg (fun x => v1 x + v2 x) f g = marg v1 f g + marg v2 f g := by
  simp [marg, Finset.sum_add_distrib]

theorem margMul (c : ℕ) (v : X n → ℕ) (f g : X n → Bool) :
    marg (fun x => c * v x) f g = c * marg v f g := by
  simp [marg, Finset.mul_sum]

theorem margCnt {ι : Type} [Fintype ι] (W : ι → X n) (f g : X n → Bool) :
    marg (cnt W) f g = (Finset.univ.filter (fun i => f (W i) ≠ g (W i))).card := by
  unfold marg cnt
  rw [Finset.card_eq_sum_card_fiberwise (f := W) (t := Finset.univ.filter (fun x => f x ≠ g x))]
  · apply Finset.sum_congr rfl
    intro x hx
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨h ▸ (Finset.mem_filter.mp hx).2, h⟩
    · exact fun h => h.2
  · intro i hi
    simpa using (Finset.mem_filter.mp hi).2

def baseW {π : Type} [Fintype π] (D : ℕ) (σ : π → Fin n → Bool) (x : X n) : ℕ :=
  D * cnt (fun _ : Unit => (∅ : X n)) x + D * cnt (fun l : Fin n => Bj l) x + cnt (fun a => mx (σ a)) x

theorem margBase {π : Type} [Fintype π] (D : ℕ) (σ : π → Fin n → Bool) (f g : X n → Bool) :
    marg (baseW D σ) f g = D * (if f ∅ ≠ g ∅ then 1 else 0) +
      D * (Finset.univ.filter (fun l => f (Bj l) ≠ g (Bj l))).card +
      (Finset.univ.filter (fun a => f (mx (σ a)) ≠ g (mx (σ a)))).card := by
  have e : baseW D σ = fun x => (fun x => (fun x => D * cnt (fun _ : Unit => (∅ : X n)) x) x +
      (fun x => D * cnt (fun l : Fin n => Bj l) x) x) x + cnt (fun a => mx (σ a)) x := rfl
  rw [e, margAdd, margAdd, margMul, margMul, margCnt, margCnt, margCnt]
  congr 2
  by_cases h : f ∅ ≠ g ∅ <;> simp [h]

theorem suff {π ι : Type} [Fintype π] [Fintype ι] (D H t : ℕ) (hD : D = H + 2) (h2 : 2 ≤ H)
    (σ : π → Fin n → Bool) (hs : balanced σ H) (hcard : 2*H ≤ Fintype.card π)
    (sv : ι → Fin n → Bool) (bal : balanced sv (2*t))
    (j k : Fin n) (ψ ψ' : Bool → Bool → Bool) (hψ : notXor ψ) (ne : ev j ψ ≠ ev k ψ') :
    t * D ≤ marg (fun x => t * baseW D σ x + cnt (fun i => mx (sv i)) x) (ev j ψ) (ev k ψ') := by
  rw [margAdd, margMul, margBase, margCnt]
  generalize hc : (Finset.univ.filter (fun l => ev j ψ (Bj l) ≠ ev k ψ' (Bj l))).card = c
  have fin (a b d : ℕ) (h : D ≤ a + D * c + b) : t * D ≤ t * (a + D * c + b) + d :=
    le_trans (Nat.mul_le_mul_left t h) (Nat.le_add_right _ _)
  by_cases h0 : ev j ψ ∅ ≠ ev k ψ' ∅
  · rw [if_pos h0, mul_one]
    exact fin _ _ _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  rw [if_neg h0, mul_zero]
  by_cases hb : ∃ l, ev j ψ (Bj l) ≠ ev k ψ' (Bj l)
  · obtain ⟨l,hl⟩ := hb
    have pos : 1 ≤ c := hc ▸ Finset.card_pos.mpr ⟨l, by simp [hl]⟩
    exact fin _ _ _ (le_trans (Nat.le_mul_of_pos_right D pos) (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
  push_neg at hb
  have hm : ∃ s, ev j ψ (mx s) ≠ ev k ψ' (mx s) := by
    by_contra! all
    exact ne (agree j k ψ ψ' hψ (by simpa using h0) hb all)
  simp only [evMx] at hm ⊢
  by_cases hall : ∀ s : Fin n → Bool, ψ (s j) (!s j) ≠ ψ' (s k) (!s k)
  · have full : Finset.univ.filter (fun a => ψ (σ a j) (!σ a j) ≠ ψ' (σ a k) (!σ a k)) = Finset.univ := by
      ext a; simp [hall (σ a)]
    rw [full, Finset.card_univ]
    exact fin _ _ _ (le_trans (by omega) (Nat.le_add_left _ _))
  · push_neg at hall
    have c1 := mixCount σ H hs j k ψ ψ' hm hall
    have c2 := mixCount sv (2*t) bal j k ψ ψ' hm hall
    generalize (Finset.univ.filter (fun a => ψ (σ a j) (!σ a j) ≠ ψ' (σ a k) (!σ a k))).card = y at c1 ⊢
    generalize (Finset.univ.filter (fun i => ψ (sv i j) (!sv i j) ≠ ψ' (sv i k) (!sv i k))).card = z at c2 ⊢
    have e1 : t * H ≤ t * (0 + D * c + y) := Nat.mul_le_mul_left t (by omega)
    rw [hD]
    rw [hD] at e1
    nlinarith

end
end PEqualNP.Outside.L_meta_60335_aux

namespace PEqualNP.Outside.L_meta_60335_aux
open PEqualNP GraphInversionSeeds

noncomputable section
variable {n : ℕ}

theorem negDesc (v : V n) : negV v = ev v.1 (fun a b => if v.2 then !b else !a) := by
  rcases v with ⟨j,b⟩
  funext x
  cases b <;> simp [ev, negVeq]

theorem bitDesc (v : V n) : bitV v = ev v.1 (fun a b => if v.2 then b else a) := by
  rcases v with ⟨j,b⟩
  funext x
  cases b <;> simp [ev, bitVeq]

theorem sameDesc (j : Fin n) : sameV j = ev j (fun a b => a == b) := by
  funext x
  rw [sameVeq]
  by_cases a : (j,false) ∈ x <;> by_cases b : (j,true) ∈ x <;> simp [ev, a, b]

theorem nsameDesc (j : Fin n) : (fun x => !(sameV j x)) = ev j (fun a b => !(a == b)) := by
  funext x
  rw [sameVeq]
  by_cases a : (j,false) ∈ x <;> by_cases b : (j,true) ∈ x <;> simp [ev, a, b]

theorem needDesc (f : X n → Bool) (hf : f ∈ needV n) : ∃ j ψ, notXor ψ ∧ f = ev j ψ := by
  unfold needV at hf
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
  rcases hf with ((⟨v,rfl⟩|⟨j,rfl⟩)|⟨j,rfl⟩)|⟨j,rfl⟩
  · refine ⟨v.1, _, ?_, negDesc v⟩
    cases v.2 <;> (unfold notXor; decide)
  · refine ⟨j, fun a b => !a && !b, by unfold notXor; decide, ?_⟩
    funext x; simp [ev, negVeq]
  · refine ⟨j, fun a b => a && !b, by unfold notXor; decide, ?_⟩
    funext x; simp [ev, negVeq, bitVeq]
  · refine ⟨j, fun a b => !a && b, by unfold notXor; decide, ?_⟩
    funext x; simp [ev, negVeq, bitVeq]

theorem rawDesc (hn : 0 < n) (g : X n → Bool) (hg : g ∈ rawV n) : ∃ k ψ', g = ev k ψ' := by
  unfold rawV at hg
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] at hg
  rcases hg with (((rfl|rfl)|⟨v,rfl⟩)|⟨j,rfl⟩)|⟨j,rfl⟩
  · exact ⟨⟨0,hn⟩, fun _ _ => false, rfl⟩
  · exact ⟨⟨0,hn⟩, fun _ _ => true, rfl⟩
  · exact ⟨_, _, bitDesc v⟩
  · exact ⟨_, _, sameDesc j⟩
  · exact ⟨_, _, nsameDesc j⟩

theorem cntSelf {ι : Type} [Fintype ι] (W : ι → X n) (i : ι) : 1 ≤ cnt W (W i) :=
  Finset.card_pos.mpr ⟨i, by simp⟩

theorem validOfBal {π ι : Type} [Fintype π] [Fintype ι] (hn : 0 < n) (D H t : ℕ) (hD : D = H + 2)
    (h2 : 2 ≤ H) (σ : π → Fin n → Bool) (hs : balanced σ H) (hcard : 2*H ≤ Fintype.card π)
    (sv : ι → Fin n → Bool) (bal : balanced sv (2*t)) :
    validV (t*D) (fun x => t * baseW D σ x + cnt (fun i => mx (sv i)) x) := by
  rw [validIff]
  · constructor
    · intro f hf g hg ne
      obtain ⟨j,ψ,hψ,rfl⟩ := needDesc f hf
      obtain ⟨k,ψ',-,rfl⟩ := needDesc g hg
      exact suff D H t hD h2 σ hs hcard sv bal j k ψ ψ' hψ ne
    · intro f hf g hg
      have ne := needNotRaw f hf g hg
      obtain ⟨j,ψ,hψ,rfl⟩ := needDesc f hf
      obtain ⟨k,ψ',rfl⟩ := rawDesc hn g hg
      exact suff D H t hD h2 σ hs hcard sv bal j k ψ ψ' hψ ne
  · have : D ≤ baseW D σ ∅ := by
      have := cntSelf (fun _ : Unit => (∅ : X n)) ()
      unfold baseW
      nlinarith
    exact le_trans (Nat.mul_le_mul_left t this) (Nat.le_add_right _ _)
  · intro j
    have : D ≤ baseW D σ (Bj j) := by
      have := cntSelf (fun l : Fin n => Bj l) j
      unfold baseW
      nlinarith
    exact le_trans (Nat.mul_le_mul_left t this) (Nat.le_add_right _ _)

end
end PEqualNP.Outside.L_meta_60335_aux

namespace PEqualNP.Outside.L_meta_60335_aux
open PEqualNP GraphInversionSeeds

noncomputable section
variable {n : ℕ}

def ozf (j : Fin n) : X n → Bool := ev j (fun a b => a && !b)
def zof (j : Fin n) : X n → Bool := ev j (fun a b => !a && b)
def zf : X n → Bool := fun _ => false

theorem ozNeed (j : Fin n) : ozf j ∈ needV n := by
  unfold needV
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  refine Or.inl (Or.inr ⟨j, ?_⟩)
  funext x; simp [ozf, ev, negVeq, bitVeq]

theorem zoNeed (j : Fin n) : zof j ∈ needV n := by
  unfold needV
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  refine Or.inr ⟨j, ?_⟩
  funext x; simp [zof, ev, negVeq, bitVeq]

theorem zfRaw : (zf : X n → Bool) ∈ rawV n := by
  unfold rawV
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))

theorem ozNeZo (j k : Fin n) : ozf j ≠ zof k := by
  intro h
  have := congrFun h (mx (fun _ => true))
  simp [ozf, zof, evMx] at this

theorem ozInj (j k : Fin n) (jk : j ≠ k) : ozf j ≠ ozf k := by
  intro h
  have := congrFun h (mx (twoPt j true false))
  simp [ozf, evMx, twoPt, Ne.symm jk] at this

theorem zoInj (j k : Fin n) (jk : j ≠ k) : zof j ≠ zof k := by
  intro h
  have := congrFun h (mx (twoPt j false true))
  simp [zof, evMx, twoPt, Ne.symm jk] at this

def exactBal {π : Type} [Fintype π] (σ : π → Fin n → Bool) (H : ℕ) : Prop :=
  (∀ j c, (Finset.univ.filter (fun a => σ a j = c)).card = H) ∧
  ∀ j k, j ≠ k → ∀ c, (Finset.univ.filter (fun a => xor (σ a j) (σ a k) = c)).card = H

theorem balOfExact {π : Type} [Fintype π] (σ : π → Fin n → Bool) (H : ℕ) (h : exactBal σ H) :
    balanced σ H :=
  ⟨fun j c => (h.1 j c).ge, fun j k jk c => (h.2 j k jk c).ge⟩

theorem baseMarg {π : Type} [Fintype π] (D : ℕ) (σ : π → Fin n → Bool) (f g : X n → Bool)
    (P : (Fin n → Bool) → Prop) [DecidablePred P]
    (h0 : f ∅ = g ∅) (hB : ∀ l, f (Bj l) = g (Bj l)) (hM : ∀ s, f (mx s) ≠ g (mx s) ↔ P s) :
    marg (baseW D σ) f g = (Finset.univ.filter (fun a => P (σ a))).card := by
  rw [margBase]
  have e1 : Finset.univ.filter (fun l => f (Bj l) ≠ g (Bj l)) = ∅ := by
    ext l; simp [hB l]
  have e2 : Finset.univ.filter (fun a => f (mx (σ a)) ≠ g (mx (σ a))) =
      Finset.univ.filter (fun a => P (σ a)) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hM _
  rw [e1, e2, if_neg (by simpa using h0)]
  simp

theorem margSymm (e : X n → ℕ) (f g : X n → Bool) : marg e f g = marg e g f := by
  unfold marg; congr 1; ext x; simp [eq_comm]

theorem baseOK {π : Type} [Fintype π] (D t : ℕ) (σ : π → Fin n → Bool) (e : X n → ℕ) :
    t * D ≤ t * baseW D σ ∅ + e ∅ ∧ ∀ j, t * D ≤ t * baseW D σ (Bj j) + e (Bj j) := by
  constructor
  · have : D ≤ baseW D σ ∅ := by
      have := cntSelf (fun _ : Unit => (∅ : X n)) ()
      unfold baseW
      nlinarith
    exact le_trans (Nat.mul_le_mul_left t this) (Nat.le_add_right _ _)
  · intro j
    have : D ≤ baseW D σ (Bj j) := by
      have := cntSelf (fun l : Fin n => Bj l) j
      unfold baseW
      nlinarith
    exact le_trans (Nat.mul_le_mul_left t this) (Nat.le_add_right _ _)

theorem deficits {π : Type} [Fintype π] (D H t : ℕ) (hD : D = H + 2) (σ : π → Fin n → Bool)
    (hs : exactBal σ H) (e : X n → ℕ) (hv : validV (t*D) (fun x => t * baseW D σ x + e x)) :
    (∀ j, 2*t ≤ marg e (ozf j) zf) ∧ (∀ j, 2*t ≤ marg e (zof j) zf) ∧
    (∀ j k, j ≠ k → 2*t ≤ marg e (ozf j) (ozf k)) ∧
    (∀ j k, j ≠ k → 2*t ≤ marg e (zof j) (zof k)) ∧
    (∀ j k, j ≠ k → 2*t ≤ marg e (ozf j) (zof k)) := by
  obtain ⟨b1,b2⟩ := baseOK D t σ e
  obtain ⟨tt,tr⟩ := (validIff _ _ b1 b2).mp hv
  have split (f g : X n → Bool) : marg (fun x => t * baseW D σ x + e x) f g =
      t * marg (baseW D σ) f g + marg e f g := by
    rw [margAdd, margMul]
  have ozB (j l : Fin n) : ozf j (Bj l) = false := by
    unfold ozf; rw [evB]; split <;> rfl
  have zoB (j l : Fin n) : zof j (Bj l) = false := by
    unfold zof; rw [evB]; split <;> rfl
  have oz0 (j : Fin n) : ozf j ∅ = false := by unfold ozf; rw [evZero]; rfl
  have zo0 (j : Fin n) : zof j ∅ = false := by unfold zof; rw [evZero]; rfl
  have ozM (j : Fin n) (s : Fin n → Bool) : ozf j (mx s) = s j := by
    unfold ozf; rw [evMx]; cases s j <;> rfl
  have zoM (j : Fin n) (s : Fin n → Bool) : zof j (mx s) = !s j := by
    unfold zof; rw [evMx]; cases s j <;> rfl
  have fin (m : ℕ) (hm : m = H) (y : ℕ) (h : t * D ≤ t * m + y) : 2 * t ≤ y := by
    subst hm; rw [hD] at h; nlinarith
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j
    have h := tr _ (ozNeed j) _ zfRaw
    rw [split, baseMarg D σ _ _ (fun s => s j = true) (by rw [oz0]; rfl)
      (fun l => by rw [ozB]; rfl) (fun s => by simp [ozM, zf])] at h
    exact fin _ (hs.1 j true) _ h
  · intro j
    have h := tr _ (zoNeed j) _ zfRaw
    rw [split, baseMarg D σ _ _ (fun s => s j = false) (by rw [zo0]; rfl)
      (fun l => by rw [zoB]; rfl) (fun s => by simp [zoM, zf])] at h
    exact fin _ (hs.1 j false) _ h
  · intro j k jk
    have h := tt _ (ozNeed j) _ (ozNeed k) (ozInj j k jk)
    rw [split, baseMarg D σ _ _ (fun s => xor (s j) (s k) = true) (by rw [oz0, oz0])
      (fun l => by rw [ozB, ozB]) (fun s => by rw [ozM, ozM]; cases s j <;> cases s k <;> simp)] at h
    exact fin _ (hs.2 j k jk true) _ h
  · intro j k jk
    have h := tt _ (zoNeed j) _ (zoNeed k) (zoInj j k jk)
    rw [split, baseMarg D σ _ _ (fun s => xor (s j) (s k) = true) (by rw [zo0, zo0])
      (fun l => by rw [zoB, zoB]) (fun s => by rw [zoM, zoM]; cases s j <;> cases s k <;> simp)] at h
    exact fin _ (hs.2 j k jk true) _ h
  · intro j k jk
    have h := tt _ (ozNeed j) _ (zoNeed k) (ozNeZo j k)
    rw [split, baseMarg D σ _ _ (fun s => xor (s j) (s k) = false) (by rw [oz0, zo0])
      (fun l => by rw [ozB, zoB]) (fun s => by rw [ozM, zoM]; cases s j <;> cases s k <;> simp)] at h
    exact fin _ (hs.2 j k jk false) _ h

theorem ozzo (j : Fin n) (x : X n) : ¬ (ozf j x = true ∧ zof j x = true) := by
  unfold ozf zof ev
  cases decide ((j,false) ∈ x) <;> cases decide ((j,true) ∈ x) <;> simp

theorem twoSum (e : X n → ℕ) (j : Fin n) : marg e (ozf j) zf + marg e (zof j) zf ≤ ∑ x, e x := by
  unfold marg
  rw [← Finset.sum_union]
  · exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact ozzo j x ⟨by simpa [zf] using h1, by simpa [zf] using h2⟩

end
end PEqualNP.Outside.L_meta_60335_aux

namespace PEqualNP.Outside.L_meta_60335_aux
open PEqualNP GraphInversionSeeds

noncomputable section
variable {n : ℕ}

theorem distCount {ι : Type} [Fintype ι] (F : ι → X n → Bool) (e : X n → ℕ)
    (hd : ∀ a b, a ≠ b → 2 ≤ marg e (F a) (F b)) (x0 : X n) (h0 : 0 < e x0) :
    Fintype.card ι ≤ 2^((∑ x, e x) - 1) := by
  classical
  let e' : X n → ℕ := fun x => if x = x0 then e x - 1 else e x
  have pt : ∀ x, e x = e' x + (if x = x0 then 1 else 0) := by
    intro x; by_cases h : x = x0
    · subst h; simp [e']; omega
    · simp [e', h]
  have tot : (∑ x, e x) = (∑ x, e' x) + 1 := by
    rw [Finset.sum_congr rfl (fun x _ => pt x), Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have md : ∀ f g, marg e f g ≤ marg e' f g + 1 := by
    intro f g
    unfold marg
    rw [Finset.sum_congr rfl (fun x _ => pt x), Finset.sum_add_distrib, Finset.sum_ite_eq']
    split <;> simp
  let S := {x : X n // 0 < e' x}
  let ρ : ι → (S → Bool) := fun a x => F a x.1
  have inj : Function.Injective ρ := by
    intro a b hab
    by_contra ne
    have h1 := hd a b ne
    have h2 := md (F a) (F b)
    have pos : 0 < marg e' (F a) (F b) := by omega
    unfold marg at pos
    obtain ⟨x,hx,px⟩ := Finset.exists_lt_of_sum_lt (show (Finset.univ.filter (fun x => F a x ≠ F b x)).sum
      (fun _ => 0) < _ by simpa using pos)
    have := congrFun hab ⟨x,px⟩
    exact (Finset.mem_filter.mp hx).2 this
  have c1 := Fintype.card_le_of_injective ρ inj
  rw [Fintype.card_fun, Fintype.card_bool] at c1
  have c2 : Fintype.card S ≤ ∑ x, e' x := by
    rw [Fintype.card_subtype]
    calc (Finset.univ.filter (fun x => 0 < e' x)).card
        = ∑ x ∈ Finset.univ.filter (fun x => 0 < e' x), 1 := by simp
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x => 0 < e' x), e' x :=
          Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
      _ ≤ ∑ x, e' x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  calc Fintype.card ι ≤ 2 ^ Fintype.card S := c1
    _ ≤ 2 ^ (∑ x, e' x) := Nat.pow_le_pow_right (by norm_num) c2
    _ = 2 ^ ((∑ x, e x) - 1) := by rw [tot]; simp

def fam (j : Option (Fin n × Bool)) : X n → Bool :=
  match j with
  | none => zf
  | some (j, true) => ozf j
  | some (j, false) => zof j

theorem ozzoMarg (e : X n → ℕ) (j : Fin n) : marg e (ozf j) zf ≤ marg e (ozf j) (zof j) := by
  unfold marg
  apply Finset.sum_le_sum_of_subset
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, zf] at hx ⊢
  intro h
  have := ozzo j x
  cases hh : ozf j x <;> simp_all

theorem zoozMarg (e : X n → ℕ) (j : Fin n) : marg e (zof j) zf ≤ marg e (ozf j) (zof j) := by
  unfold marg
  apply Finset.sum_le_sum_of_subset
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, zf] at hx ⊢
  intro h
  have := ozzo j x
  cases hh : zof j x <;> simp_all

theorem lowOne (r : ℕ) (hr : 1 ≤ r) (hn : n + 1 = 2^r) (e : X n → ℕ)
    (d : (∀ j, 2 ≤ marg e (ozf j) zf) ∧ (∀ j, 2 ≤ marg e (zof j) zf) ∧
      (∀ j k, j ≠ k → 2 ≤ marg e (ozf j) (ozf k)) ∧
      (∀ j k, j ≠ k → 2 ≤ marg e (zof j) (zof k)) ∧
      (∀ j k, j ≠ k → 2 ≤ marg e (ozf j) (zof k))) : r + 2 ≤ ∑ x, e x := by
  obtain ⟨d1,d2,d3,d4,d5⟩ := d
  have npos : 0 < n := by
    have : 2 ≤ 2^r := by
      calc 2 = 2^1 := by norm_num
        _ ≤ 2^r := Nat.pow_le_pow_right (by norm_num) hr
    omega
  have hd : ∀ a b, a ≠ b → 2 ≤ marg e (fam a) (fam b) := by
    intro a b ne
    rcases a with _|⟨j,_|_⟩ <;> rcases b with _|⟨k,_|_⟩
    · exact absurd rfl ne
    · rw [margSymm]; exact d2 k
    · rw [margSymm]; exact d1 k
    · exact d2 j
    · by_cases jk : j = k
      · subst jk; exact absurd rfl ne
      · exact d4 j k jk
    · by_cases jk : j = k
      · subst jk; rw [margSymm]; exact le_trans (d1 j) (ozzoMarg e j)
      · rw [margSymm]; exact d5 k j (Ne.symm jk)
    · exact d1 j
    · by_cases jk : j = k
      · subst jk; exact le_trans (d1 j) (ozzoMarg e j)
      · exact d5 j k jk
    · by_cases jk : j = k
      · subst jk; exact absurd rfl ne
      · exact d3 j k jk
  have pos := d1 ⟨0,npos⟩
  unfold marg at pos
  have lt0 : (Finset.univ.filter (fun x => ozf ⟨0,npos⟩ x ≠ zf x)).sum (fun _ => 0) <
      (Finset.univ.filter (fun x => ozf ⟨0,npos⟩ x ≠ zf x)).sum e := by
    rw [Finset.sum_const_zero]; omega
  obtain ⟨x0,-,px⟩ := Finset.exists_lt_of_sum_lt lt0
  have c := distCount fam e hd x0 px
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at c
  by_contra! lt
  have : (∑ x, e x) - 1 ≤ r := by omega
  have := le_trans c (Nat.pow_le_pow_right (by norm_num) this)
  have : 2 ≤ 2^r := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^r := Nat.pow_le_pow_right (by norm_num) hr
  omega

end
end PEqualNP.Outside.L_meta_60335_aux

namespace PEqualNP.Outside.L_meta_60335_aux
open PEqualNP GraphInversionSeeds

noncomputable section
variable {n : ℕ}

theorem signSum (e : X n → ℕ) (P : X n → Prop) [DecidablePred P] :
    (∑ x, (e x : ℚ) * (if P x then 1 else -1)) =
      (((Finset.univ.filter P).sum e : ℕ) : ℚ) - (((Finset.univ.filter (fun x => ¬ P x)).sum e : ℕ) : ℚ) := by
  push_cast
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  rw [Finset.sum_congr rfl (fun x hx => by rw [if_pos (Finset.mem_filter.mp hx).2]),
    Finset.sum_congr rfl (fun x hx => by rw [if_neg (Finset.mem_filter.mp hx).2] :
      ∀ x ∈ Finset.univ.filter (fun x => ¬ P x), (e x : ℚ) * (if P x then 1 else -1) = (e x : ℚ) * (-1))]
  simp [sub_eq_add_neg, Finset.sum_neg_distrib]

theorem splitSum (e : X n → ℕ) (P : X n → Prop) [DecidablePred P] :
    (Finset.univ.filter P).sum e + (Finset.univ.filter (fun x => ¬ P x)).sum e = ∑ x, e x :=
  Finset.sum_filter_add_sum_filter_not _ _ _

theorem sumSupp (e : X n → ℕ) (P Q : X n → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, 0 < e x → (P x ↔ Q x)) :
    (Finset.univ.filter P).sum e = (Finset.univ.filter Q).sum e := by
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : 0 < e x
  · simp [h x hx]
  · have : e x = 0 := by omega
    simp [this]

def sgn (j : Fin n) (x : X n) : ℚ := if ozf j x = true then 1 else -1

def uu (o : Option (Fin n)) (x : X n) : ℚ :=
  match o with
  | none => 1
  | some j => sgn j x

theorem rankBound (t : ℕ) (ht : 0 < t) (e : X n → ℕ) (hsum : (∑ x, e x) ≤ 4*t)
    (d : (∀ j, 2*t ≤ marg e (ozf j) zf) ∧ (∀ j, 2*t ≤ marg e (zof j) zf) ∧
      (∀ j k, j ≠ k → 2*t ≤ marg e (ozf j) (ozf k)) ∧
      (∀ j k, j ≠ k → 2*t ≤ marg e (zof j) (zof k)) ∧
      (∀ j k, j ≠ k → 2*t ≤ marg e (ozf j) (zof k))) : n + 1 ≤ 4*t := by
  classical
  obtain ⟨d1,d2,d3,-,d5⟩ := d
  by_cases npos : n = 0
  · omega
  have tot : (∑ x, e x) = 4*t := by
    have := twoSum e ⟨0, Nat.pos_of_ne_zero npos⟩
    have := d1 ⟨0, Nat.pos_of_ne_zero npos⟩
    have := d2 ⟨0, Nat.pos_of_ne_zero npos⟩
    omega
  have A (j : Fin n) : marg e (ozf j) zf = 2*t := by
    have := twoSum e j; have := d1 j; have := d2 j; omega
  have supp (x : X n) (hx : 0 < e x) (j : Fin n) : zof j x = !ozf j x := by
    by_contra hne
    have both : ozf j x = false ∧ zof j x = false := by
      have := ozzo j x
      cases h1 : ozf j x <;> cases h2 : zof j x <;> simp_all
    have := twoSum e j
    have hA := d1 j
    have hB := d2 j
    unfold marg at this hA hB
    rw [← Finset.sum_union (by
      rw [Finset.disjoint_filter]; intro y _ h1 h2
      exact ozzo j y ⟨by simpa [zf] using h1, by simpa [zf] using h2⟩)] at this
    have sub : insert x (Finset.univ.filter (fun y => ozf j y ≠ zf y) ∪
        Finset.univ.filter (fun y => zof j y ≠ zf y)) ⊆ Finset.univ := Finset.subset_univ _
    have nm : x ∉ (Finset.univ.filter (fun y => ozf j y ≠ zf y) ∪
        Finset.univ.filter (fun y => zof j y ≠ zf y)) := by
      simp [zf, both.1, both.2]
    have le := Finset.sum_le_sum_of_subset sub (f := e)
    rw [Finset.sum_insert nm] at le
    have hu := Finset.sum_union (f := e) (show Disjoint (Finset.univ.filter (fun y => ozf j y ≠ zf y))
        (Finset.univ.filter (fun y => zof j y ≠ zf y)) by
      rw [Finset.disjoint_filter]; intro y _ h1 h2
      exact ozzo j y ⟨by simpa [zf] using h1, by simpa [zf] using h2⟩)
    have hA' : 2*t ≤ ∑ y ∈ Finset.univ.filter (fun y => ozf j y ≠ zf y), e y := hA
    have hB' : 2*t ≤ ∑ y ∈ Finset.univ.filter (fun y => zof j y ≠ zf y), e y := hB
    omega
  have ozT (j : Fin n) : (Finset.univ.filter (fun x => ozf j x = true)).sum e = 2*t := by
    rw [← A j]; unfold marg; congr 1; ext x; simp [zf]
  have ozF (j : Fin n) : (Finset.univ.filter (fun x => ¬ ozf j x = true)).sum e = 2*t := by
    have := splitSum e (fun x => ozf j x = true)
    rw [ozT] at this; omega
  have eqNe (j k : Fin n) (jk : j ≠ k) :
      (Finset.univ.filter (fun x => ozf j x = ozf k x)).sum e = 2*t ∧
      (Finset.univ.filter (fun x => ¬ ozf j x = ozf k x)).sum e = 2*t := by
    have h3 := d3 j k jk
    have h5 := d5 j k jk
    have hne : marg e (ozf j) (ozf k) = (Finset.univ.filter (fun x => ¬ ozf j x = ozf k x)).sum e := rfl
    have heq : marg e (ozf j) (zof k) = (Finset.univ.filter (fun x => ozf j x = ozf k x)).sum e := by
      unfold marg
      apply sumSupp
      intro x hx
      rw [supp x hx k]
      cases ozf j x <;> cases ozf k x <;> simp
    have sp := splitSum e (fun x => ozf j x = ozf k x)
    rw [hne] at h3
    rw [heq] at h5
    omega
  let G (o o' : Option (Fin n)) : ℚ := ∑ x, (e x : ℚ) * (uu o x * uu o' x)
  have Gval (o o' : Option (Fin n)) : G o o' = if o = o' then (4*t : ℚ) else 0 := by
    have sq (x : X n) (o : Option (Fin n)) : uu o x * uu o x = 1 := by
      rcases o with _|j
      · simp [uu]
      · simp only [uu, sgn]; split <;> norm_num
    by_cases h : o = o'
    · subst h
      simp only [G, sq, mul_one, if_true]
      rw [← Nat.cast_sum, tot]; norm_num
    rw [if_neg h]
    rcases o with _|j <;> rcases o' with _|k
    · exact absurd rfl h
    · simp only [G, uu, one_mul, sgn]
      rw [signSum, ozT, ozF]; ring
    · simp only [G, uu, mul_one, sgn]
      rw [signSum, ozT, ozF]; ring
    · have jk : j ≠ k := fun e => h (by rw [e])
      have prod (x : X n) : uu (some j) x * uu (some k) x = if ozf j x = ozf k x then 1 else -1 := by
        simp only [uu, sgn]
        cases ozf j x <;> cases ozf k x <;> norm_num
      simp only [G, prod]
      rw [signSum, (eqNe j k jk).1, (eqNe j k jk).2]; ring
  let S := {x : X n // 0 < e x}
  let Φ : (Option (Fin n) → ℚ) →ₗ[ℚ] (S → ℚ) :=
    { toFun := fun c x => ∑ o, c o * uu o x.1
      map_add' := by
        intro a b; funext x; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a b; funext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro o _; ring }
  have inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    funext o'
    have key (x : X n) : (e x : ℚ) * uu o' x * (∑ o, c o * uu o x) = 0 := by
      by_cases hx : 0 < e x
      · have := congrFun hc ⟨x,hx⟩
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
        rw [this]; ring
      · have : e x = 0 := by omega
        simp [this]
    have total : (∑ x, (e x : ℚ) * uu o' x * (∑ o, c o * uu o x)) = ∑ o, c o * G o' o := by
      simp only [G, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro o _
      apply Finset.sum_congr rfl; intro x _
      ring
    rw [Finset.sum_eq_zero (fun x _ => key x)] at total
    simp only [Gval, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at total
    have tq : (0 : ℚ) < 4 * t := by positivity
    have : c o' = 0 := by
      rcases mul_eq_zero.mp total.symm with h|h
      · exact h
      · exact absurd h (ne_of_gt tq)
    simpa using this
  have fr := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_option, Fintype.card_fin] at fr
  have c2 : Fintype.card S ≤ ∑ x, e x := by
    rw [Fintype.card_subtype]
    calc (Finset.univ.filter (fun x => 0 < e x)).card
        = ∑ x ∈ Finset.univ.filter (fun x => 0 < e x), 1 := by simp
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x => 0 < e x), e x :=
          Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
      _ ≤ ∑ x, e x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  omega

end
end PEqualNP.Outside.L_meta_60335_aux

namespace PEqualNP.Outside.L_meta_60335_aux
open PEqualNP GraphInversionSeeds

noncomputable section

theorem z2cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

theorem halfCount (r : ℕ) (c : Fin r → ZMod 2) (hc : c ≠ 0) (b : ZMod 2) :
    2 * (Finset.univ.filter (fun a : Fin r → ZMod 2 => dotProduct c a = b)).card = 2^r := by
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h; exact hc (funext h)
  have ci : c i = 1 := by rcases z2cases (c i) with h|h <;> simp_all
  let τ : (Fin r → ZMod 2) ≃ (Fin r → ZMod 2) := Equiv.addRight (Pi.single i 1)
  have flip (a : Fin r → ZMod 2) : dotProduct c (τ a) = dotProduct c a + 1 := by
    simp [τ, dotProduct_add, ci]
  have same (b : ZMod 2) : (Finset.univ.filter (fun a : Fin r → ZMod 2 => dotProduct c a = b)).card =
      (Finset.univ.filter (fun a : Fin r → ZMod 2 => dotProduct c a = b + 1)).card := by
    apply Finset.card_bij (fun a _ => τ a)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [flip, ha]
    · intro a _ b _ h; exact τ.injective h
    · intro y hy
      refine ⟨τ.symm y, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have := flip (τ.symm y)
      rw [Equiv.apply_symm_apply, hy] at this
      have h2 : dotProduct c (τ.symm y) = b := by
        have : dotProduct c (τ.symm y) + 1 + 1 = b + 1 + 1 := by rw [← this]
        simpa [add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl] using this
      exact h2
  have total : (Finset.univ.filter (fun a : Fin r → ZMod 2 => dotProduct c a = 0)).card +
      (Finset.univ.filter (fun a : Fin r → ZMod 2 => dotProduct c a = 1)).card = 2^r := by
    rw [← Finset.card_union_of_disjoint]
    · have : Finset.univ.filter (fun a : Fin r → ZMod 2 => dotProduct c a = 0) ∪
          Finset.univ.filter (fun a : Fin r → ZMod 2 => dotProduct c a = 1) = Finset.univ := by
        ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact z2cases _
      rw [this, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    · rw [Finset.disjoint_filter]; intro a _ h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
  have s0 := same 0
  simp only [zero_add] at s0
  rcases z2cases b with rfl|rfl
  · omega
  · omega

def sig (r : ℕ) {n : ℕ} (ε : Fin n → (Fin r → ZMod 2)) (a : Fin r → ZMod 2) (j : Fin n) : Bool :=
  decide (dotProduct (ε j) a = 0)

theorem sigExact (r : ℕ) (hr : 1 ≤ r) {n : ℕ} (ε : Fin n → (Fin r → ZMod 2)) (hne : ∀ j, ε j ≠ 0)
    (hinj : Function.Injective ε) : exactBal (sig r ε) (2^(r-1)) := by
  have pw : 2^r = 2 * 2^(r-1) := by
    rw [← pow_succ']; congr 1; omega
  constructor
  · intro j c
    have h := halfCount r (ε j) (hne j) (if c then 0 else 1)
    have eq : Finset.univ.filter (fun a => sig r ε a j = c) =
        Finset.univ.filter (fun a => dotProduct (ε j) a = if c then 0 else 1) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sig]
      rcases z2cases (dotProduct (ε j) a) with hd|hd <;> cases c <;> simp [hd]
    rw [eq]; omega
  · intro j k jk c
    have dne : ε j + ε k ≠ 0 := by
      intro h
      apply jk; apply hinj
      funext i
      have := congrFun h i
      simp only [Pi.add_apply, Pi.zero_apply] at this
      rcases z2cases (ε j i) with h1|h1 <;> rcases z2cases (ε k i) with h2|h2 <;>
        simp_all <;> exact absurd this (by decide)
    have h := halfCount r (ε j + ε k) dne (if c then 1 else 0)
    have eq : Finset.univ.filter (fun a => xor (sig r ε a j) (sig r ε a k) = c) =
        Finset.univ.filter (fun a => dotProduct (ε j + ε k) a = if c then 1 else 0) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sig, add_dotProduct]
      rcases z2cases (dotProduct (ε j) a) with h1|h1 <;> rcases z2cases (dotProduct (ε k) a) with h2|h2 <;>
        cases c <;> simp [h1, h2] <;> decide
    rw [eq]; omega

def codeRow (r : ℕ) {n : ℕ} (ε : Fin n → (Fin r → ZMod 2)) (ρ : Fin r ⊕ Bool) (j : Fin n) : Bool :=
  match ρ with
  | Sum.inl i => decide (ε j i = 1)
  | Sum.inr false => decide (∑ i, ε j i = 1)
  | Sum.inr true => false

def pat (r : ℕ) (d : Fin r → ZMod 2) (ρ : Fin r ⊕ Bool) : Bool :=
  match ρ with
  | Sum.inl i => decide (d i = 1)
  | Sum.inr false => decide (∑ i, d i = 1)
  | Sum.inr true => false

theorem sumWeight (r : ℕ) (d : Fin r → ZMod 2) :
    (∑ i, d i) = ((Finset.univ.filter (fun i => d i = 1)).card : ZMod 2) := by
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rcases z2cases (d i) with h|h <;> simp [h]

theorem patCount (r : ℕ) (hr : 2 ∣ r) (d : Fin r → ZMod 2) (hd : d ≠ 0) (c : Bool) :
    2 ≤ (Finset.univ.filter (fun ρ => pat r d ρ = c)).card := by
  let W := (Finset.univ.filter (fun i => d i = 1)).card
  have W1 : 1 ≤ W := by
    obtain ⟨i,hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra! h; exact hd (funext h)
    have : d i = 1 := by rcases z2cases (d i) with h|h <;> simp_all
    exact Finset.card_pos.mpr ⟨i, by simp [this]⟩
  have Wr : W ≤ r := by
    have := Finset.card_le_univ (Finset.univ.filter (fun i => d i = 1))
    simpa using this
  have par : (∑ i, d i = 1) ↔ W % 2 = 1 := by
    rw [sumWeight]
    rw [← ZMod.natCast_mod W 2]
    have : W % 2 < 2 := Nat.mod_lt _ (by norm_num)
    interval_cases h : W % 2 <;> simp
  have split : (Finset.univ.filter (fun ρ => pat r d ρ = c)).card =
      (Finset.univ.filter (fun i => decide (d i = 1) = c)).card +
      (if decide (∑ i, d i = 1) = c then 1 else 0) + (if false = c then 1 else 0) := by
    have s1 : (∑ i, if pat r d (Sum.inl i) = c then 1 else 0) =
        (Finset.univ.filter (fun i => decide (d i = 1) = c)).card := by
      rw [Finset.card_filter]; rfl
    have s2 : pat r d (Sum.inr false) = decide (∑ i, d i = 1) := rfl
    have s3 : pat r d (Sum.inr true) = false := rfl
    rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_bool, s1, s2, s3]
    omega
  have notW : (Finset.univ.filter (fun i => decide (d i = 1) = false)).card = r - W := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => d i = 1)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    have e2 : Finset.univ.filter (fun i => decide (d i = 1) = false) =
        Finset.univ.filter (fun i => ¬ d i = 1) := by ext i; simp
    rw [e2]; omega
  have yesW : (Finset.univ.filter (fun i => decide (d i = 1) = true)).card = W := by
    simp [W]
  rw [split]
  obtain ⟨q,hq⟩ := hr
  cases c
  · rw [notW]
    by_cases hW : W = r
    · have : ¬ (∑ i, d i = 1) := by rw [par, hW, hq]; omega
      simp [this]
      all_goals omega
    · split <;> simp <;> omega
  · rw [yesW]
    by_cases hW : W = 1
    · have : (∑ i, d i = 1) := by rw [par, hW]
      simp [this]
      all_goals omega
    · split <;> simp <;> omega

theorem codeBal (r : ℕ) (hr : 2 ∣ r) {n : ℕ} (ε : Fin n → (Fin r → ZMod 2)) (hne : ∀ j, ε j ≠ 0)
    (hinj : Function.Injective ε) : balanced (codeRow r ε) (2*1) := by
  have rowPat (j : Fin n) (ρ : Fin r ⊕ Bool) : codeRow r ε ρ j = pat r (ε j) ρ := by
    rcases ρ with i|_|_ <;> rfl
  have xorPat (j k : Fin n) (ρ : Fin r ⊕ Bool) :
      xor (codeRow r ε ρ j) (codeRow r ε ρ k) = pat r (ε j + ε k) ρ := by
    rcases ρ with i|_|_
    · simp only [codeRow, pat, Pi.add_apply]
      rcases z2cases (ε j i) with h1|h1 <;> rcases z2cases (ε k i) with h2|h2 <;> simp [h1, h2] <;> decide
    · simp only [codeRow, pat, Pi.add_apply, Finset.sum_add_distrib]
      rcases z2cases (∑ i, ε j i) with h1|h1 <;> rcases z2cases (∑ i, ε k i) with h2|h2 <;>
        simp [h1, h2] <;> decide
    · rfl
  constructor
  · intro j c
    simp only [rowPat]
    exact patCount r hr (ε j) (hne j) c
  · intro j k jk c
    simp only [xorPat]
    have dne : ε j + ε k ≠ 0 := by
      intro h
      apply jk; apply hinj
      funext i
      have := congrFun h i
      simp only [Pi.add_apply, Pi.zero_apply] at this
      rcases z2cases (ε j i) with h1|h1 <;> rcases z2cases (ε k i) with h2|h2 <;>
        simp_all <;> exact absurd this (by decide)
    exact patCount r hr _ dne c

def copyRow {π : Type} {n : ℕ} (σ : π → Fin n → Bool) (u : ℕ) (x : π × Fin u) : Fin n → Bool := σ x.1

theorem copyBal {π : Type} [Fintype π] {n : ℕ} (σ : π → Fin n → Bool) (H u : ℕ) (h : exactBal σ H) :
    balanced (copyRow σ u) (H*u) := by
  have cnt (P : π → Prop) [DecidablePred P] :
      (Finset.univ.filter (fun x : π × Fin u => P x.1)).card = (Finset.univ.filter P).card * u := by
    rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _; split <;> simp
  constructor
  · intro j c
    show H*u ≤ (Finset.univ.filter (fun x : π × Fin u => σ x.1 j = c)).card
    rw [cnt (fun a => σ a j = c), h.1 j c]
  · intro j k jk c
    show H*u ≤ (Finset.univ.filter (fun x : π × Fin u => xor (σ x.1 j) (σ x.1 k) = c)).card
    rw [cnt (fun a => xor (σ a j) (σ a k) = c), h.2 j k jk c]

end
end PEqualNP.Outside.L_meta_60335_aux

namespace PEqualNP.Outside.L_meta_60335_aux
open PEqualNP GraphInversionSeeds

noncomputable section

theorem sumCnt {n : ℕ} {ι : Type} [Fintype ι] (W : ι → X n) : (∑ x, cnt W x) = Fintype.card ι := by
  unfold cnt
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := W) (s := Finset.univ) (t := Finset.univ)]
  intro i _; exact Finset.mem_univ _

theorem nonzeroCard (r : ℕ) : Fintype.card {c : Fin r → ZMod 2 // c ≠ 0} = 2^r - 1 := by
  rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem baseSum {n : ℕ} {π : Type} [Fintype π] (D : ℕ) (σ : π → Fin n → Bool) :
    (∑ x, baseW D σ x) = D * 1 + D * n + Fintype.card π := by
  unfold baseW
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sumCnt, sumCnt, sumCnt]
  simp

theorem baseSupp {n : ℕ} {π : Type} [Fintype π] (D : ℕ) (σ : π → Fin n → Bool) :
    (Finset.univ.filter (fun x => 0 < baseW D σ x)).card ≤ 1 + n + Fintype.card π := by
  classical
  have sub : Finset.univ.filter (fun x => 0 < baseW D σ x) ⊆
      insert (∅ : X n) (Finset.univ.image (fun l : Fin n => Bj l) ∪ Finset.univ.image (fun a => mx (σ a))) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    by_contra hn
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      not_or, not_exists] at hn
    have c1 : cnt (fun _ : Unit => (∅ : X n)) x = 0 := by
      unfold cnt; rw [Finset.card_eq_zero]; ext i; simp [Ne.symm hn.1]
    have c2 : cnt (fun l : Fin n => Bj l) x = 0 := by
      unfold cnt; rw [Finset.card_eq_zero]; ext i; simp [hn.2.1 i]
    have c3 : cnt (fun a => mx (σ a)) x = 0 := by
      unfold cnt; rw [Finset.card_eq_zero]; ext i; simp [hn.2.2 i]
    unfold baseW at hx
    rw [c1, c2, c3] at hx
    simp at hx
  refine le_trans (Finset.card_le_card sub) (le_trans (Finset.card_insert_le _ _) ?_)
  have := Finset.card_union_le (Finset.univ.image (fun l : Fin n => Bj l)) (Finset.univ.image (fun a => mx (σ a)))
  have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := fun l => Bj l)
  have h2 := Finset.card_image_le (s := (Finset.univ : Finset π)) (f := fun a => mx (σ a))
  simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
  omega

end
end PEqualNP.Outside.L_meta_60335_aux

open PEqualNP.Outside.L_meta_60335_aux in
theorem PEqualNP.Outside.L_meta_60335 : ∀ m : Nat,
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let p := 2^(2*m)
  let Q := 4*p
  let n := Q-1
  let I := Fin n
  let V := I × Bool
  let X := Finset V
  let bit := fun (v : V) (x : X) => decide (v ∈ x)
  let neg := fun (v : V) (x : X) => !(bit v x)
  let same := fun (j : I) (x : X) => bit (j,false) x == bit (j,true) x
  let raw : Finset (X → Bool) := {fun _ => false, fun _ => true} ∪
    Finset.univ.image bit ∪ Finset.univ.image same ∪ Finset.univ.image (fun j x => !(same j x))
  let need := Finset.univ.image neg ∪
    Finset.univ.image (fun j x => neg (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => bit (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => neg (j,false) x && bit (j,true) x)
  let fits := fun (A : Finset X) (S : Finset V) (g : Nat) =>
    let L := (raw ∪ S.image neg).toList
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ g ∧ ∀ target ∈ need, ∃ t < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun col => col x))).getD t false = target x
  let valid := fun (D : Nat) (w : X → Nat) =>
    ∀ loss : X → Nat, (∑ x, loss x) < D → ∀ (seeds : Finset V) (gates : Nat),
      (fits (Finset.univ.filter (fun x : X => loss x < w x)) seeds gates ↔
        fits Finset.univ seeds gates)
  let D := Q/2+2
  ∃ w : X → Nat,
    ((Finset.univ : Finset X).filter (fun x => 0 < w x)).card ≤ 2*Q ∧
    (∑ x, w x) = Q*(D+1) ∧
    let afford := fun (t k : Nat) => ∃ e : X → Nat, (∑ x, e x) ≤ k ∧
      valid (t*D) (fun x => t*w x+e x)
    (∀ k, afford 1 k ↔ 2*m+4 ≤ k) ∧
    (∀ t k, 0 < t → afford t k → 4*t ≤ k) ∧
    (∀ t, 0 < t → t < p → ¬afford t (4*t)) ∧
    ∀ u, 0 < u → afford (p*u) (4*(p*u)) := by
  intro m
  intro p Q n I V X bit neg same raw need fits valid D
  have hp : 1 ≤ p := Nat.one_le_two_pow
  let r := 2*m+2
  have hQ : 2^r = Q := by
    show 2^(2*m+2) = 4*2^(2*m)
    rw [pow_add]; ring
  have hn1 : n + 1 = 2^r := by
    rw [hQ]; show 4*p-1+1 = 4*p; omega
  have hr : 1 ≤ r := by omega
  have hH : 2^(r-1) = 2*p := by
    show 2^(2*m+2-1) = 2*2^(2*m)
    rw [show 2*m+2-1 = 2*m+1 by omega, pow_succ]; ring
  have hD : D = 2*p + 2 := by show 4*p/2+2 = 2*p+2; omega
  have hnpos : 0 < n := by show 0 < 4*p-1; omega
  have card0 : Fintype.card (Fin n) = Fintype.card {c : Fin r → ZMod 2 // c ≠ 0} := by
    rw [nonzeroCard, Fintype.card_fin]; omega
  let ε : Fin n ≃ {c : Fin r → ZMod 2 // c ≠ 0} := Fintype.equivOfCardEq card0
  let εf : Fin n → (Fin r → ZMod 2) := fun j => (ε j).1
  have hne : ∀ j, εf j ≠ 0 := fun j => (ε j).2
  have hinj : Function.Injective εf := fun a b h => ε.injective (Subtype.ext h)
  let σ := sig r εf
  have hs : exactBal σ (2*p) := hH ▸ sigExact r hr εf hne hinj
  have hcardπ : Fintype.card (Fin r → ZMod 2) = 4*p := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, hQ]
  have deff : ∀ t (e : X → ℕ), valid (t*D) (fun x => t * baseW D σ x + e x) →
      (∀ j, 2*t ≤ marg e (ozf j) zf) ∧ (∀ j, 2*t ≤ marg e (zof j) zf) ∧
      (∀ j k, j ≠ k → 2*t ≤ marg e (ozf j) (ozf k)) ∧
      (∀ j k, j ≠ k → 2*t ≤ marg e (zof j) (zof k)) ∧
      (∀ j k, j ≠ k → 2*t ≤ marg e (ozf j) (zof k)) :=
    fun t e hv => deficits D (2*p) t hD σ hs e hv
  have good : ∀ t {ι : Type} [Fintype ι] (sv : ι → Fin n → Bool), balanced sv (2*t) →
      valid (t*D) (fun x => t * baseW D σ x + cnt (fun i => mx (sv i)) x) :=
    fun t _ _ sv bal => validOfBal hnpos D (2*p) t hD (by omega) σ (balOfExact σ _ hs)
      (by rw [hcardπ]; omega) sv bal
  refine ⟨baseW D σ, ?_, ?_, ?_⟩
  · have := baseSupp D σ
    rw [hcardπ] at this
    convert le_trans this (by show 1 + (4*p-1) + 4*p ≤ 2*(4*p); omega) using 2
    ext x; simp
  · rw [baseSum, hcardπ]
    show D * 1 + D * (4*p-1) + 4*p = 4*p*(D+1)
    have : D * 1 + D * (4*p-1) = D * (4*p) := by
      rw [← Nat.mul_add]; congr 1; omega
    rw [this]; ring
  intro afford
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    constructor
    · rintro ⟨e, he, hv⟩
      have d := deff 1 e hv
      simp only [Nat.mul_one] at d
      have h1 : 2*m+4 ≤ ∑ x, e x := lowOne r hr hn1 e d
      exact le_trans h1 he
    · intro hk
      refine ⟨cnt (fun ρ => mx (codeRow r εf ρ)), ?_, ?_⟩
      · rw [sumCnt]; simp; omega
      · exact good 1 (codeRow r εf) (codeBal r ⟨m+1, by omega⟩ εf hne hinj)
  · rintro t k ht ⟨e, he, hv⟩
    have d := deff t e hv
    have h1 := twoSum e ⟨0, hnpos⟩
    have h2 := d.1 ⟨0, hnpos⟩
    have h3 := d.2.1 ⟨0, hnpos⟩
    have h4 : 4*t ≤ ∑ x, e x := le_trans (by omega) h1
    exact le_trans h4 he
  · rintro t ht htp ⟨e, he, hv⟩
    have := rankBound t ht e he (deff t e hv)
    have : n + 1 = 4*p := by rw [hn1, hQ]
    omega
  · intro u hu
    refine ⟨cnt (fun x => mx (copyRow σ u x)), ?_, ?_⟩
    · rw [sumCnt, Fintype.card_prod, hcardπ, Fintype.card_fin]; ring_nf; exact le_refl _
    · have b := copyBal σ (2*p) u hs
      rw [show 2*p*u = 2*(p*u) by ring] at b
      exact good (p*u) (copyRow σ u) b
