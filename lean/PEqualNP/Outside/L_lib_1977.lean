import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1977

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open scoped BigOperators

abbrev Bank (n : ℕ) := Bool → Fin n → Finset (Fin n)

def Fits {n : ℕ} (M : Bank n) : Prop :=
  ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)

lemma fits_iff {n : ℕ} (M : Bank n) (hd : ∀ b i, i ∈ M b i) :
    Fits M ↔ ∀ i z, i ≠ z → i ∈ M true z ∨ z ∈ M false i := by
  constructor
  · intro h i z hn
    obtain ⟨j, hj, hj', he⟩ := h i z hn
    by_cases hi : j = i
    · exact Or.inl (hi ▸ hj')
    · have hz : j = z := by by_contra hz; exact hi (he.mpr hz)
      exact Or.inr (hz ▸ hj)
  · intro h i z hn
    rcases h i z hn with hi | hz
    · exact ⟨i, hd false i, hi, by simp [hn]⟩
    · exact ⟨z, hz, hd true z, by simp [Ne.symm hn]⟩

def matrix {n : ℕ} (M : Bank n) (b : Bool) (i j : Fin n) : ℕ :=
  if j ≠ i ∧ j ∈ M b i then 1 else 0

lemma matrix_sum {n : ℕ} (M : Bank n) (b : Bool) (i : Fin n)
    (hi : i ∈ M b i) : ∑ j, matrix M b i j = (M b i).card - 1 := by
  classical
  have hfilter : (Finset.univ.filter fun j => j ≠ i ∧ j ∈ M b i) = (M b i).erase i := by
    ext j
    simp
  simp only [matrix, ← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem hi]
  rfl

lemma saturated {n d : ℕ} (M : Bank n) (hn : n = 2*d+1)
    (hs : ∀ b i, i ∈ M b i ∧ (M b i).card ≤ d+1) (hf : Fits M) :
    (∀ b i, (M b i).card = d+1) ∧
      ∀ i j, i ≠ j → matrix M false i j + matrix M true j i = 1 := by
  classical
  let A : Fin n → Fin n → ℕ := fun i j => matrix M false i j + matrix M true j i
  let K : Fin n → Fin n → ℕ := fun i j => if i = j then 0 else 1
  have hK : ∀ i, ∑ j, K i j = n-1 := by
    intro i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have he : ∀ j ∈ Finset.univ.erase i, K i j = 1 := by
      intro j hj
      simp [K, Ne.symm (Finset.ne_of_mem_erase hj)]
    rw [Finset.sum_congr rfl he]
    simp [K, Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hle (i j : Fin n) : K i j ≤ A i j := by
    by_cases hij : i = j
    · simp [K, hij]
    · rcases (fits_iff M (fun b i => (hs b i).1)).mp hf i j hij with h | h
      · simp [K, A, matrix, hij, Ne.symm hij, h]
      · simp [K, A, matrix, hij, Ne.symm hij, h]
  have hrow (b) (i : Fin n) : ∑ j, matrix M b i j ≤ d := by
    rw [matrix_sum M b i (hs b i).1]
    have := (hs b i).2
    omega
  have htot : (∑ i, ∑ j, A i j) ≤ ∑ i, ∑ j, K i j := by
    simp only [A, Finset.sum_add_distrib, hK]
    rw [Finset.sum_comm (f := fun i j => matrix M true j i)]
    have hb (b) : (∑ i, ∑ j, matrix M b i j) ≤ ∑ _i : Fin n, d :=
      Finset.sum_le_sum fun i _ => hrow b i
    have h := Nat.add_le_add (hb false) (hb true)
    have hnd : n-1 = d+d := by omega
    rwa [hnd, Finset.sum_add_distrib]
  have hA (i j : Fin n) : A i j = K i j := by
    have h := Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => ∑ j, K i j) (g := fun i => ∑ j, A i j)
      (fun i _ => Finset.sum_le_sum fun j _ => hle i j)
    have hh := h.mp (Nat.le_antisymm (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => hle i j) htot) i (Finset.mem_univ i)
    exact ((Finset.sum_eq_sum_iff_of_le (fun j _ => hle i j)).mp hh j
      (Finset.mem_univ j)).symm
  have hsum : (∑ i, ∑ j, matrix M false i j) + (∑ i, ∑ j, matrix M true i j) =
      (∑ _i : Fin n, d) + (∑ _i : Fin n, d) := by
    calc
      _ = ∑ i, ∑ j, A i j := by
        simp only [A, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun i j => matrix M true j i)]
      _ = ∑ i, ∑ j, K i j := by simp only [hA]
      _ = _ := by
        have hnd : n-1 = d+d := by omega
        simp only [hK, hnd, Finset.sum_add_distrib]
  have hb (b) : (∑ i, ∑ j, matrix M b i j) ≤ ∑ _i : Fin n, d :=
    Finset.sum_le_sum fun i _ => hrow b i
  refine ⟨?_, fun i j hij => by simpa [A, K, hij] using hA i j⟩
  intro b i
  have hbe : (∑ i, ∑ j, matrix M b i j) = ∑ _i : Fin n, d := by
    cases b
    · have h₁ := hb false
      have h₂ := hb true
      omega
    · have h₁ := hb false
      have h₂ := hb true
      omega
  have hr := (Finset.sum_eq_sum_iff_of_le (fun i _ => hrow b i)).mp hbe i
    (Finset.mem_univ i)
  rw [matrix_sum M b i (hs b i).1] at hr
  have := Finset.card_pos.mpr ⟨i, (hs b i).1⟩
  omega

-- Use the successful singleton probes as the support of each wire.
def orGate (u v : ℕ) : Gate := ⟨GateOp.or, [u,v]⟩

def extend (C : Circuit) (u v : ℕ) : Circuit :=
  ⟨C.gates ++ [orGate u v], C.output⟩

def Good (m h : ℕ) (C : Circuit) (D : ℕ → ℕ) : Prop :=
  (∀ w < m, D w = 0) ∧
  ∀ j < C.size, ∃ u v, gateAt C j = orGate u v ∧
    u < m+j ∧ v < m+j ∧ D (m+j) ≤ h ∧ D u < D (m+j) ∧ D v < D (m+j)

def signature (m : ℕ) (C : Circuit) (w : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun l => (C.wires (List.ofFn (fun i : Fin m => decide (i = l)))).getD w false

def liftLevel (C : Circuit) (m : ℕ) (D : ℕ → ℕ) (k : ℕ) : ℕ → ℕ :=
  fun w => if w = m+C.size then k else D w

lemma wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.size := by
  unfold Circuit.wires Circuit.size
  induction C.gates generalizing x with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons, List.length_nil]
    omega

lemma wires_extend (C : Circuit) (x : List Bool) (u v : ℕ) :
    (extend C u v).wires x =
      C.wires x ++ [((C.wires x).getD u false || (C.wires x).getD v false)] := by
  simp [Circuit.wires, extend, orGate, List.foldl_append, GateOp.eval]

lemma getD_append_old {α : Type} (s t : List α) (k : ℕ) (d : α) (hk : k < s.length) :
    (s ++ t).getD k d = s.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

lemma sig_extend_old {m : ℕ} (C : Circuit) (u v w : ℕ) (hw : w < m+C.size) :
    signature m (extend C u v) w = signature m C w := by
  ext l
  simp only [signature, Finset.mem_filter, Finset.mem_univ, true_and, wires_extend]
  rw [getD_append_old]
  simpa only [wires_length, List.length_ofFn] using hw

lemma sig_extend_new (m : ℕ) (C : Circuit) (u v : ℕ) :
    signature m (extend C u v) (m+C.size) = signature m C u ∪ signature m C v := by
  ext l
  simp only [signature, Finset.mem_filter, Finset.mem_univ, true_and, wires_extend,
    Finset.mem_union]
  have he := wires_length C (List.ofFn (fun i : Fin m => decide (i = l)))
  rw [List.length_ofFn] at he
  conv_lhs => rw [← he]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

lemma size_extend (C : Circuit) (u v : ℕ) : (extend C u v).size = C.size+1 := by
  simp [Circuit.size, extend]

lemma gateAt_extend_old (C : Circuit) (u v j : ℕ) (hj : j < C.size) :
    gateAt (extend C u v) j = gateAt C j := by
  exact getD_append_old _ _ _ _ hj

lemma gateAt_extend_new (C : Circuit) (u v : ℕ) :
    gateAt (extend C u v) C.size = orGate u v := by
  simp [gateAt, extend, Circuit.size, List.getD_eq_getElem?_getD, List.getElem?_append_right]

lemma good_extend {m h : ℕ} {C : Circuit} {D : ℕ → ℕ} (hc : Good m h C D)
    (u v k : ℕ) (hu : u < m+C.size) (hv : v < m+C.size)
    (hk : k ≤ h) (hku : D u < k) (hkv : D v < k) :
    Good m h (extend C u v) (liftLevel C m D k) := by
  refine ⟨fun w hw => by rw [liftLevel, if_neg (by omega), hc.1 w hw], ?_⟩
  intro j hj
  rw [size_extend] at hj
  by_cases he : j = C.size
  · subst j
    refine ⟨u,v,gateAt_extend_new C u v,hu,hv,?_,?_,?_⟩
    · simpa [liftLevel] using hk
    · simpa [liftLevel, ne_of_lt hu] using hku
    · simpa [liftLevel, ne_of_lt hv] using hkv
  · have hlt : j < C.size := by omega
    obtain ⟨a,b,hab,ha,hb,h1,h2,h3⟩ := hc.2 j hlt
    rw [gateAt_extend_old _ _ _ _ hlt]
    refine ⟨a,b,hab,ha,hb,?_,?_,?_⟩
    · simpa [liftLevel, he] using h1
    · simpa [liftLevel, he, ne_of_lt (show a < m+C.size by omega)] using h2
    · simpa [liftLevel, he, ne_of_lt (show b < m+C.size by omega)] using h3

lemma sig_input {m : ℕ} (C : Circuit) (i : Fin m) :
    signature m C i = {i} := by
  have aux (x : List Bool) (hx : x.length = m) (L : List Gate) :
      (Circuit.wires ⟨L, 0⟩ x).getD i false = x.getD i false := by
    induction L generalizing x with
    | nil => rfl
    | cons g gs ih =>
      have aux' (y : List Bool) (hy : i.val < y.length) (T : List Gate) :
          (Circuit.wires ⟨T, 0⟩ y).getD i false = y.getD i false := by
        clear ih hx x g gs
        induction T generalizing y with
        | nil => rfl
        | cons a as ih =>
          unfold Circuit.wires
          simp only [List.foldl_cons]
          rw [show (as.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
              (y ++ [a.op.eval (a.inputs.map fun i => y.getD i false)])) =
              (Circuit.wires ⟨as,0⟩ (y ++ [a.op.eval (a.inputs.map fun i => y.getD i false)])) from rfl]
          rw [ih _ (by simp; omega), getD_append_old _ _ _ _ hy]
      exact aux' x (hx ▸ i.isLt) (g :: gs)
  ext l
  simp only [signature, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  have he := aux (List.ofFn (fun j : Fin m => decide (j = l))) List.length_ofFn C.gates
  have hC : (⟨C.gates, 0⟩ : Circuit).wires = C.wires := rfl
  rw [hC] at he
  rw [he]
  simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, eq_comm]

def Extends (m : ℕ) (C C' : Circuit) (D D' : ℕ → ℕ) : Prop :=
  C.size ≤ C'.size ∧ ∀ w < m+C.size, signature m C' w = signature m C w ∧ D' w = D w

lemma extends_refl (m : ℕ) (C : Circuit) (D : ℕ → ℕ) : Extends m C C D D :=
  ⟨le_rfl, fun _ _ => ⟨rfl,rfl⟩⟩

lemma extends_trans {m : ℕ} {C C' C'' : Circuit} {D D' D'' : ℕ → ℕ}
    (h₁ : Extends m C C' D D') (h₂ : Extends m C' C'' D' D'') :
    Extends m C C'' D D'' := by
  refine ⟨h₁.1.trans h₂.1, fun w hw => ?_⟩
  obtain ⟨ha,hb⟩ := h₁.2 w hw
  obtain ⟨hc,hd⟩ := h₂.2 w (by have := h₁.1; omega)
  exact ⟨hc.trans ha, hd.trans hb⟩

lemma extends_extend (m : ℕ) (C : Circuit) (u v : ℕ) (D : ℕ → ℕ) (k : ℕ) :
    Extends m C (extend C u v) D (liftLevel C m D k) := by
  refine ⟨by rw [size_extend]; omega, fun w hw => ⟨sig_extend_old _ _ _ _ hw, ?_⟩⟩
  simp [liftLevel, ne_of_lt hw]


lemma sig_gate {m : ℕ} (C : Circuit) (j u v : ℕ) (hj : j < C.size)
    (hg : gateAt C j = orGate u v) (hu : u < m+j) (hv : v < m+j) :
    signature m C (m+j) = signature m C u ∪ signature m C v := by
  generalize he : C.gates = gs
  let B : Circuit := ⟨gs.take j, C.output⟩
  have hb : B.size = j := by
    simp [B, Circuit.size, List.length_take, Nat.min_eq_left (show j ≤ gs.length by
      rw [← he]; exact Nat.le_of_lt hj)]
  have hg' : gs[j]? = some (orGate u v) := by
    rw [← he, List.getElem?_eq_getElem hj]
    congr 1
    simpa [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using hg
  have hdrop : gs.drop j = orGate u v :: gs.drop (j+1) := by
    have hj' : j < gs.length := by rw [← he]; exact hj
    have helem : gs[j] = orGate u v := by
      simpa [List.getElem?_eq_getElem hj'] using hg'
    exact (List.drop_eq_getElem_cons hj').trans (congrArg (· :: gs.drop (j+1)) helem)
  have hC : C.gates = (extend B u v).gates ++ gs.drop (j+1) := by
    calc
      C.gates = gs.take j ++ gs.drop j := he.trans (List.take_append_drop j gs).symm
      _ = _ := by rw [hdrop]; simp [extend, B, List.append_assoc]
  have hold (w : ℕ) (hw : w < m + (extend B u v).size) :
      signature m C w = signature m (extend B u v) w := by
    ext l
    simp only [signature, Finset.mem_filter, Finset.mem_univ, true_and]
    let xs := List.ofFn (fun i : Fin m => decide (i = l))
    have hx : xs.length = m := List.length_ofFn
    have aux (L : List Gate) (x : List Bool) (hw : w < x.length) :
        (Circuit.wires ⟨L,0⟩ x).getD w false = x.getD w false := by
      induction L generalizing x with
      | nil => rfl
      | cons g L ih =>
        simp only [Circuit.wires, List.foldl_cons]
        let y := x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]
        change (Circuit.wires ⟨L,0⟩ y).getD w false = x.getD w false
        rw [ih y (by simp [y]; omega), getD_append_old _ _ _ _ hw]
    change (C.wires xs).getD w false = true ↔ _
    unfold Circuit.wires
    rw [hC, List.foldl_append]
    exact iff_of_eq (congrArg (· = true) (aux _ _ (by change w < ((extend B u v).wires xs).length; rw [wires_length, hx]; exact hw)))
  rw [hold (m+j) (by rw [size_extend, hb]; omega), ← hb, sig_extend_new,
    hold u (by rw [size_extend, hb]; omega), hold v (by rw [size_extend, hb]; omega),
    sig_extend_old _ _ _ _ (by omega), sig_extend_old _ _ _ _ (by omega)]

lemma card_signature {m h : ℕ} {C : Circuit} {D : ℕ → ℕ}
    (hc : Good m h C D) (w : ℕ) (hw : w < m+C.size) :
    (signature m C w).card ≤ 2^(D w) := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hi : w < m
    · have hs : signature m C w = {⟨w,hi⟩} := sig_input C ⟨w,hi⟩
      simp [hs, hc.1 w hi]
    · let j := w-m
      have hj : j < C.size := by dsimp [j]; omega
      have he : m+j = w := by dsimp [j]; omega
      obtain ⟨u,v,hg,hu,hv,_,hdu,hdv⟩ := hc.2 j hj
      have hs := sig_gate C j u v hj hg hu hv
      rw [he] at hu hv hdu hdv hs
      rw [hs]
      calc
        _ ≤ (signature m C u).card + (signature m C v).card := Finset.card_union_le _ _
        _ ≤ 2^(D w-1) + 2^(D w-1) := by
          apply Nat.add_le_add
          · exact (ih u hu (by omega)).trans (Nat.pow_le_pow_right (by decide) (by omega))
          · exact (ih v hv (by omega)).trans (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 2^(D w) := by
          conv_rhs => rw [show D w = D w-1+1 by omega, pow_succ]
          omega

lemma rank_le {m h : ℕ} {C : Circuit} {D : ℕ → ℕ}
    (hc : Good m h C D) (w : ℕ) (hw : w < m+C.size) : D w ≤ h := by
  by_cases hi : w < m
  · simp [hc.1 w hi]
  · obtain ⟨_,_,_,_,_,hd,_,_⟩ := hc.2 (w-m) (by omega)
    simpa [show m+(w-m) = w by omega] using hd

lemma pack {m h : ℕ} (k : ℕ) (hk : k ≤ h) (S : Finset (Fin m))
    (hne : S.Nonempty) (hs : S.card ≤ 2^k) (C : Circuit) (D : ℕ → ℕ)
    (hc : Good m h C D) :
    ∃ C' D' w, Good m h C' D' ∧ Extends m C C' D D' ∧ w < m+C'.size ∧
      D' w ≤ k ∧ signature m C' w = S := by
  induction k generalizing S C D with
  | zero =>
    have hcard : S.card = 1 := by
      have := Finset.card_pos.mpr hne
      simp at hs
      omega
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hcard
    exact ⟨C,D,i,hc,extends_refl _ _ _,by have := i.isLt; omega,by simp [hc.1 _ i.isLt],
      sig_input C i⟩
  | succ k ih =>
    by_cases hsmall : S.card ≤ 2^k
    · obtain ⟨B,E,w,hB,hE,hw,hd,hsig⟩ := ih (by omega) S hne hsmall C D hc
      exact ⟨B,E,w,hB,hE,hw,by omega,hsig⟩
    obtain ⟨T,hTS,hT⟩ := Finset.exists_subset_card_eq (s := S) (n := 2^k) (by omega)
    let U := S \ T
    have hU : U.card = S.card - 2^k := by simp [U, Finset.card_sdiff_of_subset hTS, hT]
    have hp : 0 < 2^k := Nat.two_pow_pos _
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    rw [pow_succ] at hs
    obtain ⟨B,E,u,hB,hE,hu,hdu,hsu⟩ := ih (by omega) T hTne (by omega) C D hc
    obtain ⟨B',E',v,hB',hE',hv,hdv,hsv⟩ := ih (by omega) U hUne (by omega) B E hB
    have hu' : u < m+B'.size := by have := hE'.1; omega
    have hdu' := (hE'.2 u hu).2
    refine ⟨extend B' u v, liftLevel B' m E' (k+1), m+B'.size,
      good_extend hB' u v _ hu' hv hk (by omega) (by omega),
      extends_trans (extends_trans hE hE') (extends_extend _ _ _ _ _ _),
      by rw [size_extend]; omega, by simp [liftLevel], ?_⟩
    rw [sig_extend_new, (hE'.2 u hu).1, hsu, hsv]
    simpa [U] using Finset.union_sdiff_of_subset hTS


-- At full support, both children are full and their supports are disjoint.
lemma replace_leaf {m h : ℕ} {C : Circuit} {D : ℕ → ℕ}
    (hc : Good m h C D) (w : ℕ) (hw : w < m+C.size) (x y : Fin m)
    (hx : x ∈ signature m C w) (hfull : (signature m C w).card = 2^(D w)) :
    ∃ C' D' w', Good m h C' D' ∧ Extends m C C' D D' ∧ C'.size ≤ C.size+D w ∧
      w' < m+C'.size ∧ D' w' = D w ∧
      signature m C' w' = insert y ((signature m C w).erase x) := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hi : w < m
    · have hs : signature m C w = {⟨w,hi⟩} := sig_input C ⟨w,hi⟩
      rw [hs, Finset.mem_singleton] at hx
      refine ⟨C,D,y,hc,extends_refl _ _ _,by omega,by have := y.isLt; omega,
        by rw [hc.1 _ y.isLt,hc.1 _ hi],?_⟩
      rw [sig_input C y, hs, hx]
      simp
    · let j := w-m
      have hj : j < C.size := by dsimp [j]; omega
      have he : m+j = w := by dsimp [j]; omega
      obtain ⟨u,v,hg,hu,hv,hd,hdu,hdv⟩ := hc.2 j hj
      have hs := sig_gate C j u v hj hg hu hv
      rw [he] at hu hv hd hdu hdv hs
      have hu' : u < m+C.size := by omega
      have hv' : v < m+C.size := by omega
      have hpow : 2^(D w) = 2^(D w-1) + 2^(D w-1) := by
        conv_lhs => rw [show D w = D w-1+1 by omega, pow_succ]
        omega
      have cu := card_signature hc u hu'
      have cv := card_signature hc v hv'
      have pu : 2^(D u) ≤ 2^(D w-1) := Nat.pow_le_pow_right (by decide) (by omega)
      have pv : 2^(D v) ≤ 2^(D w-1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [hs, hpow] at hfull
      have hcard := Finset.card_union_le (signature m C u) (signature m C v)
      have hcu : (signature m C u).card = 2^(D u) := by omega
      have hcv : (signature m C v).card = 2^(D v) := by omega
      have hdis : Disjoint (signature m C u) (signature m C v) :=
        Finset.card_union_eq_card_add_card.mp (by omega)
      have step (p q : ℕ) (hp : p < w) (hq : q < w)
          (hdp : D p < D w) (hdq : D q < D w)
          (hsp : signature m C w = signature m C p ∪ signature m C q)
          (hx : x ∈ signature m C p) (hn : x ∉ signature m C q)
          (hfp : (signature m C p).card = 2^(D p)) :
          ∃ C' D' w', Good m h C' D' ∧ Extends m C C' D D' ∧ C'.size ≤ C.size+D w ∧
            w' < m+C'.size ∧ D' w' = D w ∧
            signature m C' w' = insert y ((signature m C w).erase x) := by
        obtain ⟨B,E,z,hB,hE,hcost,hz,hdz,hsz⟩ := ih p hp (by omega) hx hfp
        have hqB : q < m+B.size := by have := hE.1; omega
        obtain ⟨hsq,hdq'⟩ := hE.2 q (by omega)
        refine ⟨extend B z q,liftLevel B m E (D w),m+B.size,
          good_extend hB z q _ hz hqB hd (by omega) (by omega),
          extends_trans hE (extends_extend _ _ _ _ _ _),?_,?_,by simp [liftLevel],?_⟩
        · rw [size_extend]; omega
        · rw [size_extend]; omega
        · rw [sig_extend_new, hsz, hsq, hsp]
          ext l
          simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union]
          by_cases he : l = x
          · subst l
            simp [hn]
          · simp [he, or_assoc]
      rw [hs, Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact step u v hu hv hdu hdv hs hx
          (fun hy => Finset.disjoint_left.mp hdis hx hy) hcu
      · exact step v u hv hu hdv hdu (hs.trans (Finset.union_comm _ _)) hx
          (fun hy => Finset.disjoint_left.mp hdis hy hx) hcv

lemma repair_row {m h : ℕ} (S T : Finset (Fin m)) (hS : S.card = 2^h)
    (hT : T.card = 2^h) (C : Circuit) (D : ℕ → ℕ) (w : ℕ)
    (hc : Good m h C D) (hw : w < m+C.size) (hsig : signature m C w = S) :
    ∃ C' D' w', Good m h C' D' ∧ Extends m C C' D D' ∧
      C'.size ≤ C.size+h*(S\T).card ∧ w' < m+C'.size ∧ signature m C' w' = T := by
  generalize he : (S\T).card = k
  induction k generalizing S C D w with
  | zero =>
    have hsub : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp he)
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega : T.card ≤ S.card)
    exact ⟨C,D,w,hc,extends_refl _ _ _,by omega,hw,hsig.trans heq⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (S\T).card by omega)
    have hwD : D w = h := by
      have h₁ := rank_le hc w hw
      have h₂ := card_signature hc w hw
      rw [hsig,hS] at h₂
      exact Nat.le_antisymm h₁ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₂)
    have hdiff : (T\S).card = (S\T).card := by
      rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm T S, hT, hS]
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (T\S).card by omega)
    obtain ⟨hxS,hxT⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hyT,hyS⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨B,E,z,hB,hE,hcost,hz,_,hsz⟩ :=
      replace_leaf hc w hw x y (hsig.symm ▸ hxS) (by rw [hsig,hS,hwD])
    rw [hsig] at hsz
    let U := insert y (S.erase x)
    have hU : U.card = 2^h := by
      rw [Finset.card_insert_of_notMem (fun hm => hyS (Finset.mem_of_mem_erase hm)),
        Finset.card_erase_of_mem hxS]
      have := Finset.card_pos.mpr ⟨x,hxS⟩
      omega
    have he' : U\T = (S\T).erase x := by
      ext l
      simp only [U, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      by_cases hl : l = y
      · subst l; simp [hyT]
      · simp [hl, and_assoc]
    have hk : (U\T).card = k := by
      rw [he', Finset.card_erase_of_mem hx, he]
      omega
    obtain ⟨A,F,u,hA,hF,hcost',hu,hsu⟩ := ih U hU B E z hB hz hsz hk
    refine ⟨A,F,u,hA,extends_trans hE hF,?_,hu,hsu⟩
    rw [hwD] at hcost
    rw [Nat.mul_succ]
    omega

def literal {n : ℕ} (i : Fin n) : Fin n ↪ Fin (2*n) :=
  ⟨fun j => ⟨2*j.val + (if j = i then 1 else 0), by
    have := j.isLt
    split <;> omega⟩, by
    intro a b hab
    have hv := congrArg Fin.val hab
    change 2*a.val + (if a = i then 1 else 0) = 2*b.val + (if b = i then 1 else 0) at hv
    apply Fin.ext
    split at hv <;> split at hv <;> omega⟩

def Makes {n : ℕ} (M : Bank n) (C : Circuit) : Prop :=
  ReadsBack (2*n) C ∧ (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
  ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
    (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
      decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))

def Shallow (m : ℕ) (C : Circuit) (h : ℕ) : Prop :=
  ∃ D : ℕ → ℕ, (∀ w < m, D w = 0) ∧
    ∀ j < C.size, D (m+j) ≤ h ∧ ∀ w ∈ (gateAt C j).inputs, D w < D (m+j)

lemma signature_iff {n : ℕ} (M : Bank n) (C : Circuit) (b : Bool) (i : Fin n) (w : ℕ) :
    signature (2*n) C w = (M b i).map (literal i) ↔
      ∀ l : Fin (2*n),
        (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
          decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0)) := by
  rw [Finset.ext_iff]
  apply forall_congr'
  intro l
  simp only [signature, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  have he : (∃ j ∈ M b i, literal i j = l) ↔
      ∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0) := by
    apply exists_congr
    intro j
    apply and_congr_right
    intro _
    constructor
    · intro h
      exact (congrArg Fin.val h).symm
    · intro h
      exact Fin.ext h.symm
  rw [he]
  cases (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false <;> simp

lemma gate_mem (C : Circuit) (j : ℕ) (hj : j < C.size) : gateAt C j ∈ C.gates := by
  rw [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact List.getElem_mem _

lemma makes_good {n h : ℕ} {M : Bank n} {C : Circuit}
    (hm : Makes M C) (hs : Shallow (2*n) C h) :
    ∃ D, Good (2*n) h C D ∧
      ∀ b i, ∃ w < 2*n+C.size, signature (2*n) C w = (M b i).map (literal i) := by
  obtain ⟨D,hD,hs⟩ := hs
  refine ⟨D,⟨hD,?_⟩,?_⟩
  · intro j hj
    obtain ⟨hop,hlen⟩ := hm.2.1 _ (gate_mem C j hj)
    have he : ∃ u v, (gateAt C j).inputs = [u,v] := by
      generalize (gateAt C j).inputs = L at hlen ⊢
      rcases L with _ | ⟨u,_ | ⟨v,_ | ⟨z,L⟩⟩⟩ <;> simp_all
    obtain ⟨u,v,huv⟩ := he
    have hgate : gateAt C j = orGate u v := by
      cases he : gateAt C j with
      | mk op inputs =>
        rw [he] at hop huv
        cases hop
        cases huv
        rfl
    obtain ⟨h₀,h₁⟩ := hs j hj
    refine ⟨u,v,hgate,hm.1 j hj u ?_,hm.1 j hj v ?_,h₀,h₁ u ?_,h₁ v ?_⟩ <;> simp [huv]
  · intro b i
    obtain ⟨w,hw,he⟩ := hm.2.2 b i
    exact ⟨w,hw,(signature_iff M C b i w).mpr he⟩

lemma good_makes {n h : ℕ} {M : Bank n} {C : Circuit} {D : ℕ → ℕ}
    (hc : Good (2*n) h C D)
    (hm : ∀ b i, ∃ w < 2*n+C.size, signature (2*n) C w = (M b i).map (literal i)) :
    Makes M C ∧ Shallow (2*n) C h := by
  refine ⟨⟨?_,?_,?_⟩,D,hc.1,?_⟩
  · intro j hj w hw
    obtain ⟨u,v,hg,hu,hv,_,_,_⟩ := hc.2 j hj
    simp [hg,orGate] at hw
    rcases hw with rfl | rfl <;> assumption
  · intro g hg
    obtain ⟨j,hj,hgj⟩ := List.mem_iff_getElem.mp hg
    obtain ⟨u,v,he,_,_,_,_,_⟩ := hc.2 j hj
    have he' : gateAt C j = g := by
      simpa [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using hgj
    rw [← he',he]
    simp [orGate]
  · intro b i
    obtain ⟨w,hw,he⟩ := hm b i
    exact ⟨w,hw,(signature_iff M C b i w).mp he⟩
  · intro j hj
    obtain ⟨u,v,hg,_,_,hd,hu,hv⟩ := hc.2 j hj
    refine ⟨hd,fun w hw => ?_⟩
    simp [hg,orGate] at hw
    rcases hw with rfl | rfl <;> assumption

lemma bank_circuit {n h : ℕ} (M : Bank n)
    (hc : ∀ b i, 0 < (M b i).card ∧ (M b i).card ≤ 2^h) :
    ∃ C, Makes M C ∧ Shallow (2*n) C h := by
  classical
  let R : Bool × Fin n → Finset (Fin (2*n)) := fun p => (M p.1 p.2).map (literal p.2)
  let C : Circuit := ⟨[],0⟩
  let D : ℕ → ℕ := fun _ => 0
  have hC : Good (2*n) h C D := ⟨fun _ _ => rfl,by simp [C,Circuit.size]⟩
  have produce (p : Bool × Fin n) (_ : p ∈ Finset.univ) (B : Circuit) (E : ℕ → ℕ)
      (hB : Good (2*n) h B E) :
      ∃ A F w, Good (2*n) h A F ∧ Extends (2*n) B A E F ∧
        A.size ≤ B.size+A.size ∧ w < 2*n+A.size ∧ signature (2*n) A w = R p := by
    obtain ⟨A,F,w,hA,hF,hw,_,he⟩ := pack h le_rfl (R p)
      (Finset.card_pos.mp (by simpa [R] using (hc p.1 p.2).1))
      (by simpa [R] using (hc p.1 p.2).2) B E hB
    exact ⟨A,F,w,hA,hF,by omega,hw,he⟩
  have aux (I : Finset (Bool × Fin n)) (B : Circuit) (E : ℕ → ℕ) (hB : Good (2*n) h B E) :
      ∃ A F, Good (2*n) h A F ∧ ∀ p ∈ I,
        ∃ w < 2*n+A.size, signature (2*n) A w = R p := by
    induction I using Finset.induction_on generalizing B E with
    | empty => exact ⟨B,E,hB,by simp⟩
    | @insert p I hp ih =>
      obtain ⟨A,F,hA,hI⟩ := ih B E hB
      obtain ⟨A',F',w,hA',hF',_,hw,hRw⟩ := produce p (Finset.mem_univ p) A F hA
      refine ⟨A',F',hA',fun q hq => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ⟨w,hw,hRw⟩
      · obtain ⟨v,hv,hvR⟩ := hI q hq
        exact ⟨v,by have := hF'.1; omega,(hF'.2 v hv).1.trans hvR⟩
  obtain ⟨A,F,hA,hR⟩ := aux Finset.univ C D hC
  exact ⟨A,good_makes hA fun b i => hR (b,i) (Finset.mem_univ _)⟩

lemma bank_repair {n h : ℕ} (M B : Bank n) (C : Circuit)
    (hM : M false = M true) (hB : B false = B true)
    (hcM : ∀ i, (M false i).card = 2^h) (hcB : ∀ i, (B false i).card = 2^h)
    (hm : Makes M C) (hs : Shallow (2*n) C h) :
    ∃ C', Makes B C' ∧ Shallow (2*n) C' h ∧
      C'.size ≤ C.size+h*(∑ i, (M false i\B false i).card) := by
  classical
  obtain ⟨D,hC,hw⟩ := makes_good hm hs
  let R (i : Fin n) := (B false i).map (literal i)
  let cost (i : Fin n) := h*(M false i\B false i).card
  have produce (i : Fin n) (_ : i ∈ Finset.univ) (A : Circuit) (E : ℕ → ℕ)
      (hA : Good (2*n) h A E) (hCA : Extends (2*n) C A D E) :
      ∃ A' E' w, Good (2*n) h A' E' ∧ Extends (2*n) A A' E E' ∧
        A'.size ≤ A.size+cost i ∧ w < 2*n+A'.size ∧ signature (2*n) A' w = R i := by
    obtain ⟨w,hw,hws⟩ := hw false i
    have hw' : w < 2*n+A.size := by have := hCA.1; omega
    have hws' := (hCA.2 w hw).1.trans hws
    have he : ((M false i).map (literal i) \ R i).card = (M false i \ B false i).card := by
      change ((M false i).map (literal i) \ (B false i).map (literal i)).card = _
      rw [← Finset.map_sdiff, Finset.card_map]
    obtain ⟨A',E',w',hA',hE',hcost,hw',hs'⟩ := repair_row ((M false i).map (literal i))
      (R i) (by simpa using hcM i) (by simpa [R] using hcB i) A E w hA hw' hws'
    rw [he] at hcost
    exact ⟨A',E',w',hA',hE',hcost,hw',hs'⟩
  have aux (I : Finset (Fin n)) (A : Circuit) (E : ℕ → ℕ)
      (hA : Good (2*n) h A E) (hCA : Extends (2*n) C A D E) :
      ∃ A' E', Good (2*n) h A' E' ∧ Extends (2*n) A A' E E' ∧
        A'.size ≤ A.size+∑ i ∈ I, cost i ∧
        ∀ i ∈ I, ∃ w < 2*n+A'.size, signature (2*n) A' w = R i := by
    induction I using Finset.induction_on generalizing A E with
    | empty => exact ⟨A,E,hA,extends_refl _ _ _,by simp,by simp⟩
    | @insert i I hi ih =>
      obtain ⟨A',E',hA',hAA',hcost,hR⟩ := ih A E hA hCA
      obtain ⟨A'',E'',w,hA'',hAA'',hcost',hw,hsw⟩ :=
        produce i (Finset.mem_univ _) A' E' hA' (extends_trans hCA hAA')
      refine ⟨A'',E'',hA'',extends_trans hAA' hAA'',?_,?_⟩
      · rw [Finset.sum_insert hi]; omega
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨w,hw,hsw⟩
        · obtain ⟨v,hv,hsv⟩ := hR j hj
          exact ⟨v,by have := hAA''.1; omega,(hAA''.2 v hv).1.trans hsv⟩
  obtain ⟨A,E,hA,_,hcost,hR⟩ := aux Finset.univ C D hC (extends_refl _ _ _)
  have hbank : ∀ b i, ∃ w < 2*n+A.size, signature (2*n) A w = (B b i).map (literal i) := by
    intro b i
    cases b
    · exact hR i (Finset.mem_univ i)
    · rw [← hB]
      exact hR i (Finset.mem_univ i)
  exact ⟨A,(good_makes hA hbank).1,(good_makes hA hbank).2,by
    simpa only [cost, Finset.mul_sum] using hcost⟩


def Regular {n : ℕ} (d : ℕ) (R : Fin n → Finset (Fin n)) : Prop :=
  (∀ i, i ∉ R i ∧ (R i).card = d) ∧
    ∀ i j, i ≠ j → (j ∈ R i ↔ i ∉ R j)

def rows {n : ℕ} (M : Bank n) (i : Fin n) := (M false i).erase i

lemma rows_regular {n d : ℕ} (M : Bank n)
    (hs : ∀ b i, i ∈ M b i ∧ (M b i).card ≤ d+1) (hf : Fits M)
    (hM : M false = M true) (hn : n = 2*d+1) : Regular d (rows M) := by
  obtain ⟨hc,ht⟩ := saturated M hn hs hf
  refine ⟨fun i => ⟨Finset.notMem_erase _ _, by
    simp [rows,Finset.card_erase_of_mem (hs false i).1,hc]⟩,?_⟩
  intro i j hij
  have he := ht i j hij
  unfold matrix at he
  rw [← hM] at he
  by_cases h : j ∈ M false i <;> by_cases h' : i ∈ M false j <;>
    simp_all [rows,matrix,Ne.symm hij]

def side {n : ℕ} (R : Fin n → Finset (Fin n)) (i k : Fin n) :=
  (R i\R k).erase k

def bump {n : ℕ} (R : Fin n → Finset (Fin n)) (i k x y : Fin n) (u : Fin n) :=
  if u = i ∨ u = k then (R u).map (Equiv.swap x y).toEmbedding else R u

def fromRows {n : ℕ} (R : Fin n → Finset (Fin n)) (b : Bool) (u : Fin n) : Finset (Fin n) :=
  if b then insert u (Finset.univ.filter fun j => j ≠ u ∧ u ∉ R j)
  else insert u (R u)

lemma mem_side {n : ℕ} {R : Fin n → Finset (Fin n)} {i k x : Fin n} :
    x ∈ side R i k ↔ x ≠ k ∧ x ∈ R i ∧ x ∉ R k := by
  simp [side]

lemma mem_map_swap {n : ℕ} (S : Finset (Fin n)) (x y j : Fin n) :
    j ∈ S.map (Equiv.swap x y).toEmbedding ↔ Equiv.swap x y j ∈ S := by
  simp [Equiv.symm_swap, Finset.mem_map_equiv]

lemma bumped_columns {n : ℕ} {R : Fin n → Finset (Fin n)} {i k x y : Fin n}
    (hx : x ∈ side R i k) (hy : y ∈ side R k i) (u v : Fin n) :
    v ∈ bump R i k x y u ↔
      if v = x ∨ v = y then v ∈ R (Equiv.swap i k u) else v ∈ R u := by
  have hx' := mem_side.mp hx
  have hy' := mem_side.mp hy
  have hxy : x ≠ y := fun h => hy'.2.2 (h ▸ hx'.2.1)
  by_cases hui : u = i
  · subst u
    by_cases hvx : v = x
    · subst v; simp [bump, mem_map_swap, hx', hy']
    by_cases hvy : v = y
    · subst v; simp [bump, mem_map_swap, hx', hy']
    simp [bump, mem_map_swap, hvx, hvy, Equiv.swap_apply_of_ne_of_ne]
  by_cases huk : u = k
  · subst u
    by_cases hvx : v = x
    · subst v; simp [bump, mem_map_swap, hx', hy']
    by_cases hvy : v = y
    · subst v; simp [bump, mem_map_swap, hx', hy']
    simp [bump, mem_map_swap, hvx, hvy, Equiv.swap_apply_of_ne_of_ne]
  simp [bump,hui,huk,Equiv.swap_apply_of_ne_of_ne]

lemma bump_same {n : ℕ} {R : Fin n → Finset (Fin n)} {i k x y u v : Fin n}
    (hx : x ∈ side R i k) (hy : y ∈ side R k i)
    (h : ¬ ((u = i ∨ u = k) ∧ (v = x ∨ v = y))) :
    (v ∈ bump R i k x y u ↔ v ∈ R u) := by
  by_cases hv : v = x ∨ v = y
  · have hu : ¬ (u = i ∨ u = k) := fun hu => h ⟨hu,hv⟩
    simp [bump,hu]
  · simp [bumped_columns hx hy, hv]

lemma bump_diff {n : ℕ} {R : Fin n → Finset (Fin n)} {i k x y u v : Fin n}
    (hx : x ∈ side R i k) (hy : y ∈ side R k i)
    (hu : u = i ∨ u = k) (hv : v = x ∨ v = y) :
    (v ∈ bump R i k x y u ↔ v ∉ R u) := by
  have hx' := (mem_side.mp hx).2
  have hy' := (mem_side.mp hy).2
  rw [bumped_columns hx hy, if_pos hv]
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [hx',hy']

lemma bump_row_card {n d : ℕ} {R : Fin n → Finset (Fin n)}
    (hr : Regular d R) (i k x y u : Fin n) : (bump R i k x y u).card = d := by
  unfold bump
  split <;> simp [hr.1 u]

lemma bump_column_card {n d : ℕ} {R : Fin n → Finset (Fin n)} {i k x y : Fin n}
    (hr : Regular d R) (hx : x ∈ side R i k) (hy : y ∈ side R k i) (u : Fin n) :
    (Finset.univ.filter fun j => j ≠ u ∧ u ∉ bump R i k x y j).card = d := by
  have hbase : (Finset.univ.filter fun j => j ≠ u ∧ u ∉ R j) = R u := by
    ext j
    by_cases hj : j = u
    · subst j; simp [hr.1 u]
    · simp [hj, hr.2 u j (Ne.symm hj)]
  by_cases hu : u = x ∨ u = y
  · have hux : u ≠ i := by
      rcases hu with rfl | rfl
      · exact fun h => (hr.1 i).1 (h ▸ (mem_side.mp hx).2.1)
      · exact (mem_side.mp hy).1
    have huk : u ≠ k := by
      rcases hu with rfl | rfl
      · exact (mem_side.mp hx).1
      · exact fun h => (hr.1 k).1 (h ▸ (mem_side.mp hy).2.1)
    have he : (Finset.univ.filter fun j => j ≠ u ∧ u ∉ bump R i k x y j) =
        (R u).map (Equiv.swap i k).toEmbedding := by
      ext j
      have hfix : Equiv.swap i k u = u := Equiv.swap_apply_of_ne_of_ne hux huk
      have hneq : (Equiv.swap i k j ≠ u) ↔ j ≠ u := by
        conv_lhs => rw [← hfix]
        exact (Equiv.swap i k).injective.ne_iff
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_map_swap,
        bumped_columns hx hy, if_pos hu]
      rw [← hbase]
      simp [hneq]
    rw [he,Finset.card_map,(hr.1 u).2]
  · simpa [bumped_columns hx hy, hu, hbase] using (hr.1 u).2

lemma bump_diag {n d : ℕ} {R : Fin n → Finset (Fin n)} {i k x y : Fin n}
    (hr : Regular d R) (hx : x ∈ side R i k) (hy : y ∈ side R k i) (u : Fin n) :
    u ∉ bump R i k x y u := by
  have hxi : x ≠ i := fun h => (hr.1 i).1 (h ▸ (mem_side.mp hx).2.1)
  have hyk : y ≠ k := fun h => (hr.1 k).1 (h ▸ (mem_side.mp hy).2.1)
  rw [bump_same hx hy]
  · exact (hr.1 u).1
  · rintro ⟨rfl | rfl,rfl | rfl⟩
    · exact hxi rfl
    · exact (mem_side.mp hy).1 rfl
    · exact (mem_side.mp hx).1 rfl
    · exact hyk rfl

lemma bump_valid {n d h : ℕ} {R : Fin n → Finset (Fin n)} {i k x y : Fin n}
    (hr : Regular d R) (hx : x ∈ side R i k) (hy : y ∈ side R k i)
    (hh : d+1 ≤ 2^h) :
    let B := fromRows (bump R i k x y)
    (∀ b u, u ∈ B b u ∧ (B b u).card ≤ d+1) ∧ Fits B ∧
      ∃ C, Makes B C ∧ Shallow (2*n) C h := by
  dsimp only
  let B := fromRows (bump R i k x y)
  have hdiag (b u) : u ∈ B b u := by cases b <;> simp [B,fromRows]
  have hcard (b u) : (B b u).card = d+1 := by
    cases b
    · simpa [B,fromRows,Finset.card_insert_of_notMem (bump_diag hr hx hy u)]
        using bump_row_card hr i k x y u
    · have he : u ∉ Finset.univ.filter (fun j => j ≠ u ∧ u ∉ bump R i k x y j) := by simp
      simpa [B,fromRows,Finset.card_insert_of_notMem he] using bump_column_card hr hx hy u
  refine ⟨fun b u => ⟨hdiag b u, (hcard b u).le⟩, ?_, bank_circuit B fun b u => ?_⟩
  · apply (fits_iff B hdiag).mpr
    intro u v huv
    by_cases hv : v ∈ bump R i k x y u <;> simp [B,fromRows,huv,Ne.symm huv,hv]
  · rw [hcard]; omega


def lostCount {n : ℕ} (M B : Bank n) :=
  ∑ u, ((M false u \ B false u).card + (M true u \ B true u).card)

def Valid {n : ℕ} (d h : ℕ) (M : Bank n) :=
  (∀ b i, i ∈ M b i ∧ (M b i).card ≤ d+1) ∧ Fits M ∧
    ∃ C, Makes M C ∧ Shallow (2*n) C h

lemma rows_back {n : ℕ} (M : Bank n) (hM : M false = M true)
    (hd : ∀ b i, i ∈ M b i) {d : ℕ} (hr : Regular d (rows M)) :
    fromRows (rows M) = M := by
  funext b u
  have he : insert u (rows M u) = M false u := Finset.insert_erase (hd false u)
  cases b
  · exact he
  · rw [← hM, ← he]
    change insert u (Finset.univ.filter (fun j => j ≠ u ∧ u ∉ rows M j)) = insert u (rows M u)
    congr 1
    ext j
    by_cases hj : j = u
    · subst j; simp [hr.1 u]
    · simp [hj, hr.2 u j (Ne.symm hj)]

lemma rect_diag {n d : ℕ} {R : Fin n → Finset (Fin n)} {i k x y : Fin n}
    (hr : Regular d R) (hx : x ∈ side R i k) (hy : y ∈ side R k i) (u : Fin n) :
    ¬ ((u = i ∨ u = k) ∧ (u = x ∨ u = y)) := by
  have hxi : x ≠ i := fun h => (hr.1 i).1 (h ▸ (mem_side.mp hx).2.1)
  have hyk : y ≠ k := fun h => (hr.1 k).1 (h ▸ (mem_side.mp hy).2.1)
  rintro ⟨rfl | rfl,rfl | rfl⟩
  · exact hxi rfl
  · exact (mem_side.mp hy).1 rfl
  · exact (mem_side.mp hx).1 rfl
  · exact hyk rfl

lemma card_cond {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) :
    S.card = ∑ a, (if a ∈ S then 1 else 0 : ℕ) := by
  classical
  rw [← Finset.sum_filter]
  simp

lemma bump_loss {n d : ℕ} {R : Fin n → Finset (Fin n)} {i k x y : Fin n}
    (hr : Regular d R) (hik : i ≠ k) (hx : x ∈ side R i k) (hy : y ∈ side R k i) :
    lostCount (fromRows R) (fromRows (bump R i k x y)) = 4 := by
  classical
  let M := fromRows R
  let B := fromRows (bump R i k x y)
  have hxy : x ≠ y := fun h => (mem_side.mp hy).2.2 (h ▸ (mem_side.mp hx).2.1)
  let L (b : Bool) (u v : Fin n) : ℕ := if v ∈ M b u \ B b u then 1 else 0
  have hL (u v : Fin n) : L false u v + L true v u =
      (if (u = i ∨ u = k) ∧ (v = x ∨ v = y) then 1 else 0) := by
    by_cases he : u = v
    · subst v
      simp [L,M,B,fromRows,rect_diag hr hx hy]
    by_cases hrect : (u = i ∨ u = k) ∧ (v = x ∨ v = y)
    · have hc := bump_diff hx hy hrect.1 hrect.2
      by_cases hv : v ∈ R u <;> simp [L,M,B,fromRows,he,Ne.symm he,hrect,hc,hv]
    · have hc := bump_same hx hy hrect
      by_cases hv : v ∈ R u <;> simp [L,M,B,fromRows,he,Ne.symm he,hrect,hc,hv]
  have hsum (a b : Fin n) (hab : a ≠ b) :
      (∑ u : Fin n, (if u = a ∨ u = b then 1 else 0 : ℕ)) = 2 := by
    simpa [hab] using (card_cond ({a,b} : Finset (Fin n))).symm
  change (∑ u, ((M false u \ B false u).card + (M true u \ B true u).card)) = 4
  rw [Finset.sum_add_distrib]
  simp only [card_cond, ← show ∀ b u v, L b u v =
    (if v ∈ M b u \ B b u then 1 else 0) from fun _ _ _ => rfl]
  rw [Finset.sum_comm (f := fun u v => L true u v), ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, hL]
  have hprod (u : Fin n) :
      (∑ v : Fin n, (if (u = i ∨ u = k) ∧ (v = x ∨ v = y) then 1 else 0 : ℕ)) =
        if u = i ∨ u = k then 2 else 0 := by
    split <;> simp_all [hsum x y hxy]
  simp only [hprod]
  have he (u : Fin n) : (if u = i ∨ u = k then 2 else 0 : ℕ) =
      2 * (if u = i ∨ u = k then 1 else 0 : ℕ) := by split <;> simp
  simp only [he, ← Finset.mul_sum, hsum i k hik]
  rfl

-- Order the two rows. The first column is distinguished by its membership in the first row.
def rowPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2

def rectangles {n : ℕ} (R : Fin n → Finset (Fin n)) :
    Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  (rowPairs n).sigma (fun p => (side R p.1 p.2 ×ˢ side R p.2 p.1)) |>.map
    ⟨fun p => (p.1,p.2), fun a b h => by
      cases a; cases b; simpa using h⟩

lemma mem_rectangles {n : ℕ} {R : Fin n → Finset (Fin n)}
    {p : (Fin n × Fin n) × (Fin n × Fin n)} :
    p ∈ rectangles R ↔ p.1.1 < p.1.2 ∧ p.2.1 ∈ side R p.1.1 p.1.2 ∧
      p.2.2 ∈ side R p.1.2 p.1.1 := by
  rw [rectangles, Finset.mem_map]
  constructor
  · rintro ⟨⟨ij,xy⟩,hm,he⟩
    change (ij,xy) = p at he
    subst p
    simpa [rowPairs] using hm
  · intro hp
    exact ⟨⟨p.1,p.2⟩, by simpa [rowPairs] using hp,rfl⟩

lemma rectangle_card {n : ℕ} (R : Fin n → Finset (Fin n)) :
    (rectangles R).card = ∑ p ∈ rowPairs n, (side R p.1 p.2).card * (side R p.2 p.1).card := by
  simp [rectangles,Finset.card_sigma]

lemma bump_injective {n d : ℕ} {R : Fin n → Finset (Fin n)} (hr : Regular d R) :
    Set.InjOn (fun p : (Fin n × Fin n) × (Fin n × Fin n) =>
      fromRows (bump R p.1.1 p.1.2 p.2.1 p.2.2)) (rectangles R : Set _) := by
  intro p hp q hq he
  obtain ⟨⟨i,k⟩,⟨x,y⟩⟩ := p
  obtain ⟨⟨i',k'⟩,⟨x',y'⟩⟩ := q
  obtain ⟨hik,hx,hy⟩ := mem_rectangles.mp hp
  obtain ⟨hik',hx',hy'⟩ := mem_rectangles.mp hq
  change i < k at hik
  change i' < k' at hik'
  have hb (u : Fin n) : bump R i k x y u = bump R i' k' x' y' u := by
    have hh := congrFun (congrFun he false) u
    change insert u (bump R i k x y u) = insert u (bump R i' k' x' y' u) at hh
    have h₁ := bump_diag hr hx hy u
    have h₂ := bump_diag hr hx' hy' u
    simpa [Finset.erase_insert h₁, Finset.erase_insert h₂] using congrArg (fun s : Finset (Fin n) => s.erase u) hh
  have hrect (u v : Fin n) :
      ((u = i ∨ u = k) ∧ (v = x ∨ v = y)) ↔ ((u = i' ∨ u = k') ∧ (v = x' ∨ v = y')) := by
    have aux (i k x y : Fin n) (hx : x ∈ side R i k) (hy : y ∈ side R k i) :
        ((u = i ∨ u = k) ∧ (v = x ∨ v = y)) ↔
          ¬ (v ∈ bump R i k x y u ↔ v ∈ R u) := by
      by_cases hc : (u = i ∨ u = k) ∧ (v = x ∨ v = y)
      · rw [bump_diff hx hy hc.1 hc.2]
        tauto
      · have hh := bump_same hx hy hc
        tauto
    rw [aux i k x y hx hy, aux i' k' x' y' hx' hy', hb u]
  have hrows (u : Fin n) : (u = i ∨ u = k) ↔ (u = i' ∨ u = k') := by
    constructor
    · intro hu
      exact ((hrect u x).mp ⟨hu,Or.inl rfl⟩).1
    · intro hu
      exact ((hrect u x').mpr ⟨hu,Or.inl rfl⟩).1
  have hii : i = i' := by
    rcases (hrows i).mp (Or.inl rfl) with hh | hh
    · exact hh
    · rcases (hrows i').mpr (Or.inl rfl) with hs | hs <;> order
  subst i'
  have hkk : k = k' := by
    rcases (hrows k).mp (Or.inr rfl) with hh | hh
    · order
    · exact hh
  subst k'
  have hxx : x = x' := by
    rcases ((hrect i x).mp ⟨Or.inl rfl,Or.inl rfl⟩).2 with hh | hh
    · exact hh
    · exact False.elim ((mem_side.mp hy').2.2 (hh ▸ (mem_side.mp hx).2.1))
  subst x'
  have hyy : y = y' := by
    rcases ((hrect i y).mp ⟨Or.inl rfl,Or.inr rfl⟩).2 with hh | hh
    · exact False.elim ((mem_side.mp hy).2.2 (hh.symm ▸ (mem_side.mp hx).2.1))
    · exact hh
  subst y'
  rfl

lemma enough_rectangles {n d h : ℕ} (M : Bank n) (F : Finset (Bank n))
    (hv : Valid d h M) (hm : M false = M true) (hn : n = 2*d+1) (hh : d+1 ≤ 2^h)
    (hf : ∀ B, B ∈ F ↔ Valid d h B ∧ lostCount M B = 4) :
    (rectangles (rows M)).card ≤ F.card := by
  have hr := rows_regular M hv.1 hv.2.1 hm hn
  let switch (p : (Fin n × Fin n) × (Fin n × Fin n)) :=
    fromRows (bump (rows M) p.1.1 p.1.2 p.2.1 p.2.2)
  refine Finset.card_le_card_of_injOn switch (fun p hp => ?_) (bump_injective hr)
  obtain ⟨hik,hx,hy⟩ := mem_rectangles.mp hp
  refine (hf _).mpr ⟨bump_valid hr hx hy hh,?_⟩
  conv_lhs => rw [← rows_back M hm (fun b u => (hv.1 b u).1) hr]
  exact bump_loss hr (ne_of_lt hik) hx hy


def common {n : ℕ} (R : Fin n → Finset (Fin n)) (i j : Fin n) :=
  (R i ∩ R j).card

def entry {n : ℕ} (R : Fin n → Finset (Fin n)) (i j : Fin n) : ℤ :=
  if j ∈ R i then 1 else 0

def sign {n : ℕ} (R : Fin n → Finset (Fin n)) (i j : Fin n) : ℤ :=
  if j = i then 0 else 2*entry R i j-1

def dot {n : ℕ} (R : Fin n → Finset (Fin n)) (i j : Fin n) : ℤ :=
  ∑ k, sign R i k * sign R j k

def err {n : ℕ} (t : ℕ) (R : Fin n → Finset (Fin n)) (i j : Fin n) : ℤ :=
  if i = j then 0 else (common R i j : ℤ)-t

def energy {n : ℕ} (t : ℕ) (R : Fin n → Finset (Fin n)) : ℤ :=
  ∑ p ∈ rowPairs n, (err t R p.1 p.2)^2

lemma entry_sum {n d : ℕ} {R : Fin n → Finset (Fin n)} (hr : Regular d R) (i : Fin n) :
    ∑ j, entry R i j = d := by
  unfold entry
  exact_mod_cast (show ∑ j, (if j ∈ R i then 1 else 0 : ℕ) = d by
    rw [← card_cond, (hr.1 i).2])

lemma entry_pair {n d : ℕ} {R : Fin n → Finset (Fin n)} (hr : Regular d R) {i j : Fin n}
    (h : i ≠ j) : entry R i j + entry R j i = 1 := by
  by_cases he : j ∈ R i <;> simp_all [entry, hr.2 i j h]

lemma sum_common {n : ℕ} (R : Fin n → Finset (Fin n)) (i j : Fin n) :
    ∑ k, entry R i k * entry R j k = (common R i j : ℤ) := by
  unfold common
  rw [card_cond, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hi : k ∈ R i <;> by_cases hj : k ∈ R j <;> simp [entry,hi,hj]

lemma sign_skew {n d : ℕ} {R : Fin n → Finset (Fin n)} (hr : Regular d R) (i j : Fin n) :
    sign R i j = -sign R j i := by
  by_cases h : i = j
  · simp [h,sign]
  · simp [sign,h,Ne.symm h]
    have := entry_pair hr h
    omega

lemma sign_bound {n : ℕ} (R : Fin n → Finset (Fin n)) (i j : Fin n) : (sign R i j)^2 ≤ 1 := by
  by_cases h : j = i <;> by_cases he : j ∈ R i <;> norm_num [sign,entry,h,he]

lemma diag_dot {n : ℕ} (R : Fin n → Finset (Fin n)) (i : Fin n) :
    dot R i i = (n : ℤ)-1 := by
  have he (j : Fin n) :
      sign R i j * sign R i j = if j = i then 0 else 1 := by
    by_cases h : j = i <;> by_cases he : j ∈ R i <;> norm_num [sign,entry,h,he]
  simp only [dot,he]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl (show ∀ j ∈ Finset.univ.erase i,
    (if j = i then 0 else 1 : ℤ) = 1 from fun j hj => if_neg (Finset.ne_of_mem_erase hj))]
  have hi : 1 ≤ n := by have := i.isLt; omega
  simp [Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub hi]

lemma sign_sum {n d : ℕ} {R : Fin n → Finset (Fin n)} (hr : Regular d R)
    (hn : n = 2*d+1) (i : Fin n) : ∑ j, sign R i j = 0 := by
  have he (j : Fin n) : sign R i j = 2*entry R i j-1 + (if j = i then 1 else 0) := by
    by_cases h : j = i
    · subst j; simp [sign,entry,(hr.1 i).1]
    · simp [sign,h]
  simp [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,entry_sum hr,hn]

lemma dot_formula {n t : ℕ} {R : Fin n → Finset (Fin n)}
    (hr : Regular (2*t+1) R) (hn : n = 2*(2*t+1)+1) (i j : Fin n) :
    dot R i j = (if i = j then (n : ℤ)-1 else -1) + 4*err t R i j := by
  by_cases hij : i = j
  · simp [hij,err,diag_dot]
  let g := fun k => (2*entry R i k-1)*(2*entry R j k-1)
  have he (k : Fin n) : sign R i k * sign R j k = g k +
      (if k = i then 2*entry R j i-1 else 0) +
      (if k = j then 2*entry R i j-1 else 0) := by
    by_cases hki : k = i
    · subst k; simp [g,sign,entry,(hr.1 i).1,hij]
    by_cases hkj : k = j
    · subst k; simp [g,sign,entry,(hr.1 j).1,hki]
    simp [g,sign,hki,hkj]
  have hg : (∑ k, g k) = 4*(common R i j : ℤ)-4*(2*(t : ℤ)+1)+n := by
    have hexp (k : Fin n) : g k =
        4*(entry R i k * entry R j k)-2*entry R i k-2*entry R j k+1 := by dsimp [g]; ring
    simp [hexp,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,entry_sum hr,sum_common]
    ring
  simp only [dot,he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,hg,
    err,if_neg hij]
  have hpair := entry_pair hr hij
  push_cast [hn]
  linarith

lemma side_card_pair {n d : ℕ} {R : Fin n → Finset (Fin n)} (hr : Regular d R)
    {i j : Fin n} (hij : i ≠ j) :
    (((side R i j).card : ℤ) * (side R j i).card) =
      ((d : ℤ)-common R i j-1)*((d : ℤ)-common R i j) := by
  have hi : (R i\R j).card + common R i j = d := by
    have hé := Finset.card_sdiff_add_card_inter (s := R i) (t := R j)
    simpa [common,(hr.1 i).2] using hé
  have hj : (R j\R i).card + common R i j = d := by
    have hé := Finset.card_sdiff_add_card_inter (s := R j) (t := R i)
    simpa [common,Finset.inter_comm,(hr.1 j).2] using hé
  have he : j ∈ R i ↔ i ∉ R j := hr.2 i j hij
  by_cases h : j ∈ R i
  · have hj' : i ∉ R j := he.mp h
    have hin : j ∈ R i\R j := Finset.mem_sdiff.mpr ⟨h,(hr.1 j).1⟩
    have hout : i ∉ R j\R i := fun h => hj' (Finset.mem_sdiff.mp h).1
    have hic : ((side R i j).card : ℤ) = d-common R i j-1 := by
      simp only [side,Finset.card_erase_of_mem hin]
      have hp := Finset.card_pos.mpr ⟨j,hin⟩
      omega
    have hjc : ((side R j i).card : ℤ) = d-common R i j := by
      rw [side,Finset.erase_eq_of_notMem hout]
      omega
    rw [hic,hjc]
  · have hj' : i ∈ R j := by tauto
    have hin : i ∈ R j\R i := Finset.mem_sdiff.mpr ⟨hj',(hr.1 i).1⟩
    have hout : j ∉ R i\R j := fun hh => h (Finset.mem_sdiff.mp hh).1
    have hic : ((side R i j).card : ℤ) = d-common R i j := by
      rw [side,Finset.erase_eq_of_notMem hout]
      omega
    have hjc : ((side R j i).card : ℤ) = d-common R i j-1 := by
      simp only [side,Finset.card_erase_of_mem hin]
      have hp := Finset.card_pos.mpr ⟨i,hin⟩
      omega
    rw [hic,hjc,mul_comm]


lemma sum_pairs_double {n : ℕ} (f : Fin n → Fin n → ℤ)
    (hs : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = 2 * ∑ p ∈ rowPairs n, f p.1 p.2 := by
  classical
  let P := rowPairs n
  let Q := Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)
  have hQ : Q = P.map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding := by
    ext p
    simp [P,Q,rowPairs, Finset.mem_map_equiv]
  have hQsum : (∑ p ∈ Q, f p.1 p.2) = ∑ p ∈ P, f p.1 p.2 := by
    rw [hQ, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro p _
    exact hs _ _
  have hfull : (∑ p : Fin n × Fin n, f p.1 p.2) =
      (∑ p ∈ P, f p.1 p.2) + ∑ p ∈ Q, f p.1 p.2 := by
    simp only [P,Q,rowPairs,Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rcases lt_trichotomy p.1 p.2 with hp | hp | hp
    · simp [hp,not_lt_of_ge hp.le]
    · simp [hp,hd]
    · simp [hp,not_lt_of_ge hp.le]
  rw [Fintype.sum_prod_type] at hfull
  rw [hfull,hQsum]
  ring

lemma err_sum {n t : ℕ} {R : Fin n → Finset (Fin n)}
    (hr : Regular (2*t+1) R) (hn : n = 2*(2*t+1)+1) :
    (∑ p ∈ rowPairs n, err t R p.1 p.2) = 0 := by
  have hrow (i : Fin n) : ∑ j, dot R i j = 0 := by
    unfold dot
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    rw [← Finset.mul_sum]
    have hcol : ∑ j, sign R j k = 0 := by
      calc
        _ = ∑ j, -sign R k j := Finset.sum_congr rfl (fun j _ => sign_skew hr j k)
        _ = _ := by rw [Finset.sum_neg_distrib,sign_sum hr hn]; simp
    simp [hcol]
  have hbase (i : Fin n) : (∑ j, if i = j then (n : ℤ)-1 else -1) = 0 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    rw [Finset.sum_congr rfl (show ∀ j ∈ Finset.univ.erase i,
      (if i = j then (n : ℤ)-1 else -1) = -1 from fun j hj =>
        if_neg (Ne.symm (Finset.ne_of_mem_erase hj)))]
    have hi : 1 ≤ n := by have := i.isLt; omega
    simp [Finset.card_erase_of_mem (Finset.mem_univ i),Nat.cast_sub hi]
  have hzero (i : Fin n) : (∑ j, err t R i j) = 0 := by
    have he := hrow i
    simp only [dot_formula hr hn, Finset.sum_add_distrib, ← Finset.mul_sum, hbase] at he
    omega
  have hsym (i j : Fin n) : err t R i j = err t R j i := by
    by_cases he : i = j
    · simp [he]
    · simp [err,he,Ne.symm he,common,Finset.inter_comm]
  have he := sum_pairs_double (err t R) hsym (fun i => by simp [err])
  simp only [hzero, Finset.sum_const_zero] at he
  omega

lemma rowPairs_card (n : ℕ) : (rowPairs n).card = n.choose 2 := by
  simpa [rowPairs] using
    (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n))))

lemma rectangle_energy {n t : ℕ} {R : Fin n → Finset (Fin n)}
    (hr : Regular (2*t+1) R) (hn : n = 2*(2*t+1)+1) :
    ((rectangles R).card : ℤ) = (n.choose 2 : ℤ)*t*(t+1) + energy t R := by
  rw [rectangle_card, Nat.cast_sum]
  simp only [Nat.cast_mul]
  have he (p : Fin n × Fin n) (hp : p ∈ rowPairs n) :
      ((side R p.1 p.2).card : ℤ) * (side R p.2 p.1).card =
        (t : ℤ)*(t+1) + (err t R p.1 p.2)^2 - (2*(t : ℤ)+1)*err t R p.1 p.2 := by
    have hlt : p.1 < p.2 := by simpa [rowPairs] using hp
    rw [side_card_pair hr (ne_of_lt hlt)]
    simp [err,ne_of_lt hlt]
    ring
  rw [Finset.sum_congr rfl he]
  simp [energy,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    err_sum hr hn,rowPairs_card]
  ring

lemma energy_nonneg {n t : ℕ} (R : Fin n → Finset (Fin n)) : 0 ≤ energy t R :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma energy_zero {n t : ℕ} {R : Fin n → Finset (Fin n)}
    (he : energy t R = 0) : ∀ i j, err t R i j = 0 := by
  have hzero : ∀ p ∈ rowPairs n, (err t R p.1 p.2)^2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg (err t R p.1 p.2)).mp he
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · have he := hzero (i,j) (by simp [rowPairs,h])
    exact sq_eq_zero_iff.mp he
  · simp [err]
  · have he := hzero (j,i) (by simp [rowPairs,h])
    have he' : err t R j i = 0 := sq_eq_zero_iff.mp he
    simpa [err,common,ne_of_gt h,ne_of_lt h,Finset.inter_comm] using he'

def residual {n : ℕ} (R : Fin n → Finset (Fin n)) (i j : Fin n) : ℤ :=
  dot R i j - (if i = j then (n : ℤ)-1 else -1)

lemma residual_energy {n t : ℕ} {R : Fin n → Finset (Fin n)}
    (hr : Regular (2*t+1) R) (hn : n = 2*(2*t+1)+1) :
    (∑ i, ∑ j, (residual R i j)^2) = 32 * energy t R := by
  have hs (i j : Fin n) : residual R i j = 4*err t R i j := by
    unfold residual
    rw [dot_formula hr hn]
    ring
  have hsym (i j : Fin n) : err t R i j = err t R j i := by
    by_cases he : i = j
    · simp [he]
    · simp [err,he,Ne.symm he,common,Finset.inter_comm]
  have he (i j : Fin n) : (residual R i j)^2 = 16*(err t R i j)^2 := by rw [hs]; ring
  simp only [he,← Finset.mul_sum]
  rw [sum_pairs_double _ (fun i j => by rw [hsym i j]) (fun i => by simp [err])]
  unfold energy
  ring

lemma cross_bound {n t : ℕ} {R : Fin n → Finset (Fin n)}
    (hr : Regular (2*t+1) R) (hn : n = 2*(2*t+1)+1) (X : Finset (Fin n)) :
    (∑ i ∈ X, ∑ j ∈ Finset.univ\X, (residual R i j)^2) ≤ 16*energy t R := by
  let Y := (Finset.univ : Finset (Fin n))\X
  let f := fun i j => (residual R i j)^2
  have hf (i j : Fin n) : f i j = f j i := by
    have hd : dot R i j = dot R j i := Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    simp [f,residual,hd,eq_comm]
  have hY : X ∪ Y = Finset.univ := by simp [Y]
  have hdis : Disjoint X Y := Finset.disjoint_sdiff
  have hswap : (∑ i ∈ Y, ∑ j ∈ X, f i j) = ∑ i ∈ X, ∑ j ∈ Y, f i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hf j i))
  have h := residual_energy hr hn
  change (∑ i, ∑ j, f i j) = _ at h
  rw [← hY, Finset.sum_union hdis] at h
  simp only [Finset.sum_union hdis, Finset.sum_add_distrib, hswap] at h
  have hxx : 0 ≤ ∑ i ∈ X, ∑ j ∈ X, f i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hyy : 0 ≤ ∑ i ∈ Y, ∑ j ∈ Y, f i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  change (∑ i ∈ X, ∑ j ∈ Y, f i j) ≤ _
  linarith


def changeSign {n : ℕ} (S R : Fin n → Finset (Fin n)) (i k : Fin n) :=
  sign S i k - sign R i k

def action {n : ℕ} (R : Fin n → Finset (Fin n)) (x : Fin n → ℤ) (j : Fin n) :=
  ∑ k, sign R j k * x k

-- The zero-sum condition eliminates the constant part of the column Gram matrix.
lemma action_total {n t : ℕ} {R : Fin n → Finset (Fin n)}
    (hr : Regular (2*t+1) R) (hn : n = 2*(2*t+1)+1)
    (he : energy t R = 0) (x : Fin n → ℤ) (hx : ∑ k, x k = 0) :
    (∑ j, (action R x j)^2) = n * ∑ k, (x k)^2 := by
  have hgram (k l : Fin n) :
      (∑ j, sign R j k * sign R j l) = (if k = l then (n : ℤ) else 0) - 1 := by
    calc
      _ = dot R k l := by
        apply Finset.sum_congr rfl
        intro j _
        rw [sign_skew hr j k, sign_skew hr j l]
        ring
      _ = _ := by rw [dot_formula hr hn,energy_zero he k l]; split <;> simp_all
  calc
    _ = ∑ j, ∑ k, ∑ l, (x k*x l)*(sign R j k*sign R j l) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [action,pow_two,Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = ∑ k, ∑ l, ∑ j, (x k*x l)*(sign R j k*sign R j l) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [← Finset.mul_sum, hgram, mul_sub,Finset.sum_sub_distrib,mul_one,hx,mul_zero,
        Finset.sum_const_zero,sub_zero]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hpoint (l : Fin n) :
          x k*x l*(if k = l then (n : ℤ) else 0) = if k = l then n*(x k)^2 else 0 := by
        split
        · rename_i he
          subst l
          ring
        · ring
      simp [hpoint]

lemma action_inside {n : ℕ} (R : Fin n → Finset (Fin n)) (x : Fin n → ℤ)
    (X : Finset (Fin n)) (hx : ∀ k ∉ X, x k = 0) :
    (∑ j ∈ X, (action R x j)^2) ≤ ((X.card-1 : ℕ) : ℤ)^2 * ∑ k, (x k)^2 := by
  have aux (j : Fin n) (hj : j ∈ X) :
      (action R x j)^2 ≤ ((X.card-1 : ℕ) : ℤ)*(∑ k ∈ X.erase j, (x k)^2) := by
    have hact : action R x j = ∑ k ∈ X.erase j, sign R j k*x k := by
      unfold action
      apply (Finset.sum_subset (Finset.subset_univ _ ) ?_).symm
      intro k _ hk
      by_cases he : k = j
      · subst k; simp [sign]
      · have hout : k ∉ X := by simpa [he] using hk
        simp [hx k hout]
    have hs : (∑ k ∈ X.erase j, (sign R j k)^2) ≤ ((X.card-1 : ℕ) : ℤ) := by
      calc
        _ ≤ ∑ _k ∈ X.erase j, (1 : ℤ) := Finset.sum_le_sum fun k _ => sign_bound R j k
        _ = _ := by simp [Finset.card_erase_of_mem hj]
    have hnn : 0 ≤ ∑ k ∈ X.erase j, (x k)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hact]
    exact (Finset.sum_mul_sq_le_sq_mul_sq (X.erase j) (sign R j) x).trans
      (mul_le_mul_of_nonneg_right hs hnn)
  have hdouble : (∑ j ∈ X, ∑ k ∈ X.erase j, (x k)^2) =
      ((X.card-1 : ℕ) : ℤ)*(∑ k ∈ X, (x k)^2) := by
    have he (j : Fin n) : X.erase j = X.filter fun k => k ≠ j := by ext k; simp [and_comm]
    simp only [he,Finset.sum_filter]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hswap (j : Fin n) : (if k ≠ j then (x k)^2 else 0) =
        if j ≠ k then (x k)^2 else 0 := by
      by_cases h : k = j
      · subst j; rfl
      · simp [h,Ne.symm h]
    simp only [hswap,← Finset.sum_filter,← he,Finset.sum_const,
      Finset.card_erase_of_mem hk,nsmul_eq_mul]
  calc
    _ ≤ ∑ j ∈ X, ((X.card-1 : ℕ) : ℤ)*(∑ k ∈ X.erase j, (x k)^2) :=
      Finset.sum_le_sum aux
    _ = ((X.card-1 : ℕ) : ℤ)^2*(∑ k ∈ X, (x k)^2) := by
      rw [← Finset.mul_sum,hdouble]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => sq_nonneg _))
      (sq_nonneg _)


lemma delta_norm {n t : ℕ} {M B : Bank n}
    (hdM : ∀ b i, i ∈ M b i) (hdB : ∀ b i, i ∈ B b i)
    (hM : Regular (2*t+1) (rows M)) (hB : Regular (2*t+1) (rows B)) (i : Fin n) :
    (∑ k, (changeSign (rows B) (rows M) i k)^2) =
      8 * ((M false i \ B false i).card : ℤ) := by
  have he (b : Bank n) (k : Fin n) : k ∈ rows b i ↔ k ≠ i ∧ k ∈ b false i := by
    simp [rows]
  have hpoint (k : Fin n) :
      (changeSign (rows B) (rows M) i k)^2 =
        8*(if k ∈ M false i \ B false i then 1 else 0 : ℤ) +
        4*(entry (rows B) i k - entry (rows M) i k) := by
    by_cases hh : k = i
    · subst k; simp [changeSign,sign,entry,he,hdM,hdB]
    by_cases hm : k ∈ M false i <;> by_cases hb : k ∈ B false i <;>
      norm_num [changeSign,sign,entry,he,hh,hm,hb]
  have hc (S : Finset (Fin n)) : (∑ k, (if k ∈ S then 1 else 0 : ℤ)) = S.card := by
    rw [card_cond S,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    split <;> simp_all
  simp only [hpoint,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    entry_sum hM,entry_sum hB,hc,sub_self,mul_zero,add_zero]

lemma local_margin {n t : ℕ} {M B : Bank n} (X : Finset (Fin n))
    (hn : n = 2*(2*t+1)+1)
    (hM : Regular (2*t+1) (rows M)) (hB : Regular (2*t+1) (rows B))
    (hdM : ∀ b i, i ∈ M b i) (hdB : ∀ b i, i ∈ B b i)
    (he : energy t (rows M) = 0)
    (hl : ∀ i j, i ∉ X ∨ j ∉ X → (j ∈ M false i ↔ j ∈ B false i)) :
    ((n-(X.card-1)^2 : ℕ) : ℤ)*((∑ i, (M false i \ B false i).card : ℕ) : ℤ) ≤
      2*energy t (rows B) := by
  let R := rows M
  let S := rows B
  let Z := changeSign S R
  let Y := (Finset.univ : Finset (Fin n))\X
  let q : ℤ := ((X.card-1 : ℕ) : ℤ)^2
  have hZ (i k : Fin n) (h : i ∉ X ∨ k ∉ X) : Z i k = 0 := by
    dsimp [Z,changeSign,S,R,sign,entry,rows]
    simp only [Finset.mem_erase, ← hl i k h,sub_self]
  have hzero (i : Fin n) : ∑ k, Z i k = 0 := by
    change (∑ k, (sign (rows B) i k - sign (rows M) i k)) = 0
    simp only [Finset.sum_sub_distrib,sign_sum hM hn,sign_sum hB hn,sub_self]
  have hres (i j : Fin n) (hj : j ∈ Y) :
      residual S i j = action R (Z i) j := by
    have hjX : j ∉ X := (Finset.mem_sdiff.mp hj).2
    have hsame (k : Fin n) : sign S j k = sign R j k := by
      have hh := hZ j k (Or.inl hjX)
      dsimp [Z,changeSign] at hh
      omega
    have hb : dot R i j = (if i = j then (n : ℤ)-1 else -1) := by
      rw [dot_formula hM hn,energy_zero he i j]
      simp
    rw [residual,← hb]
    simp only [dot,hsame,← Finset.sum_sub_distrib,action,Z,changeSign]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hrow (i : Fin n) : ((n : ℤ)-q)*(∑ k, (Z i k)^2) ≤
      ∑ j ∈ Y, (residual S i j)^2 := by
    have htot := action_total hM hn he (Z i) (hzero i)
    have hins := action_inside R (Z i) X (fun k hk => hZ i k (Or.inr hk))
    have hsplit : (∑ j ∈ Y, (action R (Z i) j)^2) +
        (∑ j ∈ X, (action R (Z i) j)^2) = ∑ j, (action R (Z i) j)^2 :=
      Finset.sum_sdiff (Finset.subset_univ X)
    have heq : (∑ j ∈ Y, (action R (Z i) j)^2) = ∑ j ∈ Y, (residual S i j)^2 :=
      Finset.sum_congr rfl (fun j hj => by rw [hres i j hj])
    rw [heq] at hsplit
    change (∑ j ∈ X, (action R (Z i) j)^2) ≤ q * ∑ k, (Z i k)^2 at hins
    linarith
  have hbound := Finset.sum_le_sum (s := X) (fun i _ => hrow i)
  rw [← Finset.mul_sum] at hbound
  have hcross := cross_bound hB hn X
  change (∑ i ∈ X, ∑ j ∈ Y, (residual S i j)^2) ≤ _ at hcross
  have hnorm : (∑ i ∈ X, ∑ k, (Z i k)^2) =
      8 * ((∑ i, (M false i \ B false i).card : ℕ) : ℤ) := by
    have hx : (∑ i ∈ X, ∑ k, (Z i k)^2) = ∑ i, ∑ k, (Z i k)^2 := by
      apply Finset.sum_subset (Finset.subset_univ X)
      intro i _ hi
      simp [hZ i _ (Or.inl hi),show ∀ k, Z i k = 0 from fun k => hZ i k (Or.inl hi)]
    rw [hx]
    simp only [Z,S,R,delta_norm hdM hdB hM hB,← Finset.mul_sum,Nat.cast_sum]
  rw [hnorm] at hbound
  by_cases hq : (X.card-1)^2 ≤ n
  · rw [Nat.cast_sub hq,Nat.cast_pow]
    change ((n : ℤ)-q)*_ ≤ _
    nlinarith
  · rw [Nat.sub_eq_zero_of_le (by omega : n ≤ (X.card-1)^2),Nat.cast_zero,zero_mul]
    exact mul_nonneg (by norm_num) (energy_nonneg _)


end PEqualNP.Outside.L_lib_1977

theorem PEqualNP.Outside.L_lib_1977 : ∀ n : Nat, 1 ≤ n →
  let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
    ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
  let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))
  let shallow := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (h : Nat) =>
    ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
      ∀ j < C.size, level (2*n+j) ≤ h ∧
        ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2*n+j)
  ∀ t h : Nat, 1 ≤ t →
    let d := 2*t+1
    n = 2*d+1 → d+1 ≤ 2^h →
    let valid := fun (M : Bool → Fin n → Finset (Fin n)) =>
      (∀ b i, i ∈ M b i ∧ (M b i).card ≤ d+1) ∧ fits M ∧
        ∃ C, makes M C ∧ shallow C h
    let lost := fun (M B : Bool → Fin n → Finset (Fin n)) =>
      Finset.univ.sum (fun i : Fin n =>
        (M false i \ B false i).card + (M true i \ B true i).card)
    let near := fun (M : Bool → Fin n → Finset (Fin n))
        (F : Finset (Bool → Fin n → Finset (Fin n))) =>
      ∀ B, B ∈ F ↔ valid B ∧ lost M B = 4
    ∀ M B, valid M → M false = M true → valid B → B false = B true →
      ∀ F G, near M F → near B G → F.card = (n.choose 2)*t*(t+1) →
      ∀ X : Finset (Fin n),
        (∀ i j, i ∉ X ∨ j ∉ X → (j ∈ M false i ↔ j ∈ B false i)) →
        let a := Finset.univ.sum (fun i : Fin n => (M false i \ B false i).card)
        let r := X.card
        (n-(r-1)^2)*a ≤ 2*(G.card-F.card) ∧
        (d+1 = 2^h → ∀ C, makes M C → shallow C h →
          ∃ C', makes B C' ∧ shallow C' h ∧ C'.size ≤ C.size+h*a) := by
  intro n hn fits makes shallow t h ht d hnd hh valid lost near M B hm hms hb hbs F G hf hg hcard X hx a r
  open PEqualNP.Outside.L_lib_1977 in
  have work :
      (n-(r-1)^2)*a ≤ 2*(G.card-F.card) ∧
        (d+1 = 2^h → ∀ C, makes M C → shallow C h →
          ∃ C', makes B C' ∧ shallow C' h ∧ C'.size ≤ C.size+h*a) := by
    change Valid (2*t+1) h M at hm
    change Valid (2*t+1) h B at hb
    change ∀ P, P ∈ F ↔ Valid (2*t+1) h P ∧ lostCount M P = 4 at hf
    change ∀ P, P ∈ G ↔ Valid (2*t+1) h P ∧ lostCount B P = 4 at hg
    have hn' : n = 2*(2*t+1)+1 := hnd
    have hh' : (2*t+1)+1 ≤ 2^h := hh
    have hrM := rows_regular M hm.1 hm.2.1 hms hn'
    have hrB := rows_regular B hb.1 hb.2.1 hbs hn'
    have hrectM := enough_rectangles M F hm hms hn' hh' hf
    have hrectB := enough_rectangles B G hb hbs hn' hh' hg
    have hM : ((rectangles (rows M)).card : ℤ) ≤ (F.card : ℤ) := by exact_mod_cast hrectM
    have hB : ((rectangles (rows B)).card : ℤ) ≤ (G.card : ℤ) := by exact_mod_cast hrectB
    have hcard' : (F.card : ℤ) = (n.choose 2 : ℤ)*t*(t+1) := by exact_mod_cast hcard
    rw [rectangle_energy hrM hn',hcard'] at hM
    rw [rectangle_energy hrB hn',← hcard'] at hB
    have hnonM : 0 ≤ energy t (rows M) := energy_nonneg _
    have hnonB : 0 ≤ energy t (rows B) := energy_nonneg _
    have hmin : energy t (rows M) = 0 := by linarith
    constructor
    · have hl := local_margin X hn' hrM hrB (fun b i => (hm.1 b i).1)
        (fun b i => (hb.1 b i).1) hmin hx
      have hFG : F.card ≤ G.card := by omega
      have hineq : (((n-(r-1)^2)*a : ℕ) : ℤ) ≤ ((2*(G.card-F.card) : ℕ) : ℤ) := by
        rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hFG,Nat.cast_ofNat]
        change ((n-(X.card-1)^2 : ℕ) : ℤ) *
          ((∑ i, (M false i \ B false i).card : ℕ) : ℤ) ≤ _
        linarith
      exact_mod_cast hineq
    · intro he C hmc hsc
      have hMc := (saturated M hn' hm.1 hm.2.1).1
      have hBc := (saturated B hn' hb.1 hb.2.1).1
      exact bank_repair M B C hms hbs
        (fun i => (hMc false i).trans he) (fun i => (hBc false i).trans he) hmc hsc
  exact work
