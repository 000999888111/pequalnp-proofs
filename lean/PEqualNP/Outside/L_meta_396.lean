import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_396_aux

open PEqualNP.MetaComplexity

def W (gs : List BinaryGate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op (w.getD g.left false) (w.getD g.right false)]) x

theorem W_concat (gs : List BinaryGate) (g : BinaryGate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op ((W gs x).getD g.left false) ((W gs x).getD g.right false)] := by
  simp [W, List.foldl_append]

theorem W_length (gs : List BinaryGate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_concat]; simp [ih]; omega

theorem W_prefix (A B : List BinaryGate) (x : List Bool) : ∃ T, W (A ++ B) x = W A x ++ T := by
  induction B using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton B g ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨T ++ [g.op ((W (A ++ B) x).getD g.left false) ((W (A ++ B) x).getD g.right false)], ?_⟩
    rw [← List.append_assoc, W_concat, hT, List.append_assoc]

theorem W_getD_prefix (A B : List BinaryGate) (x : List Bool) (i : Nat) (hi : i < x.length + A.length) :
    (W (A ++ B) x).getD i false = (W A x).getD i false := by
  obtain ⟨T, hT⟩ := W_prefix A B x
  have h : i < (W A x).length := by rw [W_length]; exact hi
  rw [hT, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem W_input (A : List BinaryGate) (x : List Bool) (i : Nat) (hi : i < x.length) :
    (W A x).getD i false = x.getD i false := by
  have := W_getD_prefix [] A x i (by simpa using hi)
  simpa [W] using this

theorem W_last (A : List BinaryGate) (g : BinaryGate) (x : List Bool) :
    (W (A ++ [g]) x).getD (x.length + A.length) false =
      g.op ((W A x).getD g.left false) ((W A x).getD g.right false) := by
  rw [W_concat, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [W_length]), W_length]
  simp

abbrev Fn (n : Nat) := (Fin n → Bool) → Bool

def val {n : Nat} (A : List BinaryGate) (j : Nat) : Fn n :=
  fun x => (W A (List.ofFn x)).getD j false

def Rep {n : Nat} (A : List BinaryGate) (f : Fn n) : Prop :=
  (∃ c : Bool, ∀ x, f x = c) ∨ ∃ j < n + A.length, ∃ u : Bool → Bool, ∀ x, f x = u (val A j x)

def Complex {n : Nat} (f : Fn n) : Prop :=
  (∃ x y, f x ≠ f y) ∧ ∀ k : Fin n, (∃ x, f x ≠ x k) ∧ ∃ x, f x ≠ !x k

theorem val_input {n : Nat} (A : List BinaryGate) (i : Fin n) (x : Fin n → Bool) :
    val A i.val x = x i := by
  rw [val, W_input _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD]

theorem val_old {n : Nat} (A B : List BinaryGate) (j : Nat) (h : j < n + A.length)
    (x : Fin n → Bool) : val (A ++ B) j x = val A j x :=
  W_getD_prefix _ _ _ _ (by simpa using h)

theorem val_new {n : Nat} (A : List BinaryGate) (g : BinaryGate) (x : Fin n → Bool) :
    val (A ++ [g]) (n+A.length) x = g.op (val A g.left x) (val A g.right x) := by
  simpa only [val, List.length_ofFn] using W_last A g (List.ofFn x)

theorem val_missing {n : Nat} (A : List BinaryGate) (j : Nat) (h : n + A.length ≤ j)
    (x : Fin n → Bool) : val A j x = false := by
  rw [val, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa [W_length] using h)]
  rfl

theorem unary_input {n : Nat} {f : Fn n} (hc : Complex f) (i : Fin n) (u : Bool → Bool)
    (he : ∀ x, f x = u (x i)) : False := by
  obtain ⟨⟨x,y,hxy⟩, h⟩ := hc
  obtain ⟨⟨z,hz⟩,t,ht⟩ := h i
  rw [he, he] at hxy
  rw [he] at hz ht
  cases hf : u false <;> cases hh : u true
  · cases hx : x i <;> cases hy : y i <;> simp_all
  · cases hzv : z i <;> simp_all
  · cases htv : t i <;> simp_all
  · cases hx : x i <;> cases hy : y i <;> simp_all

theorem realizeRep {n : Nat} {f : Fn n} (hc : Complex f) (A : List BinaryGate) (hr : Rep A f) :
    HasBinarySize n f A.length := by
  rcases hr with ⟨b,h⟩ | ⟨j,hj,u,he⟩
  · obtain ⟨x,y,hxy⟩ := hc.1
    exact (hxy ((h x).trans (h y).symm)).elim
  · induction A using List.reverseRecOn with
    | nil =>
      let i : Fin n := ⟨j, by simpa using hj⟩
      exact (unary_input hc i u (fun x => (he x).trans (congrArg u (val_input [] i x)))).elim
    | append_singleton A g ih =>
      by_cases ho : j < n + A.length
      · obtain ⟨C,hC,hf⟩ := ih ho (fun x => (he x).trans (congrArg u (val_old A [g] j ho x)))
        exact ⟨C, by simp; omega, hf⟩
      · have hj' : j = n + A.length := by simp at hj; omega
        subst j
        let g' : BinaryGate := ⟨fun a b => u (g.op a b), g.left, g.right⟩
        refine ⟨⟨A ++ [g'], n + A.length⟩, by simp [BinaryCircuit.size], ?_⟩
        intro x
        change val (A ++ [g']) _ x = f x
        rw [he, val_new, val_new]

theorem rep_map {n : Nat} {A : List BinaryGate} {f : Fn n} (hf : Rep A f) (u : Bool → Bool) :
    Rep A (fun x => u (f x)) := by
  rcases hf with ⟨b,h⟩ | ⟨j,hj,v,h⟩
  · exact Or.inl ⟨u b, fun x => congrArg u (h x)⟩
  · exact Or.inr ⟨j,hj,u ∘ v, fun x => congrArg u (h x)⟩

theorem rep_extend {n : Nat} {A : List BinaryGate} {f : Fn n} (hf : Rep A f) (B : List BinaryGate) :
    Rep (A ++ B) f := by
  rcases hf with h | ⟨j,hj,v,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, by simp; omega, v, fun x => (h x).trans (congrArg v (val_old A B j hj x).symm)⟩

def Sim {n : Nat} (p : (Fin n → Bool) → (Fin n → Bool)) (Q A : List BinaryGate) : Prop :=
  ∀ j, Rep A (fun x => val Q j (p x))

theorem loose {n : Nat} {A : List BinaryGate} {f : Fn n} (h : Rep A f) :
    ∃ j, ∃ u : Bool → Bool, ∀ x, f x = u (val A j x) := by
  rcases h with ⟨c,h⟩ | ⟨j,_,u,h⟩
  · exact ⟨0, fun _ => c, h⟩
  · exact ⟨j,u,h⟩

theorem stepSim {n : Nat} {p : (Fin n → Bool) → (Fin n → Bool)} {Q A : List BinaryGate}
    (hs : Sim p Q A) (g : BinaryGate) (k : Nat)
    (skip : k = 0 → Rep A (fun x => g.op (val Q g.left (p x)) (val Q g.right (p x)))) :
    ∃ D : List BinaryGate, D.length ≤ A.length + k ∧ Sim p (Q ++ [g]) D := by
  have build : ∃ B : List BinaryGate, B.length ≤ k ∧
      Rep (A ++ B) (fun x => g.op (val Q g.left (p x)) (val Q g.right (p x))) := by
    by_cases hz : k = 0
    · exact ⟨[], by simp, by simpa using skip hz⟩
    · obtain ⟨l,u,hu⟩ := loose (hs g.left)
      obtain ⟨r,v,hv⟩ := loose (hs g.right)
      let t : BinaryGate := ⟨fun a b => g.op (u a) (v b), l, r⟩
      refine ⟨[t], by simp; omega, Or.inr ⟨n+A.length, by simp, id, ?_⟩⟩
      intro x
      simp only [id_eq, val_new, t]
      rw [hu x, hv x]
  obtain ⟨B,hB,hf⟩ := build
  refine ⟨A ++ B, by simp; omega, ?_⟩
  intro j
  rcases lt_trichotomy j (n + Q.length) with hj | rfl | hj
  · simpa only [val_old Q [g] j hj] using rep_extend (hs j) B
  · simpa only [val_new] using hf
  · exact Or.inl ⟨false, fun x => val_missing _ _ (by simp; omega) _⟩

def firstGates (g : Nat → BinaryGate) (m : Nat) := (List.range m).map g

theorem prefix_succ (g : Nat → BinaryGate) (m : Nat) :
    firstGates g (m+1) = firstGates g m ++ [g m] := by simp [firstGates, List.range_succ]

theorem prefix_len (g : Nat → BinaryGate) (m : Nat) : (firstGates g m).length = m := by simp [firstGates]

def dummy : BinaryGate := ⟨fun _ _ => false, 0, 0⟩

def gateAt (Q : List BinaryGate) (k : Nat) := Q.getD k dummy

theorem gateAt_eq (Q : List BinaryGate) (k : Fin Q.length) : gateAt Q k.val = Q.get k := by
  simp [gateAt, List.getD_eq_getElem?_getD, k.isLt]

theorem prefix_full (Q : List BinaryGate) : firstGates (gateAt Q) Q.length = Q := by
  apply List.ext_getElem (by simp [firstGates])
  intro k hk hq
  simp [firstGates, gateAt, List.getD_eq_getElem?_getD, hq]

theorem initialSim (n : Nat) : @Sim n id [] [] := by
  intro j
  by_cases hj : j < n
  · exact Or.inr ⟨j,by simpa,id,fun _ => rfl⟩
  · exact Or.inl ⟨false,fun x => val_missing _ _ (by simp; omega) x⟩

theorem compilePrefix {n : Nat} (g : Nat → BinaryGate) (cost : Nat → Nat) (m : Nat)
    (cheap : ∀ k < m, cost k = 0 → ∀ A, @Sim n id (firstGates g k) A →
      @Rep n A (fun x => (g k).op (val (firstGates g k) (g k).left x) (val (firstGates g k) (g k).right x))) :
    ∃ A : List BinaryGate, A.length ≤ ∑ k ∈ Finset.range m, cost k ∧
      @Sim n id (firstGates g m) A := by
  induction m with
  | zero => exact ⟨[],by simp,initialSim n⟩
  | succ m ih =>
    obtain ⟨A,ha,hs⟩ := ih (fun k hk => cheap k (by omega))
    obtain ⟨D,hd,he⟩ := stepSim hs (g m) (cost m) (fun hz => cheap m (by omega) hz A hs)
    exact ⟨D, by rw [Finset.sum_range_succ]; omega, by simpa only [prefix_succ] using he⟩

theorem prefix_wire {n : Nat} (g : Nat → BinaryGate) {j k : Nat} (hj : j < k) (x : Fin n → Bool) :
    val (firstGates g k) (n+j) x =
      (g j).op (val (firstGates g j) (g j).left x) (val (firstGates g j) (g j).right x) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [prefix_succ]
    by_cases he : j = k
    · subst k
      simpa only [prefix_len] using val_new (firstGates g j) (g j) x
    · rw [val_old _ _ _ (by rw [prefix_len]; omega)]
      exact ih (by omega)

def forced (Q : List BinaryGate) (j : Nat) (c : Bool) (k : Nat) : BinaryGate :=
  if j = k then ⟨fun _ _ => c, 0, 0⟩ else gateAt Q k

theorem forced_full (Q : List BinaryGate) (j : Nat) (c : Bool) :
    firstGates (forced Q j c) Q.length = Q.set j ⟨fun _ _ => c, 0, 0⟩ := by
  apply List.ext_getElem (by simp [firstGates])
  intro k hk hh
  by_cases he : j = k
  · subst k
    simp [firstGates, forced, List.getElem_set_self]
  · have hk' : k < Q.length := by simpa using hh
    simp [firstGates, forced, he, List.getElem_set_ne, gateAt, List.getD_eq_getElem?_getD, hk']

def readsAfter (n j : Nat) (Q : List BinaryGate) (k : Nat) : Prop :=
  j < k ∧ ((gateAt Q k).left = n+j ∨ (gateAt Q k).right = n+j)

theorem forceReduce {n : Nat} (Q : List BinaryGate) (j : Fin Q.length) (c : Bool) :
    ∃ A : List BinaryGate, A.length + 1 + (Finset.univ.filter (fun k : Fin Q.length =>
        j.val < k.val ∧ ((Q.get k).left = n + j.val ∨ (Q.get k).right = n + j.val))).card ≤ Q.length ∧
      @Sim n id (Q.set j.val ⟨fun _ _ => c, 0, 0⟩) A := by
  classical
  let cost (k : Nat) := if k = j.val ∨ readsAfter n j.val Q k then 0 else 1
  let g := forced Q j.val c
  obtain ⟨A,hA,hs⟩ := compilePrefix (n := n) g cost Q.length (by
    intro k hk hz D hd
    have h : k = j.val ∨ readsAfter n j.val Q k := by
      by_contra hh
      simp [cost,hh] at hz
    rcases h with rfl | ⟨hj,hr⟩
    · exact Or.inl ⟨c, fun x => by simp [g,forced]⟩
    · have hv (x : Fin n → Bool) : val (firstGates g k) (n+j.val) x = c := by
        rw [prefix_wire g hj]
        simp [g,forced]
      have hne : j.val ≠ k := by omega
      have hg : g k = gateAt Q k := by simp [g,forced,hne]
      rcases hr with hl | hr
      · have hh : (g k).left = n+j.val := by simpa [hg] using hl
        simpa only [id_eq,hh,hv] using rep_map (hd (g k).right) ((g k).op c)
      · have hh : (g k).right = n+j.val := by simpa [hg] using hr
        simpa only [id_eq,hh,hv] using rep_map (hd (g k).left) (fun a => (g k).op a c))
  refine ⟨A, ?_, by simpa only [g,forced_full] using hs⟩
  rw [← Fin.sum_univ_eq_sum_range] at hA
  have eq : ∀ k : Fin Q.length, cost k.val + (if k = j then 1 else 0) +
        (if readsAfter n j.val Q k.val then 1 else 0) = 1 := by
    intro k
    by_cases he : k = j
    · subst k
      simp [cost,readsAfter]
    · have hn : k.val ≠ j.val := fun e => he (Fin.ext e)
      by_cases hr : readsAfter n j.val Q k.val <;> simp [cost,he,hn,hr]
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => eq k)
  simp only [Finset.sum_add_distrib] at ht
  have hh : (∑ k : Fin Q.length, if readsAfter n j.val Q k.val then 1 else 0) =
      (Finset.univ.filter (fun k : Fin Q.length => j.val < k.val ∧
        ((Q.get k).left = n+j.val ∨ (Q.get k).right = n+j.val))).card := by
    simp only [readsAfter,gateAt_eq,Finset.card_filter]
  simp [hh] at ht
  simp at ⊢
  omega
def atWire {n : Nat} (Q : List BinaryGate) (k j : Nat) (x : Fin n → Bool) :=
  val (firstGates (gateAt Q) k) j x

theorem compareSeq {n : Nat} (a b : Nat → BinaryGate) (x y : Fin n → Bool)
    (S : Nat → Prop) (m : Nat) (hx : ∀ i : Fin n, ¬S i.val → x i = y i)
    (hs : ∀ k < m, ¬S (n+k) →
      (∀ i, ¬S i → val (firstGates a k) i x = val (firstGates b k) i y) →
      (a k).op (val (firstGates a k) (a k).left x) (val (firstGates a k) (a k).right x) =
      (b k).op (val (firstGates b k) (b k).left y) (val (firstGates b k) (b k).right y)) :
    ∀ i, ¬S i → val (firstGates a m) i x = val (firstGates b m) i y := by
  induction m with
  | zero =>
    intro i hi
    by_cases h : i < n
    · exact (val_input _ ⟨i,h⟩ x).trans ((hx ⟨i,h⟩ hi).trans (val_input _ ⟨i,h⟩ y).symm)
    · rw [val_missing, val_missing] <;> simp [prefix_len] <;> omega
  | succ m ih =>
    have hh := ih (fun k hk => hs k (by omega))
    intro i hi
    rw [prefix_succ,prefix_succ]
    rcases lt_trichotomy i (n+m) with h | rfl | h
    · rw [val_old _ _ _ (by simpa [prefix_len] using h), val_old _ _ _ (by simpa [prefix_len] using h)]
      exact hh i hi
    · have ha := val_new (firstGates a m) (a m) x
      have hb := val_new (firstGates b m) (b m) y
      rw [prefix_len] at ha hb
      rw [ha,hb]
      exact hs m (by omega) hi hh
    · rw [val_missing,val_missing] <;> simp [prefix_len] <;> omega

def replaceGate (Q : List BinaryGate) (j : Nat) (c : Bool) :=
  Q.set j ⟨fun _ _ => c, 0, 0⟩

theorem force_agree {n : Nat} (Q : List BinaryGate) (j : Fin Q.length) (c : Bool)
    (S : Nat → Prop) (x y : Fin n → Bool) (o : Nat) (ho : ¬S o)
    (hx : ∀ i : Fin n, ¬S i.val → x i = y i)
    (hj : ¬S (n+j.val) → val Q (n+j.val) x = c)
    (hrest : ∀ k : Fin Q.length, k ≠ j → ¬S (n+k.val) →
      (¬S (Q.get k).left ∨ atWire Q k.val (Q.get k).left x = val (firstGates (forced Q j.val c) k.val) (Q.get k).left y) ∧
      (¬S (Q.get k).right ∨ atWire Q k.val (Q.get k).right x = val (firstGates (forced Q j.val c) k.val) (Q.get k).right y)) :
    val Q o x = val (replaceGate Q j.val c) o y := by
  have ht := compareSeq (gateAt Q) (forced Q j.val c) x y S Q.length hx (by
    intro k hk hS ih
    let t : Fin Q.length := ⟨k,hk⟩
    have eqg : gateAt Q k = Q.get t := gateAt_eq Q t
    by_cases he : k = j.val
    · subst k
      have hv := prefix_wire (gateAt Q) j.isLt x
      rw [prefix_full] at hv
      rw [← hv, hj hS]
      simp [forced]
    · obtain ⟨hl,hr⟩ := hrest t (fun e => he (congrArg Fin.val e)) hS
      simp only [forced,Ne.symm he,eqg]
      exact congrArg₂ _ (hl.elim (ih _) id) (hr.elim (ih _) id)) o ho
  simpa only [prefix_full,forced_full,replaceGate] using ht

theorem dead_agree {n : Nat} (Q : List BinaryGate) (j : Fin Q.length) (o : Nat)
    (ho : o ≠ n+j.val)
    (hn : ∀ k : Fin Q.length, j.val < k.val →
      (Q.get k).left ≠ n+j.val ∧ (Q.get k).right ≠ n+j.val)
    (c : Bool) (x : Fin n → Bool) : val Q o x = val (replaceGate Q j.val c) o x := by
  apply force_agree Q j c (fun t => t = n+j.val) x x o ho (fun _ _ => rfl) (by simp)
  intro k hk _
  by_cases hj : j.val < k.val
  · exact ⟨Or.inl (hn k hj).1,Or.inl (hn k hj).2⟩
  · have early (i : Nat) : i ≠ n+j.val ∨ atWire Q k.val i x =
        val (firstGates (forced Q j.val c) k.val) i x := by
      by_cases hi : i = n+j.val
      · subst i
        exact Or.inr ((val_missing _ _ (by rw [prefix_len]; omega) _).trans
          (val_missing _ _ (by rw [prefix_len]; omega) _).symm)
      · exact Or.inl hi
    exact ⟨early _,early _⟩
theorem essentialGate {n : Nat} (C : BinaryCircuit) (hc : Complex (val C.gates C.output : Fn n))
    (hmin : ∀ k, HasBinarySize n (val C.gates C.output) k → C.size ≤ k) (j : Fin C.gates.length) :
    n+j.val = C.output ∨ ∃ k : Fin C.gates.length, j.val < k.val ∧
      ((C.gates.get k).left = n+j.val ∨ (C.gates.get k).right = n+j.val) := by
  by_contra! hh
  obtain ⟨A,ha,hs⟩ := forceReduce (n := n) C.gates j false
  have eq : (val (replaceGate C.gates j.val false) C.output : Fn n) = val C.gates C.output :=
    funext fun x => (dead_agree C.gates j C.output (Ne.symm hh.1)
      (fun k hk => by have ht := hh.2 k hk; tauto) false x).symm
  have hr := hs C.output
  change Rep A (val (replaceGate C.gates j.val false) C.output : Fn n) at hr
  rw [eq] at hr
  have ht := hmin _ (realizeRep hc A hr)
  change C.gates.length ≤ A.length at ht
  omega

theorem necessary {n : Nat} (C : BinaryCircuit) (hc : Complex (val C.gates C.output : Fn n))
    (hmin : ∀ k, HasBinarySize n (val C.gates C.output) k → C.size ≤ k) (j : Fin C.gates.length)
    (cheap : ∀ A, @Sim n id (firstGates (gateAt C.gates) j.val) A →
      @Rep n A (fun x => (C.gates.get j).op (atWire C.gates j.val (C.gates.get j).left x)
        (atWire C.gates j.val (C.gates.get j).right x))) : False := by
  let cost (k : Nat) := if k = j.val then 0 else 1
  obtain ⟨A,ha,hs⟩ := compilePrefix (n := n) (gateAt C.gates) cost C.gates.length (by
    intro k hk hz A hA
    have he : k = j.val := by by_contra hn; simp [cost,hn] at hz
    subst k
    simpa only [atWire,gateAt_eq] using cheap A hA)
  rw [prefix_full] at hs
  have h := hmin _ (realizeRep hc A (hs C.output))
  rw [← Fin.sum_univ_eq_sum_range] at ha
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun (k : Fin C.gates.length) _ =>
    show cost k.val + (if k = j then 1 else 0) = 1 by by_cases he : k = j <;> simp [cost,he,Fin.val_inj])
  simp [Finset.sum_add_distrib] at hsum
  change C.gates.length ≤ A.length at h
  omega

theorem gateNormal {n : Nat} (C : BinaryCircuit) (hc : Complex (val C.gates C.output : Fn n))
    (hmin : ∀ k, HasBinarySize n (val C.gates C.output) k → C.size ≤ k) (j : Fin C.gates.length) :
    (C.gates.get j).left < n+j.val ∧ (C.gates.get j).right < n+j.val ∧
    (C.gates.get j).left ≠ (C.gates.get j).right ∧
    (∃ b, (C.gates.get j).op true b ≠ (C.gates.get j).op false b) ∧
    (∃ a, (C.gates.get j).op a true ≠ (C.gates.get j).op a false) := by
  let g := C.gates.get j
  have need := necessary C hc hmin j
  refine ⟨?_,?_,?_,?_,?_⟩
  · by_contra! h
    apply need
    intro A hs
    have hv (x : Fin n → Bool) : atWire C.gates j.val g.left x = false :=
      val_missing _ _ (by rw [prefix_len]; exact h) _
    change Rep A (fun x => g.op (atWire C.gates j.val g.left x) (atWire C.gates j.val g.right x))
    simp only [hv]
    exact rep_map (hs g.right) (g.op false)
  · by_contra! h
    apply need
    intro A hs
    have hv (x : Fin n → Bool) : atWire C.gates j.val g.right x = false :=
      val_missing _ _ (by rw [prefix_len]; exact h) _
    change Rep A (fun x => g.op (atWire C.gates j.val g.left x) (atWire C.gates j.val g.right x))
    simp only [hv]
    exact rep_map (hs g.left) (fun a => g.op a false)
  · intro h
    apply need
    intro A hs
    rw [h]
    exact rep_map (hs g.right) (fun a => g.op a a)
  · by_contra! h
    apply need
    intro A hs
    have hv (a b : Bool) : g.op a b = g.op false b := by cases a <;> first | rfl | exact h _
    exact (show (fun x => g.op (atWire C.gates j.val g.left x) (atWire C.gates j.val g.right x)) =
      (fun x : Fin n → Bool => g.op false (atWire C.gates j.val g.right x)) from funext fun _ => hv ..) ▸
      rep_map (hs g.right) (g.op false)
  · by_contra! h
    apply need
    intro A hs
    have hv (a b : Bool) : g.op a b = g.op a false := by cases b <;> first | rfl | exact h _
    exact (show (fun x => g.op (atWire C.gates j.val g.left x) (atWire C.gates j.val g.right x)) =
      (fun x : Fin n → Bool => g.op (atWire C.gates j.val g.left x) false) from funext fun _ => hv ..) ▸
      rep_map (hs g.left) (fun a => g.op a false)

end PEqualNP.Outside.L_meta_396_aux

theorem PEqualNP.Outside.L_meta_396 :
∀ (n : ℕ) (C : PEqualNP.MetaComplexity.BinaryCircuit), (∀ s : ℕ, PEqualNP.MetaComplexity.HasBinarySize n (fun x : Fin n → Bool => C.eval (List.ofFn x)) s → C.size ≤ s) → (∃ x y : Fin n → Bool, C.eval (List.ofFn x) ≠ C.eval (List.ofFn y)) → (∀ i : Fin n, (∃ x : Fin n → Bool, C.eval (List.ofFn x) ≠ x i) ∧ ∃ x : Fin n → Bool, C.eval (List.ofFn x) ≠ !x i) → ∀ j : Fin C.gates.length, (C.gates.get j).left < n + j.val ∧ (C.gates.get j).right < n + j.val ∧ (C.gates.get j).left ≠ (C.gates.get j).right ∧ (∃ b : Bool, (C.gates.get j).op true b ≠ (C.gates.get j).op false b) ∧ (∃ a : Bool, (C.gates.get j).op a true ≠ (C.gates.get j).op a false) ∧ (n + j.val = C.output ∨ ∃ k : Fin C.gates.length, j.val < k.val ∧ ((C.gates.get k).left = n + j.val ∨ (C.gates.get k).right = n + j.val)) := by
  intro n C hm hn hl j
  have hc : PEqualNP.Outside.L_meta_396_aux.Complex (PEqualNP.Outside.L_meta_396_aux.val C.gates C.output : PEqualNP.Outside.L_meta_396_aux.Fn n) := ⟨hn,hl⟩
  obtain ⟨ha,hb,hd,h₁,h₂⟩ := PEqualNP.Outside.L_meta_396_aux.gateNormal C hc hm j
  exact ⟨ha,hb,hd,h₁,h₂,PEqualNP.Outside.L_meta_396_aux.essentialGate C hc hm j⟩
