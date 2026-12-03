import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_409_aux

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

def reads (i : Nat) (g : BinaryGate) : Bool := decide (g.left = i ∨ g.right = i)

theorem reduceInput {n : Nat} (i : Fin n) (c : Bool) (Q : List BinaryGate) :
    ∃ A : List BinaryGate, A.length + (Q.filter (reads i.val)).length ≤ Q.length ∧
      Sim (fun x => Function.update x i c) Q A := by
  induction Q using List.reverseRecOn with
  | nil =>
    refine ⟨[], by simp, ?_⟩
    intro j
    by_cases h : j < n
    · let a : Fin n := ⟨j,h⟩
      by_cases he : a = i
      · exact Or.inl ⟨c, fun x => by
          change val [] a.val (Function.update x i c) = c
          rw [val_input, he, Function.update_self]⟩
      · exact Or.inr ⟨j,by simpa, id,fun x => by
          change val [] a.val (Function.update x i c) = val [] a.val x
          rw [val_input, val_input, Function.update_of_ne he]⟩
    · exact Or.inl ⟨false, fun x => val_missing _ _ (by simp; omega) _⟩
  | append_singleton Q g ih =>
    obtain ⟨A,hA,hs⟩ := ih
    let k := if reads i.val g then 0 else 1
    have hi (x : Fin n → Bool) : val Q i.val (Function.update x i c) = c := by
      rw [val_input, Function.update_self]
    obtain ⟨D,hD,hd⟩ := stepSim hs g k (by
      intro hz
      have hr : reads i.val g = true := by simpa [k] using hz
      rcases of_decide_eq_true hr with hl | hr
      · simpa only [hl, hi] using rep_map (hs g.right) (g.op c)
      · simpa only [hr, hi] using rep_map (hs g.left) (fun a => g.op a c))
    refine ⟨D, ?_, hd⟩
    cases h : reads i.val g <;> simp [k,h] at hD ⊢ <;> omega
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
theorem least {n s : Nat} {f : Fn n} (h : HasBinarySize n f s) :
    ∃ C : BinaryCircuit, C.size ≤ s ∧ (∀ x, val C.gates C.output x = f x) ∧
      ∀ k, HasBinarySize n f k → C.size ≤ k := by
  classical
  have ex : ∃ k, HasBinarySize n f k := ⟨s,h⟩
  obtain ⟨C,hC,hf⟩ := Nat.find_spec ex
  exact ⟨C,hC.trans (Nat.find_min' ex h),hf,fun _ hk => hC.trans (Nat.find_min' ex hk)⟩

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

theorem forceSave {n : Nat} (C : BinaryCircuit) (hc : Complex (val C.gates C.output : Fn n))
    (hmin : ∀ k, HasBinarySize n (val C.gates C.output) k → C.size ≤ k) (j : Fin C.gates.length)
    (c : Bool) (hd : Complex (val (replaceGate C.gates j.val c) C.output : Fn n)) :
    ∃ r, r+2 ≤ C.size ∧ HasBinarySize n (val (replaceGate C.gates j.val c) C.output) r := by
  obtain ⟨A,ha,hs⟩ := forceReduce (n := n) C.gates j c
  refine ⟨A.length,?_,realizeRep hd A (hs C.output)⟩
  rcases essentialGate C hc hmin j with ho | ⟨k,hk⟩
  · obtain ⟨x,y,hxy⟩ := hd.1
    have eq (z : Fin n → Bool) : val (replaceGate C.gates j.val c) C.output z = c := by
      rw [← ho,replaceGate, ← forced_full, prefix_wire _ j.isLt]
      simp [forced]
    exact (hxy ((eq x).trans (eq y).symm)).elim
  · have hpos : 0 < (Finset.univ.filter (fun t : Fin C.gates.length => j.val < t.val ∧
        ((C.gates.get t).left = n+j.val ∨ (C.gates.get t).right = n+j.val))).card :=
      Finset.card_pos.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ k,hk⟩⟩
    unfold BinaryCircuit.size
    omega

theorem restrictComplex {n : Nat} {f b : Fn n} (i : Fin n) (c : Bool)
    (hc : Complex b) (he : ∀ x, f (Function.update x i c) = b x) : Complex f := by
  obtain ⟨⟨x,y,hxy⟩,hl⟩ := hc
  refine ⟨⟨_,_,fun h => hxy ((he x).symm.trans (h.trans (he y)))⟩,?_⟩
  intro k
  by_cases hk : k = i
  · subst k
    constructor <;> by_contra! hh
    · have eq (z : Fin n → Bool) : b z = c := by rw [← he,hh,Function.update_self]
      exact hxy ((eq x).trans (eq y).symm)
    · have eq (z : Fin n → Bool) : b z = !c := by
        rw [← he] 
        simpa only [Function.update_self] using hh (Function.update z i c)
      exact hxy ((eq x).trans (eq y).symm)
  · obtain ⟨⟨a,ha⟩,z,hz⟩ := hl k
    exact ⟨⟨Function.update a i c,by simpa [he,Function.update_of_ne hk] using ha⟩,
      ⟨Function.update z i c,by simpa [he,Function.update_of_ne hk] using hz⟩⟩
def edge {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → Bool) : Bool :=
  decide (∃ u v, G.Adj u v ∧ x u = true ∧ x v = true)

theorem edge_zero {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    edge G (fun _ => false) = false := by simp [edge]

theorem edge_single {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) :
    edge G (fun j => decide (j = i)) = false := by
  simp [edge]

theorem edge_complex {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : ∃ u v, G.Adj u v) : Complex (edge G) := by
  obtain ⟨u,v,huv⟩ := h
  have ht : edge G (fun _ => true) = true := decide_eq_true ⟨u,v,huv,rfl,rfl⟩
  refine ⟨⟨fun _ => true,fun _ => false, ?_⟩,fun i => ⟨⟨fun j => decide (j = i), ?_⟩, ⟨fun _ => false, ?_⟩⟩⟩
  · rw [ht,edge_zero G]; decide
  · rw [edge_single]; simp
  · rw [edge_zero]; exact Bool.noConfusion

def cut {n : Nat} (G : SimpleGraph (Fin n)) (i : Fin n) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ u ≠ i ∧ v ≠ i
  symm := ⟨fun _ _ ⟨h,a,b⟩ => ⟨h.symm,b,a⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

abbrev cutDec {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) :
    DecidableRel (cut G i).Adj := fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ u ≠ i ∧ v ≠ i))

theorem fix_edge {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n)
    (x : Fin n → Bool) :
    edge G (Function.update x i false) = @edge n (cut G i) (cutDec G i) x := by
  apply Bool.eq_iff_iff.mpr
  simp only [edge,decide_eq_true_eq]
  constructor
  · rintro ⟨u,v,huv,hu,hv⟩
    have hne (a : Fin n) (ha : Function.update x i false a = true) : a ≠ i := by
      rintro rfl
      simp at ha
    exact ⟨u,v,⟨huv,hne u hu,hne v hv⟩,by simpa [Function.update_of_ne (hne u hu)] using hu,
      by simpa [Function.update_of_ne (hne v hv)] using hv⟩
  · rintro ⟨u,v,⟨huv,hu,hv⟩,ha,hb⟩
    exact ⟨u,v,huv,by simpa [Function.update_of_ne hu] using ha,
      by simpa [Function.update_of_ne hv] using hb⟩

def Essential {n : Nat} (f : Fn n) (i : Fin n) : Prop :=
  ∃ x y, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y

theorem unused {n : Nat} (i : Fin n) (Q : List BinaryGate)
    (hu : ∀ g ∈ Q, g.left ≠ i.val ∧ g.right ≠ i.val)
    (x y : Fin n → Bool) (h : ∀ j, j ≠ i → x j = y j) :
    ∀ j, j ≠ i.val → val Q j x = val Q j y := by
  induction Q using List.reverseRecOn with
  | nil =>
    intro j hj
    by_cases h' : j < n
    · let a : Fin n := ⟨j,h'⟩
      exact (val_input [] a x).trans ((h a (fun he => hj (congrArg Fin.val he))).trans (val_input [] a y).symm)
    · rw [val_missing, val_missing] <;> simp <;> omega
  | append_singleton Q g ih =>
    have hQ := ih (fun a ha => hu a (List.mem_append_left _ ha))
    have hg := hu g (by simp)
    intro j hj
    rcases lt_trichotomy j (n+Q.length) with hl | rfl | hr
    · rw [val_old _ _ _ hl, val_old _ _ _ hl]
      exact hQ j hj
    · rw [val_new,val_new,hQ _ hg.1,hQ _ hg.2]
    · rw [val_missing, val_missing] <;> simp <;> omega

theorem save_one {n : Nat} {f b : Fn n} (i : Fin n) (c : Bool) (s : Nat)
    (he : Essential f i) (hc : Complex b) (hb : ∀ x, f (Function.update x i c) = b x)
    (hs : HasBinarySize n f s) : ∃ r, r + 1 ≤ s ∧ HasBinarySize n b r := by
  obtain ⟨C,hC,hf⟩ := hs
  have hval (x : Fin n → Bool) : val C.gates C.output x = f x := hf x
  obtain ⟨A,hA,ha⟩ := reduceInput i c C.gates
  have eq : (fun x => val C.gates C.output (Function.update x i c)) = b :=
    funext fun x => (hf _).trans (hb x)
  have hr := ha C.output
  change Rep A (fun x => val C.gates C.output (Function.update x i c)) at hr
  rw [eq] at hr
  refine ⟨A.length, ?_, realizeRep hc A hr⟩
  change C.gates.length ≤ s at hC
  suffices hn : 0 < (C.gates.filter (reads i.val)).length by omega
  by_contra! hn
  have hu : ∀ g ∈ C.gates, g.left ≠ i.val ∧ g.right ≠ i.val := by
    intro g hg
    by_contra! hh
    have : g ∈ C.gates.filter (reads i.val) :=
      List.mem_filter.mpr ⟨hg, decide_eq_true (by tauto)⟩
    have hp := List.length_pos_of_mem this
    omega
  by_cases ho : C.output = i.val
  · obtain ⟨x,y,hxy⟩ := hc.1
    have hh (z : Fin n → Bool) : b z = c := by
      rw [← hb, ← hval, ho, val_input, Function.update_self]
    exact hxy ((hh x).trans (hh y).symm)
  · obtain ⟨x,y,h,hxy⟩ := he
    exact hxy ((hf x).symm.trans ((unused i C.gates hu x y h _ ho).trans (hf y)))

theorem edge_essential {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n)
    (h : ∃ v, G.Adj i v) : Essential (edge G) i := by
  obtain ⟨v,hv⟩ := h
  refine ⟨fun j => decide (j = v),fun j => decide (j = i ∨ j = v),?_,?_⟩
  · intro j hj
    simp [hj]
  · have ht : edge G (fun j => decide (j = i ∨ j = v)) = true :=
      decide_eq_true ⟨i,v,hv,by simp,by simp⟩
    rw [ht, edge_single]
    decide

theorem save_vertex {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n)
    (hi : ∃ v, G.Adj i v) (hr : ∃ u v, G.Adj u v ∧ u ≠ i ∧ v ≠ i) (s : Nat)
    (hs : HasBinarySize n (edge G) s) :
    ∃ r, r + 1 ≤ s ∧ HasBinarySize n (@edge n (cut G i) (cutDec G i)) r :=
  save_one i false s (edge_essential G i hi) (@edge_complex n (cut G i) (cutDec G i) hr)
    (fix_edge G i) hs
theorem save_or {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (y : Fin n)
    (hy : ∀ v, ¬ G.Adj y v) (h : ∃ u v, G.Adj u v) (s : Nat)
    (hs : HasBinarySize n (fun x => x y || edge G x) s) :
    ∃ r, r + 1 ≤ s ∧ HasBinarySize n (edge G) r := by
  apply save_one y false s _ (edge_complex G h) _ hs
  · refine ⟨fun _ => false,fun j => decide (j = y),?_,?_⟩
    · intro j hj
      simp [hj]
    · simp [edge_zero]
  · intro x
    simp only [Function.update_self,Bool.false_or]
    rw [fix_edge]
    apply Bool.eq_iff_iff.mpr
    simp only [edge,decide_eq_true_eq]
    constructor
    · rintro ⟨u,v,⟨huv,_,_⟩,ha,hb⟩
      exact ⟨u,v,huv,ha,hb⟩
    · rintro ⟨u,v,huv,ha,hb⟩
      exact ⟨u,v,⟨huv,fun e => hy v (e ▸ huv),fun e => hy u (e ▸ huv.symm)⟩,ha,hb⟩
theorem countReaders {α : Type} (Q : List α) (p : α → Bool) :
    (Q.filter p).length = (Finset.univ.filter (fun k : Fin Q.length => p (Q.get k) = true)).card := by
  have eq (L : List α) : (L.filter p).length = (L.map (fun a => if p a then 1 else 0)).sum := by
    induction L with
    | nil => rfl
    | cons a l ih => cases h : p a <;> simp [h,ih]; omega
  rw [eq,Finset.card_filter]
  conv_lhs => rw [← List.ofFn_get Q,List.map_ofFn,List.sum_ofFn]
  rfl

theorem input_decomp {n : Nat} (Q : List BinaryGate) (o : Nat) (l : Fin n) (j : Fin Q.length)
    (ho : o ≠ l.val) (hr : (Q.get j).left = l.val ∨ (Q.get j).right = l.val)
    (hrest : ∀ k : Fin Q.length, k ≠ j → (Q.get k).left ≠ l.val ∧ (Q.get k).right ≠ l.val) :
    ∃ op : Bool → Bool → Bool, ∃ t : Fn n, ∀ x b,
      val Q o (Function.update x l b) = val (replaceGate Q j.val (op b (t x))) o x := by
  have ind (x : Fin n → Bool) (b : Bool) (k : Nat) (hk : k ≠ l.val) :
      atWire Q j.val k (Function.update x l b) = atWire Q j.val k x := by
    apply compareSeq (gateAt Q) (gateAt Q) _ _ (fun i => i = l.val) j.val _ _ k hk
    · intro i hi
      exact Function.update_of_ne (fun h => hi (congrArg Fin.val h)) _ _
    · intro k hk _ ih
      let i : Fin Q.length := ⟨k,by omega⟩
      obtain ⟨hl,hr⟩ := hrest i (fun he => by have := congrArg Fin.val he; change k = j.val at this; omega)
      have eqg : gateAt Q k = Q.get i := gateAt_eq Q i
      rw [eqg,ih _ hl,ih _ hr]
  have form : ∃ op : Bool → Bool → Bool, ∃ t : Fn n, ∀ x b,
      val Q (n+j.val) (Function.update x l b) = op b (t x) := by
    have eq (x : Fin n → Bool) (b : Bool) : val Q (n+j.val) (Function.update x l b) =
        (Q.get j).op (atWire Q j.val (Q.get j).left (Function.update x l b))
          (atWire Q j.val (Q.get j).right (Function.update x l b)) := by
      simpa only [prefix_full,gateAt_eq,atWire] using prefix_wire (gateAt Q) j.isLt (Function.update x l b)
    have inp (x : Fin n → Bool) (b : Bool) : atWire Q j.val l.val (Function.update x l b) = b :=
      (val_input _ l _).trans (Function.update_self ..)
    by_cases ha : (Q.get j).left = l.val
    · by_cases hb : (Q.get j).right = l.val
      · exact ⟨fun b _ => (Q.get j).op b b,fun _ => false,fun x b => by rw [eq,ha,hb,inp]⟩
      · exact ⟨(Q.get j).op,atWire Q j.val (Q.get j).right,fun x b => by rw [eq,ha,inp,ind _ _ _ hb]⟩
    · have hb := hr.resolve_left ha
      exact ⟨fun b a => (Q.get j).op a b,atWire Q j.val (Q.get j).left,
        fun x b => by rw [eq,hb,inp,ind _ _ _ ha]⟩
  obtain ⟨op,t,ht⟩ := form
  refine ⟨op,t,fun x b => ?_⟩
  exact force_agree Q j _ (fun i => i = l.val) _ _ o ho
    (fun _ hi => Function.update_of_ne (fun h => hi (congrArg Fin.val h)) _ _)
    (fun _ => ht x b) (fun k hk _ => ⟨Or.inl (hrest k hk).1,Or.inl (hrest k hk).2⟩)

theorem rows : ∀ op : Bool → Bool → Bool,
    (∃ b c, ∀ a, op b a = c) ∨ (∀ a, op false a = op true a) ∨
    (∀ a c, ∃ b, op b a = c) := by decide
theorem edge_minor {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (l w : Fin n)
    (hl : G.Adj l w) (hw : ∀ a, G.Adj l a → a = w) (x : Fin n → Bool) (b : Bool) :
    edge G (Function.update x l b) = ((b && x w) || @edge n (cut G l) (cutDec G l) x) := by
  have hn : w ≠ l := hl.ne.symm
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,Bool.and_eq_true,edge,decide_eq_true_eq]
  constructor
  · rintro ⟨u,v,h,hu,hv⟩
    by_cases ha : u = l
    · subst u
      obtain rfl := hw v h
      exact Or.inl ⟨by simpa using hu,by simpa [Function.update_of_ne hn] using hv⟩
    · by_cases hb : v = l
      · subst v
        obtain rfl := hw u h.symm
        exact Or.inl ⟨by simpa using hv,by simpa [Function.update_of_ne hn] using hu⟩
      · exact Or.inr ⟨u,v,⟨h,ha,hb⟩,by simpa [Function.update_of_ne ha] using hu,
          by simpa [Function.update_of_ne hb] using hv⟩
  · rintro (⟨hb,hx⟩ | ⟨u,v,⟨h,ha,hb⟩,hu,hv⟩)
    · exact ⟨l,w,hl,by simpa using hb,by simpa [Function.update_of_ne hn] using hx⟩
    · exact ⟨u,v,h,by simpa [Function.update_of_ne ha] using hu,
        by simpa [Function.update_of_ne hb] using hv⟩

theorem edge_one {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (l w : Fin n)
    (hl : G.Adj l w) (hw : ∀ a, G.Adj l a → a = w) (x : Fin n → Bool) :
    edge G (Function.update x l true) =
      (x w || @edge n (cut (cut G l) w) (@cutDec n (cut G l) (cutDec G l) w) x) := by
  let := cutDec G l
  rw [edge_minor G l w hl hw]
  cases he : x w with
  | true => simp
  | false =>
    have eq : Function.update x w false = x := by
      funext i
      by_cases h : i = w <;> simp [h,he]
    simpa [eq] using fix_edge (cut G l) w x

theorem leaf {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (l w : Fin n)
    (hl : G.Adj l w) (hw : ∀ a, G.Adj l a → a = w)
    (hr : ∃ u v, G.Adj u v ∧ u ≠ l ∧ u ≠ w ∧ v ≠ l ∧ v ≠ w) (s : Nat)
    (hs : HasBinarySize n (edge G) s) :
    ∃ r, (r+2 ≤ s ∧ HasBinarySize n (@edge n (cut G l) (cutDec G l)) r) ∨
      (r+3 ≤ s ∧ HasBinarySize n (@edge n (cut (cut G l) w) (@cutDec n (cut G l) (cutDec G l) w)) r) := by
  let H := cut G l
  let := cutDec G l
  let K := cut H w
  let := cutDec H w
  obtain ⟨u,v,gu,ul,uw,vl,vw⟩ := hr
  have eh : H.Adj u v := ⟨gu,ul,vl⟩
  have ek : K.Adj u v := ⟨eh,uw,vw⟩
  have hcH := edge_complex H ⟨u,v,eh⟩
  have hcK := edge_complex K ⟨u,v,ek⟩
  obtain ⟨C,hC,hf,hm⟩ := least hs
  have eqf : val C.gates C.output = edge G := funext hf
  have hc := edge_complex G ⟨l,w,hl⟩
  have hforce := forceSave (n := n) C (eqf ▸ hc) (eqf ▸ hm)
  have ho : C.output ≠ l.val := by
    intro h
    have ha := hf (fun j => decide (j = l))
    rw [h,val_input,edge_single] at ha
    simp at ha
  let R := Finset.univ.filter (fun k : Fin C.gates.length => reads l.val (C.gates.get k))
  have hcount : (C.gates.filter (reads l.val)).length = R.card := countReaders _ _
  by_cases many : 2 ≤ R.card
  · obtain ⟨A,ha,hsim⟩ := reduceInput l false C.gates
    have hrep := hsim C.output
    change Rep A (fun x => val C.gates C.output (Function.update x l false)) at hrep
    have eq : (fun x => val C.gates C.output (Function.update x l false)) = edge H :=
      funext fun x => (hf _).trans (fix_edge G l x)
    rw [eq] at hrep
    change C.gates.length ≤ s at hC
    exact ⟨A.length,Or.inl ⟨by omega,realizeRep hcH _ hrep⟩⟩
  have hex : R.Nonempty := by
    by_contra hem
    obtain ⟨x,y,h,hxy⟩ := edge_essential G l ⟨w,hl⟩
    apply hxy
    rw [← hf,← hf]
    apply unused l C.gates _ x y h _ ho
    intro a ha
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp ha
    have hn : k ∉ R := fun e => hem ⟨k,e⟩
    have hn' : (C.gates.get k).left ≠ l.val ∧ (C.gates.get k).right ≠ l.val := by simpa [R,reads] using hn
    exact hk ▸ hn'
  obtain ⟨j,hj⟩ := hex
  obtain ⟨op,t,ht⟩ := input_decomp (n := n) C.gates C.output l j ho
    (of_decide_eq_true (Finset.mem_filter.mp hj).2) (by
      intro k hk
      have hn : k ∉ R := fun e => hk ((Finset.card_le_one.mp (by omega : R.card ≤ 1)) k e j hj)
      simpa [R,reads] using hn)
  let F (c : Bool) : Fn n := val (replaceGate C.gates j.val c) C.output
  have he (x : Fin n → Bool) (b : Bool) : edge G (Function.update x l b) = F (op b (t x)) x :=
    (hf _).symm.trans (ht x b)
  let z : Fin n → Bool := fun a => decide (a = w)
  have hz (b : Bool) : edge G (Function.update z l b) = b := by
    rw [edge_minor G l w hl hw,edge_single]
    simp [z]
  have fixw (x : Fin n → Bool) (b : Bool) :
      edge G (Function.update (Function.update x w false) l b) = edge K x := by
    rw [edge_minor G l w hl hw,Function.update_self]
    simpa only [Bool.and_false,Bool.false_or] using fix_edge H w x
  rcases rows op with ⟨b,c,hb⟩ | same | perm
  · cases b with
    | false =>
      have eq : F c = edge H := funext fun x => by
        have hh := he x false
        rw [hb] at hh
        exact hh.symm.trans (fix_edge G l x)
      have hc' : Complex (F c) := eq.symm ▸ hcH
      obtain ⟨r,hr,hb⟩ := hforce j c hc'
      change HasBinarySize n (F c) r at hb
      exact ⟨r,Or.inl ⟨by omega,eq ▸ hb⟩⟩
    | true =>
      have eq : F c = fun x => x w || edge K x := funext fun x => by
        have hh := he x true
        rw [hb] at hh
        exact hh.symm.trans (edge_one G l w hl hw x)
      have restrict (x : Fin n → Bool) : F c (Function.update x w false) = edge K x := by
        rw [← hb (t (Function.update x w false)), ← he,fixw]
      obtain ⟨r,hr,hs⟩ := hforce j c (restrictComplex w false hcK restrict)
      change HasBinarySize n (F c) r at hs
      obtain ⟨q,hq,hb⟩ := save_or K w (fun _ h => h.2.1 rfl) ⟨u,v,ek⟩ r (eq ▸ hs)
      exact ⟨q,Or.inr ⟨by omega,hb⟩⟩
  · have hh := he z false
    rw [same,← he,hz,hz] at hh
    contradiction
  · let c := op true (t z)
    have restrict (x : Fin n → Bool) : F c (Function.update x w false) = edge K x := by
      obtain ⟨b,hb⟩ := perm (t (Function.update x w false)) c
      rw [← hb,← he,fixw]
    have hess : Essential (F c) w := by
      refine ⟨z,Function.update z w false,fun i hi => (Function.update_of_ne hi ..).symm,?_⟩
      have hh : F c z = true := (he z true).symm.trans (hz true)
      rw [hh,restrict,edge_single]
      decide
    obtain ⟨r,hr,hs⟩ := hforce j c (restrictComplex w false hcK restrict)
    obtain ⟨q,hq,hb⟩ := save_one w false r hess hcK restrict hs
    exact ⟨q,Or.inr ⟨by omega,hb⟩⟩
def walkAdj {n : Nat} (p : Nat → Fin n) (k : Nat) (a b : Fin n) : Prop :=
  ∃ t : Fin k, t.val+1 < k ∧ p t.val = a ∧ p (t.val+1) = b

def Different {n : Nat} (p : Nat → Fin n) (k : Nat) : Prop :=
  ∀ a < k, ∀ b < k, p a = p b → a = b

theorem diff_le {n : Nat} {p : Nat → Fin n} {k m : Nat} (hd : Different p k) (hm : m ≤ k) :
    Different p m := fun a ha b hb => hd a (by omega) b (by omega)

def pathG {n : Nat} (p : Nat → Fin n) (k : Nat) (hd : Different p k) : SimpleGraph (Fin n) where
  Adj a b := walkAdj p k a b ∨ walkAdj p k b a
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨t,ht,ha,hb⟩ | ⟨t,ht,ha,hb⟩ <;>
      have := hd t.val t.isLt (t.val+1) ht (ha.trans hb.symm) <;> omega⟩

abbrev pathDec {n : Nat} (p : Nat → Fin n) (k : Nat) (hd : Different p k) :
    DecidableRel (pathG p k hd).Adj := fun a b => by
  change Decidable ((∃ t : Fin k, t.val+1 < k ∧ p t.val = a ∧ p (t.val+1) = b) ∨
    (∃ t : Fin k, t.val+1 < k ∧ p t.val = b ∧ p (t.val+1) = a))
  infer_instance

theorem pathEdge {n : Nat} {p : Nat → Fin n} {k : Nat} (h : Different p k) {a : Nat} (ha : a+1 < k) :
    (pathG p k h).Adj (p a) (p (a+1)) := Or.inl ⟨⟨a,by omega⟩,ha,rfl,rfl⟩

theorem pathLeaf {n : Nat} {p : Nat → Fin n} {k : Nat} (h : Different p (k+2)) (v : Fin n)
    (hv : (pathG p (k+2) h).Adj (p (k+1)) v) : v = p k := by
  rcases hv with ⟨a,ha,he,hv⟩ | ⟨a,ha,hv,he⟩
  · have := h a a.isLt (k+1) (by omega) he
    omega
  · have := h (a.val+1) ha (k+1) (by omega) he
    have e : a.val = k := by omega
    simpa only [e] using hv.symm

theorem cutPath {n : Nat} {p : Nat → Fin n} {k : Nat} (h : Different p (k+1)) :
    cut (pathG p (k+1) h) (p k) = pathG p k (diff_le h (by omega)) := by
  ext a b
  have step (u v : Fin n) : (walkAdj p (k+1) u v ∧ u ≠ p k ∧ v ≠ p k) ↔ walkAdj p k u v := by
    constructor
    · rintro ⟨⟨t,ht,hu,hv⟩,_,hn⟩
      have he : t.val+1 ≠ k := fun e => hn (hv.symm.trans (congrArg p e))
      exact ⟨⟨t.val,by omega⟩,by change t.val+1 < _; omega,hu,hv⟩
    · rintro ⟨t,ht,hu,hv⟩
      refine ⟨⟨⟨t.val,by omega⟩,by change t.val+1 < _; omega,hu,hv⟩,?_,?_⟩
      · intro e
        have := h t (by omega) k (by omega) (hu.trans e)
        omega
      · intro e
        have := h (t.val+1) (by omega) k (by omega) (hv.trans e)
        omega
  change ((walkAdj p (k+1) a b ∨ walkAdj p (k+1) b a) ∧ a ≠ p k ∧ b ≠ p k) ↔ _
  change _ ↔ (walkAdj p k a b ∨ walkAdj p k b a)
  rw [← step a b,← step b a]
  tauto

theorem positive {n s : Nat} {f : Fn n} (h : Complex f) (hs : HasBinarySize n f s) : 1 ≤ s := by
  obtain ⟨C,hC,hf⟩ := hs
  by_contra! hz
  obtain ⟨Q,o⟩ := C
  change Q.length ≤ s at hC
  obtain rfl : Q = [] := List.length_eq_zero_iff.mp (by omega)
  by_cases ho : o < n
  · exact unary_input h ⟨o,ho⟩ id (fun x => (hf x).symm.trans (val_input [] ⟨o,ho⟩ x))
  · obtain ⟨x,y,hxy⟩ := h.1
    have eq (z : Fin n → Bool) : f z = false := (hf z).symm.trans (val_missing [] o (by simp; omega) z)
    exact hxy ((eq x).trans (eq y).symm)

theorem changeGraph {n r : Nat} {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : G = H) (hs : HasBinarySize n (edge G) r) : HasBinarySize n (edge H) r := by
  subst H
  rename_i d e
  obtain rfl : d = e := Subsingleton.elim _ _
  exact hs

theorem pathLower {n : Nat} (p : Nat → Fin n) (k : Nat) (h : Different p k) (s : Nat)
    (hs : HasBinarySize n (@edge n (pathG p k h) (pathDec p k h)) s) : 3*k/2 ≤ s+2 := by
  induction k using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    rcases k with _ | k
    · omega
    rcases k with _ | k
    · omega
    let G := pathG p (k+2) h
    let := pathDec p (k+2) h
    have hg : G.Adj (p k) (p (k+1)) := pathEdge h (by omega)
    have hc := edge_complex G ⟨_,_,hg⟩
    by_cases hz : k = 0
    · have := positive hc hs
      omega
    let H := cut G (p (k+1))
    let := cutDec G (p (k+1))
    have he : H = pathG p (k+1) (diff_le h (by omega)) := cutPath h
    have hprev (r : Nat) (hr : HasBinarySize n (edge H) r) : 3*(k+1)/2 ≤ r+2 :=
      ih (k+1) (by omega) _ r (@changeGraph n r _ _ _ (pathDec p (k+1) _) he hr)
    have distinct {a b : Nat} (ha : a < k+2) (hb : b < k+2) (hne : a ≠ b) : p a ≠ p b :=
      fun e => hne (h a ha b hb e)
    have base : G.Adj (p 0) (p 1) := pathEdge h (by omega)
    by_cases hk : k = 1
    · obtain ⟨r,hr,hs⟩ := save_vertex G (p (k+1)) ⟨_,hg.symm⟩
        ⟨_,_,base,distinct (by omega) (by omega) (by omega),distinct (by omega) (by omega) (by omega)⟩ s hs
      have := hprev r hs
      omega
    let K := cut H (p k)
    let := cutDec H (p k)
    have hk' : K = pathG p k (diff_le h (by omega)) := by
      change cut H (p k) = _
      rw [he,cutPath]
    obtain ⟨r,hh | hh⟩ := leaf G (p (k+1)) (p k) hg.symm (pathLeaf h)
      ⟨_,_,base,distinct (by omega) (by omega) (by omega),distinct (by omega) (by omega) (by omega),
        distinct (by omega) (by omega) (by omega),distinct (by omega) (by omega) (by omega)⟩ s hs
    · have := hprev r hh.2
      omega
    · have hr := ih k (by omega) _ r (@changeGraph n r K _ _ (pathDec p k _) hk' hh.2)
      omega
def Builds (n k : Nat) (P : (Fin n → Bool) → Prop) : Prop :=
  ∀ A : List BinaryGate, ∃ B : List BinaryGate, ∃ i : Nat,
    B.length ≤ k ∧ i < n + (A ++ B).length ∧
    ∀ x, (W (A ++ B) (List.ofFn x)).getD i false = true ↔ P x

theorem input {n : Nat} (a : Fin n) : Builds n 0 (fun x => x a = true) := by
  intro A
  refine ⟨[], a.val, by simp, by simp; omega, ?_⟩
  intro x
  rw [W_input _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD, a.isLt]

theorem pair {n k l : Nat} {P Q : (Fin n → Bool) → Prop}
    (op : Bool → Bool → Bool) (R : Prop → Prop → Prop)
    (hop : ∀ b c, op b c = true ↔ R (b = true) (c = true))
    (hp : Builds n k P) (hq : Builds n l Q) :
    Builds n (k + l + 1) (fun x => R (P x) (Q x)) := by
  intro A
  obtain ⟨B, i, hk, hi, he⟩ := hp A
  obtain ⟨D, j, hl, _, hj⟩ := hq (A ++ B)
  let g : BinaryGate := ⟨op, i, j⟩
  let E := (A ++ B) ++ D
  refine ⟨(B ++ D) ++ [g], n + E.length, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  · simp [E]
  · intro x
    have eqs : A ++ ((B ++ D) ++ [g]) = E ++ [g] := by simp [E]
    have last := W_last E g (List.ofFn x)
    rw [List.length_ofFn] at last
    rw [eqs, last]
    change op ((W E (List.ofFn x)).getD i false) ((W E (List.ofFn x)).getD j false) = true ↔ _
    rw [hop, W_getD_prefix _ D _ _ (by simpa using hi), he, hj]

theorem both {n k l : Nat} {P Q : (Fin n → Bool) → Prop}
    (hp : Builds n k P) (hq : Builds n l Q) : Builds n (k + l + 1) (fun x => P x ∧ Q x) :=
  pair Bool.and And (by simp) hp hq

theorem eitherB {n k l : Nat} {P Q : (Fin n → Bool) → Prop}
    (hp : Builds n k P) (hq : Builds n l Q) : Builds n (k + l + 1) (fun x => P x ∨ Q x) :=
  pair Bool.or Or (by simp) hp hq

theorem changeB {n k l : Nat} {P Q : (Fin n → Bool) → Prop}
    (hp : Builds n k P) (hkl : k ≤ l) (h : ∀ x, P x ↔ Q x) : Builds n l Q := by
  intro A
  obtain ⟨B, i, hk, hi, he⟩ := hp A
  exact ⟨B, i, hk.trans hkl, hi, fun x => (he x).trans (h x)⟩

theorem realize {n k : Nat} {P : (Fin n → Bool) → Prop} [DecidablePred P]
    (hp : Builds n k P) : HasBinarySize n (fun x => decide (P x)) k := by
  obtain ⟨B, i, hk, _, he⟩ := hp []
  refine ⟨⟨B, i⟩, hk, ?_⟩
  intro x
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  change (W B (List.ofFn x)).getD i false = true ↔ P x
  simpa only [List.nil_append] using he x

def vertex {n : Nat} (hn : 0 < n) (a : Nat) : Fin n :=
  ⟨a % n, Nat.mod_lt _ hn⟩

def segment {n : Nat} (hn : 0 < n) (a k : Nat) (x : Fin n → Bool) : Prop :=
  ∃ i : Nat, a ≤ i ∧ i < a + k ∧ x (vertex hn i) = true ∧ x (vertex hn (i + 1)) = true

theorem twoEdges {n : Nat} (hn : 0 < n) (a : Nat) :
    Builds n 2 (segment hn a 2) := by
  apply changeB (both (input (vertex hn (a + 1)))
    (eitherB (input (vertex hn a)) (input (vertex hn (a + 2))))) (by decide)
  intro x
  constructor
  · rintro ⟨hm, hl | hr⟩
    · exact ⟨a, by omega, by omega, hl, hm⟩
    · exact ⟨a + 1, by omega, by omega, hm, hr⟩
  · rintro ⟨i, hi, hj, hl, hr⟩
    rcases show i = a ∨ i = a + 1 by omega with rfl | rfl
    · exact ⟨hr, Or.inl hl⟩
    · exact ⟨hl, Or.inr hr⟩

theorem segBuild {n : Nat} (hn : 0 < n) (k : Nat) (hk : 0 < k) (a : Nat) :
    Builds n (k + (k + 1) / 2 - 1) (segment hn a k) := by
  induction k using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    rcases k with _ | k
    · omega
    rcases k with _ | k
    · apply changeB (both (input (vertex hn a)) (input (vertex hn (a + 1)))) (by decide)
      intro x
      constructor
      · rintro ⟨hl, hr⟩
        exact ⟨a, by omega, by omega, hl, hr⟩
      · rintro ⟨i, hi, hj, hl, hr⟩
        obtain rfl : i = a := by omega
        exact ⟨hl, hr⟩
    by_cases hz : k = 0
    · subst k
      exact twoEdges hn a
    · have rest := ih k (by omega) (by omega) (a + 2)
      apply changeB (eitherB (twoEdges hn a) rest) (by omega)
      intro x
      constructor
      · rintro (⟨i, hi, hj, hl, hr⟩ | ⟨i, hi, hj, hl, hr⟩) <;>
          exact ⟨i, by omega, by omega, hl, hr⟩
      · rintro ⟨i, hi, hj, hl, hr⟩
        by_cases ht : i < a + 2
        · exact Or.inl ⟨i, hi, ht, hl, hr⟩
        · exact Or.inr ⟨i, by omega, by omega, hl, hr⟩

def pathFn (n : Nat) (x : Fin n → Bool) := decide (∃ i j : Fin n,
  i.val+1 = j.val ∧ x i = true ∧ x j = true)

theorem pathBound (n s : Nat) : HasBinarySize n (pathFn n) s ↔ 3*n/2 ≤ s+2 := by
  by_cases hn : n ≤ 1
  · have eq (x : Fin n → Bool) : pathFn n x = false := by
      simp only [pathFn,decide_eq_false_iff_not]
      rintro ⟨i,j,h,_⟩
      omega
    constructor
    · intro _
      omega
    · intro _
      refine ⟨⟨[],n⟩,Nat.zero_le _,fun x => ?_⟩
      rw [eq]
      exact val_missing [] n (by simp) x
  have hp : 0 < n := by omega
  let p := vertex hp
  have emb (a : Nat) (ha : a < n) : (p a).val = a := Nat.mod_eq_of_lt ha
  have hd : Different p n := by
    intro a ha b hb h
    simpa only [emb a ha,emb b hb] using congrArg Fin.val h
  constructor
  · rintro ⟨C,hC,hf⟩
    apply pathLower p n hd s
    refine ⟨C,hC,fun x => (hf x).trans ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp only [pathFn,edge,decide_eq_true_eq]
    change _ ↔ ∃ a b, (walkAdj p n a b ∨ walkAdj p n b a) ∧ _
    constructor
    · rintro ⟨i,j,he,hi,hj⟩
      exact ⟨i,j,Or.inl ⟨i,by omega,Fin.ext (emb _ i.isLt),Fin.ext (by rw [emb _ (by omega),he])⟩,hi,hj⟩
    · rintro ⟨a,b,(⟨i,h,ha,hb⟩ | ⟨i,h,hb,ha⟩),ea,eb⟩
      · exact ⟨a,b,by rw [← ha,← hb,emb _ i.isLt,emb _ h],ea,eb⟩
      · exact ⟨b,a,by rw [← hb,← ha,emb _ i.isLt,emb _ h],eb,ea⟩
  · intro hs
    apply realize
    apply changeB (segBuild hp (n-1) (by omega) 0) (by omega)
    intro x
    constructor
    · rintro ⟨i,_,hi,ea,eb⟩
      exact ⟨p i,p (i+1),by rw [emb _ (by omega),emb _ (by omega)],ea,eb⟩
    · rintro ⟨i,j,he,ea,eb⟩
      refine ⟨i.val,by omega,by omega,?_,?_⟩
      · change x (p i.val) = true
        rw [show p i.val = i from Fin.ext (emb _ i.isLt)]
        exact ea
      · change x (p (i.val+1)) = true
        rw [show p (i.val+1) = j from Fin.ext (by rw [emb _ (by omega),he])]
        exact eb

end PEqualNP.Outside.L_meta_409_aux

theorem PEqualNP.Outside.L_meta_409 :
∀ n s : ℕ, PEqualNP.MetaComplexity.HasBinarySize n (fun x : Fin n → Bool => decide (∃ i j : Fin n, i.val + 1 = j.val ∧ x i = true ∧ x j = true)) s ↔ 3 * n / 2 ≤ s + 2 := by
  intro n s
  exact PEqualNP.Outside.L_meta_409_aux.pathBound n s
