import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61174_aux
namespace HeightExtension

def bitInt (b : Bool) : ℤ := if b then 1 else 0

theorem bit_step {a b : Bool} (e : a ≠ b) :
    bitInt b - bitInt a = 1 ∨ bitInt b - bitInt a = -1 := by
  cases a <;> cases b <;> norm_num [bitInt] at *

variable {V : Type*} {G : SimpleGraph V}

theorem walk_parity (side : V → Bool) (bip : ∀ a b, G.Adj a b → side a ≠ side b)
    {a b : V} (p : G.Walk a b) :
    ((p.length : ℤ) - (bitInt (side b) - bitInt (side a))) % 2 = 0 := by
  induction p with
  | nil => simp
  | @cons u v w near p ih =>
    have e := bit_step (bip u v near)
    simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
    omega

theorem dist_parity (connected : G.Connected) (side : V → Bool)
    (bip : ∀ a b, G.Adj a b → side a ≠ side b) (a b : V) :
    ((G.dist a b : ℤ) - (bitInt (side b) - bitInt (side a))) % 2 = 0 := by
  obtain ⟨p,e⟩ := connected.exists_walk_length_eq_dist a b
  rw [← e]
  exact walk_parity side bip p

theorem walk_limit (H : V → ℤ) (slope : ∀ a b, G.Adj a b → |H a-H b|=1)
    {a b : V} (p : G.Walk a b) : H b-H a ≤ (p.length:ℤ) := by
  induction p with
  | nil => simp
  | @cons u v w e p ih =>
    have upper := neg_le_abs (H u-H v)
    rw [slope u v e] at upper
    simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
    omega

theorem dist_limit (connected : G.Connected) (H : V → ℤ)
    (slope : ∀ a b, G.Adj a b → |H a-H b|=1) (a b : V) :
    H b-H a ≤ (G.dist a b:ℤ) := by
  obtain ⟨p,e⟩ := connected.exists_walk_length_eq_dist a b
  rw [← e]
  exact walk_limit H slope p

theorem extend [Fintype V] (connected : G.Connected) (side : V → Bool)
    (bip : ∀ a b, G.Adj a b → side a ≠ side b)
    (pin : V → Prop) (value : V → ℤ)
    (parity : ∀ a, pin a → (value a-bitInt (side a)) % 2=0)
    (bounded : ∀ a b, pin a → pin b → value b-value a ≤ (G.dist a b:ℤ)) :
    ∃ H : V → ℤ, (∀ a, pin a → H a = value a) ∧
      ∀ a b, G.Adj a b → |H a-H b|=1 := by
  classical
  by_cases occupied : ∃ a, pin a
  · let pins := (Finset.univ : Finset V).filter pin
    let score (a b : V) : ℤ := value a+(G.dist a b:ℤ)
    let values (b : V) := pins.image (fun a => score a b)
    have nonempty (b : V) : (values b).Nonempty := by
      obtain ⟨a,h⟩ := occupied
      exact ⟨score a b,Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩⟩
    let H (b : V) := (values b).min' (nonempty b)
    have minimize (a b : V) (ha : pin a) : H b ≤ score a b :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩)
    have attainable (b : V) : ∃ a, pin a ∧ H b = score a b := by
      obtain ⟨a,ha,e⟩ := Finset.mem_image.mp (Finset.min'_mem (values b) (nonempty b))
      exact ⟨a,(Finset.mem_filter.mp ha).2,e.symm⟩
    have exactPins (b : V) (hb : pin b) : H b = value b := by
      have top := minimize b b hb
      have low : value b ≤ H b := by
        obtain ⟨a,ha,e⟩ := attainable b
        rw [e]
        have u := bounded a b ha hb
        dsimp [score]
        omega
      simp [score] at top
      exact le_antisymm top low
    have edgeUpper (a b : V) (e : G.Adj a b) : H b ≤ H a+1 := by
      obtain ⟨s,hs,eq⟩ := attainable a
      have upper := minimize s b hs
      have tri := connected.dist_triangle (u:=s) (v:=a) (w:=b)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr e] at tri
      dsimp [score] at upper eq
      omega
    have heightPar (a : V) : (H a-bitInt (side a)) % 2=0 := by
      obtain ⟨s,hs,e⟩ := attainable a
      have p := parity s hs
      have pd := dist_parity connected side bip s a
      dsimp [score] at e
      omega
    refine ⟨H,exactPins,fun a b e => ?_⟩
    have u := edgeUpper a b e
    have v := edgeUpper b a e.symm
    have pa := heightPar a
    have pb := heightPar b
    rcases bit_step (bip a b e) with w | w
    · have k : H a-H b=1 ∨ H a-H b= -1 := by omega
      rcases k with x | x <;> norm_num [x]
    · have k : H a-H b=1 ∨ H a-H b= -1 := by omega
      rcases k with x | x <;> norm_num [x]
  · refine ⟨fun a => bitInt (side a),fun a ha => (occupied ⟨a,ha⟩).elim,?_⟩
    intro a b e
    rcases bit_step (bip b a e.symm) with h | h <;> norm_num [h]

end HeightExtension

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev BitFn (n : Nat) := (Fin n → Bool) → Bool

structure Bank (n : Nat) where
  gates : List Gate
  mono : Monotone2 ⟨gates,0⟩
  back : ReadsBack n ⟨gates,0⟩

namespace Bank
variable {n : Nat}

def val (B : Bank n) (i : Nat) (x : Fin n → Bool) : Bool :=
  ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)).getD i false

def dep (B : Bank n) (i : Nat) : Nat := (⟨B.gates,i⟩ : Circuit).depth n

def Has (B : Bank n) (d : Nat) (f : BitFn n) : Prop :=
  ∃ i < n + B.gates.length, B.dep i ≤ d ∧ ∀ x, B.val i x = f x

def Ext (B D : Bank n) : Prop := ∀ {d f}, B.Has d f → D.Has d f

def Grow (B : Bank n) (cost : Nat) (p : Bank n → Prop) : Prop :=
  ∃ D, B.Ext D ∧ D.gates.length ≤ B.gates.length + cost ∧ p D

def empty (n : Nat) : Bank n := ⟨[],by simp [Monotone2],by simp [ReadsBack]⟩

lemma input (i : Fin n) : (empty n).Has 0 (fun x => x i) := by
  refine ⟨i,i.isLt,?_,?_⟩
  · simp [dep,empty,Circuit.depth,Circuit.depths,List.getD_eq_getElem?_getD,i.isLt]
  · intro x
    simp [val,empty,Circuit.wires,List.getD_eq_getElem?_getD,i.isLt]

lemma Has.raise {B : Bank n} {a b f} (h : B.Has a f) (le : a ≤ b) : B.Has b f := by
  obtain ⟨i,h,d,e⟩:=h
  exact ⟨i,h,d.trans le,e⟩

lemma Grow.pure (B : Bank n) {p : Bank n → Prop} (h : p B) : B.Grow 0 p :=
  ⟨B,fun h => h,by omega,h⟩

lemma Grow.weaken {B : Bank n} {p q : Bank n → Prop} {a b : Nat} (h : B.Grow a p)
    (hab : a ≤ b) (hpq : ∀ D, p D → q D) : B.Grow b q := by
  obtain ⟨D,e,c,t⟩ := h
  exact ⟨D,e,by omega,hpq D t⟩

lemma Grow.bind {B : Bank n} {p q : Bank n → Prop} {a b : Nat} (h : B.Grow a p)
    (f : ∀ D, B.Ext D → p D → D.Grow b q) : B.Grow (a+b) q := by
  obtain ⟨D,e,c,t⟩ := h
  obtain ⟨E,e',c',t'⟩ := f D e t
  exact ⟨E,fun h => e' (e h),by omega,t'⟩

private lemma wireLen (gs : List Gate) (x : List Bool) :
    ((⟨gs,0⟩ : Circuit).wires x).length = x.length+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    simp [Circuit.wires,List.foldl_append] at ih ⊢
    omega

private lemma depthLen (gs : List Gate) (n : Nat) :
    ((⟨gs,0⟩ : Circuit).depths n).length = n+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.depths]
  | append_singleton gs g ih =>
    simp [Circuit.depths,List.foldl_append] at ih ⊢
    omega

private lemma gate (B : Bank n) (g : Gate) (d : Nat)
    (ok : g.op ∈ ({GateOp.and, .or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (back : ∀ i ∈ g.inputs, i < n+B.gates.length)
    (bound : (g.inputs.map B.dep).foldr max 0 ≤ d) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => g.op.eval (g.inputs.map fun i => B.val i x))) := by
  let D : Bank n :=
    { gates := B.gates ++ [g]
      mono := by
        intro g' h
        change g' ∈ B.gates ++ [g] at h
        rcases List.mem_append.mp h with h|h
        · exact B.mono g' h
        · simpa using (show g' = g from List.mem_singleton.mp h) ▸ ok
      back := by
        intro j hj w hw
        change j < (B.gates ++ [g]).length at hj
        change w ∈ ((B.gates ++ [g]).getD j _).inputs at hw
        by_cases h : j < B.gates.length
        · rw [List.getD_append _ _ _ _ h] at hw
          exact B.back j h w hw
        · have he : j = B.gates.length := by simp at hj; omega
          subst j
          simp at hw
          exact back w hw }
  have hv (x : Fin n → Bool) :
      ((⟨D.gates,0⟩ : Circuit).wires (List.ofFn x)) =
        ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)) ++
        [g.op.eval (g.inputs.map fun i => B.val i x)] := by
    simp [D,val,Circuit.wires,List.foldl_append]
  have hd : ((⟨D.gates,0⟩ : Circuit).depths n) =
      ((⟨B.gates,0⟩ : Circuit).depths n) ++ [(g.inputs.map B.dep).foldr max 0+1] := by
    simp [D,Circuit.depths,List.foldl_append]
    rfl
  have hl (x : Fin n → Bool) :
      ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)).length = n+B.gates.length := by
    simp [wireLen]
  have dh := depthLen B.gates n
  have depthAt (C : Bank n) (i : Nat) : C.dep i = ((⟨C.gates,0⟩ : Circuit).depths n).getD i 0 := rfl
  refine ⟨D,?_,by simp [D],n+B.gates.length,by simp [D],?_,?_⟩
  · intro dz f hf
    obtain ⟨i,hi,dd,he⟩ := hf
    refine ⟨i,by simp [D]; omega,?_,?_⟩
    · rwa [depthAt,hd,List.getD_append _ _ _ _ (by omega)]
    · intro x
      unfold val
      rw [hv,List.getD_append _ _ _ _ (by rw [hl]; exact hi)]
      exact he x
  · rw [depthAt,hd,←dh]
    simpa [List.getD_eq_getElem?_getD] using Nat.succ_le_succ bound
  · intro x
    unfold val
    rw [hv,← hl x]
    simp [val,List.getD_eq_getElem?_getD]

lemma const (B : Bank n) (b : Bool) : B.Grow 1 (fun D => D.Has 1 (fun _ => b)) := by
  cases b with
  | false => simpa [GateOp.eval] using B.gate ⟨.or,[]⟩ 0 (by simp) (by simp) (by simp)
  | true => simpa [GateOp.eval] using B.gate ⟨.and,[]⟩ 0 (by simp) (by simp) (by simp)

lemma meet {B : Bank n} {d} {f g : BitFn n} (a : B.Has d f) (b : B.Has d g) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => f x && g x)) := by
  obtain ⟨i,hi,di,he⟩ := a
  obtain ⟨j,hj,dj,hf⟩ := b
  simpa [GateOp.eval,he,hf] using B.gate ⟨.and,[i,j]⟩ d (by simp) (by simp [hi,hj]) (by simp [di,dj])

lemma join {B : Bank n} {d} {f g : BitFn n} (a : B.Has d f) (b : B.Has d g) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => f x || g x)) := by
  obtain ⟨i,hi,di,he⟩ := a
  obtain ⟨j,hj,dj,hf⟩ := b
  simpa [GateOp.eval,he,hf] using B.gate ⟨.or,[i,j]⟩ d (by simp) (by simp [hi,hj]) (by simp [di,dj])

lemma collectList {α : Type} (B : Bank n) (l : List α) (cost : Nat) (P : α → Bank n → Prop)
    (mono : ∀ {B D : Bank n}, B.Ext D → ∀ i,P i B → P i D)
    (emit : ∀ D : Bank n, B.Ext D → ∀ i ∈ l, D.Grow cost (P i)) :
    B.Grow (l.length*cost) (fun D => ∀ i ∈ l, P i D) := by
  induction l with
  | nil => simpa using (Grow.pure B (p:=fun D => ∀ i ∈ ([] : List α), P i D) (by simp))
  | cons a l ih =>
    have t := ih (fun D e i hi => emit D e i (by simp [hi]))
    have out := t.bind (b:=cost) (q:=fun E => ∀ i ∈ a::l, P i E) (by
      intro D e haveL
      obtain ⟨E,e',c',ha⟩ := emit D e a (by simp)
      refine ⟨E,e',c',?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | h
      · exact ha
      · exact mono e' i (haveL i h))
    simpa [Nat.succ_mul] using out

def Wire (B : Bank n) (f : BitFn n) : Prop := ∃ d, B.Has d f

theorem Wire.extend {B D : Bank n} {f : BitFn n} (h : B.Wire f) (ext : B.Ext D) : D.Wire f :=
  ⟨h.choose,ext h.choose_spec⟩

theorem literal {B : Bank n} (ext : (Bank.empty n).Ext B) (i : Fin n) :
    B.Wire (fun x => x i) := ⟨0,ext (Bank.input i)⟩

theorem constant (B : Bank n) (b : Bool) : B.Grow 1 (fun D => D.Wire (fun _ => b)) :=
  (B.const b).weaken le_rfl (fun _ h => ⟨1,h⟩)

theorem andWire {B : Bank n} {f g : BitFn n} (hf : B.Wire f) (hg : B.Wire g) :
    B.Grow 1 (fun D => D.Wire (fun x => f x && g x)) := by
  obtain ⟨df,hf⟩ := hf
  obtain ⟨dg,hg⟩ := hg
  let d := max df dg
  have w := Bank.meet (hf.raise (le_max_left df dg)) (hg.raise (le_max_right df dg))
  exact w.weaken le_rfl (fun _ h => ⟨d+1,h⟩)

theorem orWire {B : Bank n} {f g : BitFn n} (hf : B.Wire f) (hg : B.Wire g) :
    B.Grow 1 (fun D => D.Wire (fun x => f x || g x)) := by
  obtain ⟨df,hf⟩ := hf
  obtain ⟨dg,hg⟩ := hg
  let d := max df dg
  have w := Bank.join (hf.raise (le_max_left df dg)) (hg.raise (le_max_right df dg))
  exact w.weaken le_rfl (fun _ h => ⟨d+1,h⟩)

theorem collect {A : Type} [Fintype A] (B : Bank n) (cost : ℕ) (P : A → Bank n → Prop)
    (keep : ∀ {B D : Bank n}, B.Ext D → ∀ i, P i B → P i D)
    (emit : ∀ D : Bank n, B.Ext D → ∀ i, D.Grow cost (P i)) :
    B.Grow (Fintype.card A * cost) (fun D => ∀ i, P i D) := by
  classical
  simpa using B.collectList (Finset.univ : Finset A).toList cost P keep (fun D e i _ => emit D e i)

end Bank

namespace Bank

variable {n : ℕ}

private theorem goodAllList (B : Bank n) (l : List (BitFn n)) (w : ∀ f ∈ l, B.Wire f) :
    B.Grow (l.length + 1) (fun D => D.Wire (fun x => l.all fun f => f x)) := by
  induction l with
  | nil => simpa using B.constant true
  | cons f l ih =>
    have rest := ih (fun g hg => w g (List.mem_cons_of_mem _ hg))
    have next := rest.bind (b := 1) (fun _ e hRest =>
      andWire ((w f (List.mem_cons_self)).extend e) hRest)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using next

noncomputable def all {A : Type} [Fintype A] (f : A → BitFn n) : BitFn n :=
  fun x => (Finset.univ : Finset A).toList.all (fun i => f i x)

theorem all_true {A : Type} [Fintype A] (f : A → BitFn n) (x : Fin n → Bool) :
    all f x = true ↔ ∀ a, f a x = true := by
  classical
  simp [all,List.all_eq_true]

theorem andAll {A : Type} [Fintype A] (B : Bank n) (f : A → BitFn n)
    (w : ∀ a, B.Wire (f a)) :
    B.Grow (Fintype.card A + 1) (fun D => D.Wire (all f)) := by
  classical
  let source := (Finset.univ : Finset A).toList
  have need (g : BitFn n) (hg : g ∈ source.map f) : B.Wire g := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact w i
  have e : (fun x => (source.map f).all fun g => g x) = all f := by
    funext x
    simp [all,source,List.all_map,Function.comp_def]
  rw [← e]
  simpa [source] using goodAllList B (source.map f) need

variable {n : ℕ}

private theorem anyList (B : Bank n) (l : List (BitFn n)) (w : ∀ f ∈ l, B.Wire f) :
    B.Grow (l.length + 1) (fun D => D.Wire (fun x => l.any fun f => f x)) := by
  induction l with
  | nil => simpa using B.constant false
  | cons f l ih =>
    have rest := ih (fun g hg => w g (List.mem_cons_of_mem _ hg))
    have next := rest.bind (b := 1) (fun _ e hRest =>
      orWire ((w f (List.mem_cons_self)).extend e) hRest)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using next

noncomputable def any {A : Type} [Fintype A] (f : A → BitFn n) : BitFn n :=
  fun x => (Finset.univ : Finset A).toList.any (fun i => f i x)

theorem any_true {A : Type} [Fintype A] (f : A → BitFn n) (x : Fin n → Bool) :
    any f x = true ↔ ∃ a, f a x = true := by
  classical
  simp [any,List.any_eq_true]

theorem orAll {A : Type} [Fintype A] (B : Bank n) (f : A → BitFn n)
    (w : ∀ a, B.Wire (f a)) :
    B.Grow (Fintype.card A + 1) (fun D => D.Wire (any f)) := by
  classical
  let source := (Finset.univ : Finset A).toList
  have need (g : BitFn n) (hg : g ∈ source.map f) : B.Wire g := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact w i
  have e : (fun x => (source.map f).any fun g => g x) = any f := by
    funext x
    simp [any,source,List.any_map,Function.comp_def]
  rw [← e]
  simpa [source] using anyList B (source.map f) need

end Bank

def color (z : ℤ) : Fin 3 :=
  ⟨(z % 3).toNat,by have h:=Int.emod_lt_of_pos z (by decide : (0:ℤ) < 3); omega⟩

theorem color_val (z : ℤ) : ((color z).val:ℤ)=z % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
theorem color_zero {z : ℤ} (h : z % 3=0) : color z=0 := by
  apply Fin.ext
  exact Int.ofNat_inj.mp ((color_val z).trans h)

end PEqualNP.Outside.L_meta_61174_aux

namespace PEqualNP.Outside.L_meta_61174_aux
abbrev Pins (p : ℕ) := Fin (p+1)
def improve {P : Type*} (d : P → P → ℕ) (k : P) (i j : P) := min (d i j) (d i k+d k j)
lemma fall {P : Type*} (L : List P) (d : P → P → ℕ) (i j : P) : (L.foldl improve d) i j ≤ d i j := by
  induction L generalizing d with
  | nil => exact le_rfl
  | cons k L ih => exact (ih (improve d k)).trans (min_le_left _ _)
def respects {P : Type*} (d : P → P → ℕ) (h : P → ℤ) := ∀ i j,h j-h i ≤ (d i j : ℤ)
lemma keepDistances {P : Type*} (L : List P) (d : P → P → ℕ) (h : P → ℤ) : respects (L.foldl improve d) h ↔ respects d h := by
  constructor
  · intro mx i j
    exact (mx i j).trans (by exact_mod_cast fall L d i j)
  · intro mx
    induction L generalizing d with
    | nil => exact mx
    | cons k L ih =>
      apply ih (improve d k)
      intro i j
      simp only [improve,Nat.cast_min,Nat.cast_add,le_min_iff]
      exact ⟨mx i j,by have a:=mx i k;have b:=mx k j;omega⟩
noncomputable def base {p} (n : ℕ) (cost : Pins p → Pins p → ℕ) (E : SimpleGraph (Pins p)) (a c : Pins p) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if a=c then 0 else if E.Adj a c then cost a c else n+1
noncomputable def close {p} (n : ℕ) (cost : Pins p → Pins p → ℕ) (E : SimpleGraph (Pins p)) :=
  (List.finRange (p+1)).foldl improve (base n cost E)
noncomputable def canonical {p} (n : ℕ) (cost : Pins p → Pins p → ℕ) := close n cost ⊤
def diameter {p} (d : Pins p → Pins p → ℕ) := Finset.univ.sup (fun a => Finset.univ.sup (d a))
lemma smaller {p} (n : ℕ) (cost : Pins p → Pins p → ℕ) (i j : Pins p) : canonical n cost i j ≤ cost i j := by
  apply (fall _ _ _ _).trans
  by_cases eq : i=j <;> simp [base,eq]
lemma diag {p} (n : ℕ) (cost : Pins p → Pins p → ℕ) (i : Pins p) : canonical n cost i i=0 := by
  apply Nat.eq_zero_of_le_zero
  apply (fall _ _ _ _).trans
  simp [base]
lemma toDiam {p} (D : Pins p → Pins p → ℕ) (i j : Pins p) : D i j ≤ diameter D :=
  (Finset.le_sup (f:=D i) (Finset.mem_univ j)).trans (Finset.le_sup (f:=fun i => Finset.univ.sup (D i)) (Finset.mem_univ i))
lemma diamBound {p} (n : ℕ) (cost : Pins p → Pins p → ℕ) (cap : ∀ i j,cost i j ≤ n/6) :
    diameter (canonical n cost) ≤ n/6 := by
  exact Finset.sup_le (fun i _ => Finset.sup_le (fun j _ => (smaller n cost i j).trans (cap i j)))
lemma exactTop {p} (n : ℕ) (cost : Pins p → Pins p → ℕ) (h : Pins p → ℤ) :
    respects (canonical n cost) h ↔ respects cost h := by
  constructor
  · exact fun H i j => (H i j).trans (by exact_mod_cast smaller n cost i j)
  · intro H
    apply (keepDistances ..).mpr
    intro i j
    by_cases eq : i=j
    · subst j;simp [base]
    · simpa [base,eq] using H i j
lemma fromEdges {p} (n : ℕ) (cost : Pins p → Pins p → ℕ) (cap : ∀ i j,cost i j ≤ n/6)
    (E : SimpleGraph (Pins p)) (closure : ∀ i j,close n cost E i j=canonical n cost i j) (h : Pins p → ℤ)
    (box : ∀ i, -(diameter (canonical n cost):ℤ) ≤ h i ∧ h i ≤ diameter (canonical n cost))
    (edges : ∀ i j,E.Adj i j → h j-h i ≤ canonical n cost i j) : respects (canonical n cost) h := by
  have lo := diamBound n cost cap
  have hh : respects (base n cost E) h := by
    intro i j
    by_cases eq : i=j
    · subst j;simp [base]
    · by_cases adj : E.Adj i j
      · simpa [base,eq,adj] using (edges i j adj).trans (by exact_mod_cast smaller n cost i j)
      · simp [base,eq,adj]
        have a := box i
        have b := box j
        omega
  have ok := (keepDistances (List.finRange (p+1)) _ h).mpr hh
  exact fun i j => (closure i j) ▸ ok i j
lemma anchored {p} (D : Pins p → Pins p → ℕ) (h : Pins p → ℤ) (ok : respects D h) (a i : Pins p) :
    -(diameter D : ℤ) ≤ h i-h a ∧ h i-h a ≤ diameter D := by
  have l := ok i a
  have r := ok a i
  have x := toDiam D i a
  have y := toDiam D a i
  omega
lemma aliasEq {p} (D : Pins p → Pins p → ℕ) (zero : ∀ i,D i i=0) (h : Pins p → ℤ) (ok : respects D h)
    {a b : Pins p} (rows : D a=D b) : h a=h b := by
  have e := congrFun rows a
  have f := congrFun rows b
  have l := ok a b
  have r := ok b a
  rw [zero] at e f
  omega
end PEqualNP.Outside.L_meta_61174_aux

namespace PEqualNP.Outside.L_meta_61174_aux
variable {n p q : ℕ}
def Good (G : SimpleGraph (Fin n)) (tip : Pins p→Fin n) (u v : Fin q→Pins p)
    (A : Fin q→ℤ→Prop) (h : Pins p→ℤ) : Prop :=
  ∃ (H : Fin n→ℤ) (f : Fin n→Fin 3) (mid : Fin q→Fin 3),
    (∀ a, H a % 3=(f a).val) ∧ (∀ a a', G.Adj a a' → |H a-H a'|=1) ∧
    (∀ i, H (tip i)=6*h i) ∧
    ∀ e, mid e≠f (tip (u e)) ∧ mid e≠f (tip (v e)) ∧ A e (h (v e)-h (u e))

def FiniteGood (G : SimpleGraph (Fin n)) (tip : Pins p→Fin n) (u v : Fin q→Pins p)
    (A : Fin q→ℤ→Prop) (h : Pins p→ℤ) : Prop :=
  (∀ i j, 6*(h j-h i)≤ (G.dist (tip i) (tip j):ℤ)) ∧
    ∀ e, A e (h (v e)-h (u e))

theorem good_iff_finite {G : SimpleGraph (Fin n)} {side : Fin n→Bool} {tip : Pins p→Fin n}
    {u v : Fin q→Pins p} {A : Fin q→ℤ→Prop} {h : Pins p→ℤ}
    (connected : G.Connected) (bip : ∀ a b, G.Adj a b → side a≠side b)
    (tipSide : ∀ i, side (tip i)=false) :
    Good G tip u v A h ↔ FiniteGood G tip u v A h := by
  classical
  constructor
  · rintro ⟨H,f,mid,colors,edges,values,winds⟩
    refine ⟨?_,fun e => (winds e).2.2⟩
    intro i j
    have hold := HeightExtension.dist_limit connected H edges (tip i) (tip j)
    rw [values,values] at hold
    omega
  · rintro ⟨dist,winds⟩
    let pin (a : Fin n) : Prop := ∃ i, tip i=a
    let value (a : Fin n) : ℤ := if pinned : pin a then 6*h (Classical.choose pinned) else 0
    have val (i : Pins p) : value (tip i)=6*h i := by
      have pinned : pin (tip i) := ⟨i,rfl⟩
      unfold value
      rw [dite_eq_left pinned]
      let j := Classical.choose pinned
      have same : tip j=tip i := Classical.choose_spec pinned
      have lt := dist j i
      have gt := dist i j
      rw [same,SimpleGraph.dist_self,Nat.cast_zero] at lt gt
      change 6*h j=6*h i
      omega
    have parity (a : Fin n) (pa : pin a) :
        (value a-HeightExtension.bitInt (side a)) % 2=0 := by
      obtain ⟨i,rfl⟩ := pa
      simp only [val,tipSide,HeightExtension.bitInt,Bool.false_eq_true,ite_false,sub_zero]
      omega
    have bounded (a b : Fin n) (pa : pin a) (pb : pin b) :
        value b-value a≤ (G.dist a b:ℤ) := by
      obtain ⟨i,rfl⟩ := pa
      obtain ⟨j,rfl⟩ := pb
      rw [val,val]
      have h := dist i j
      omega
    obtain ⟨H,exactPins,edges⟩ := HeightExtension.extend connected side bip pin value parity bounded
    have exactTip (i : Pins p) : H (tip i)=6*h i := (exactPins _ ⟨i,rfl⟩).trans (val i)
    have tipColor (i : Pins p) : color (H (tip i))=0 := by
      apply color_zero
      rw [exactTip]
      omega
    refine ⟨H,fun a => color (H a),fun _ => 1,fun a => (color_val _).symm,
      edges,exactTip,?_⟩
    intro e
    refine ⟨?_,?_,winds e⟩
    · change (1:Fin 3)≠color (H (tip (u e)))
      rw [tipColor]
      decide
    · change (1:Fin 3)≠color (H (tip (v e)))
      rw [tipColor]
      decide

theorem dist_limit_vertices {G : SimpleGraph (Fin n)} (conn : G.Connected) (a b : Fin n) :
    G.dist a b< n := by
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist a b
  have short := (p.isPath_of_length_eq_dist hp).length_lt_natCard
  simpa only [hp,Nat.card_eq_fintype_card,Fintype.card_fin] using short

end PEqualNP.Outside.L_meta_61174_aux

namespace PEqualNP.Outside.L_meta_61174_aux
namespace Signals
variable {M : Type} {n : ℕ}
abbrev Pred (M : Type) := M → Prop
def Knows (B : Bank n) (read : M → Fin n → Bool) (P : Pred M) :=
  ∃ f, B.Wire f ∧ ∀ m, f (read m)=true ↔ P m
theorem transfer {P Q : Pred M} {B : Bank n} {read : M → Fin n → Bool} (h : Knows B read P)
    (eq : ∀ m,P m ↔ Q m) : Knows B read Q := by
  obtain ⟨f,w,s⟩ := h
  exact ⟨f,w,fun m => (s m).trans (eq m)⟩
theorem persist {P : Pred M} {B D : Bank n} {read : M → Fin n → Bool} (w : Knows B read P)
    (e : B.Ext D) : Knows D read P := by
  obtain ⟨f,w,s⟩ := w
  exact ⟨f,w.extend e,s⟩
theorem meet {P Q : Pred M} {B : Bank n} {read : M → Fin n → Bool} (p : Knows B read P) (q : Knows B read Q) :
    B.Grow 1 (fun D => Knows D read (fun m => P m ∧ Q m)) := by
  obtain ⟨f,fw,fs⟩ := p
  obtain ⟨g,gw,gs⟩ := q
  exact (Bank.andWire fw gw).weaken le_rfl (fun D h => ⟨_,h,fun m => by simp [fs,gs]⟩)
theorem join {P Q : Pred M} {B : Bank n} {read : M → Fin n → Bool} (p : Knows B read P) (q : Knows B read Q) :
    B.Grow 1 (fun D => Knows D read (fun m => P m ∨ Q m)) := by
  obtain ⟨f,fw,fs⟩ := p
  obtain ⟨g,gw,gs⟩ := q
  exact (Bank.orWire fw gw).weaken le_rfl (fun D h => ⟨_,h,fun m => by simp [fs,gs]⟩)
theorem groupList {A Key : Type} (key : A → Key) (value : A → Pred M) (ls : List A) (B : Bank n)
    {read : M → Fin n → Bool} (zero : Knows B read (fun _ => False)) (ready : ∀ a∈ls,Knows B read (value a)) :
    B.Grow ls.length (fun D => ∀ k,Knows D read (fun m => ∃ a∈ls,key a=k ∧ value a m)) := by
  classical
  induction ls with
  | nil => exact ⟨B,fun h => h,by simp,fun k => transfer zero (by simp)⟩
  | cons a ls ih =>
    obtain ⟨D,ext,budget,known⟩ := ih (fun b hb => ready b (by simp [hb]))
    obtain ⟨E,ee,cost,hit⟩ := join (persist (ready a (by simp)) ext) (known (key a))
    refine ⟨E,fun h => ee (ext h),by simp only [List.length_cons];omega,?_⟩
    intro k
    by_cases eq : key a=k
    · subst k
      apply transfer hit
      intro m
      simp only [List.mem_cons]
      constructor
      · rintro (live|⟨b,hb,he,vb⟩)
        · exact ⟨a,Or.inl rfl,rfl,live⟩
        · exact ⟨b,Or.inr hb,he,vb⟩
      · rintro ⟨b,rfl|hb,he,vb⟩
        · exact Or.inl vb
        · exact Or.inr ⟨b,hb,he,vb⟩
    · apply transfer (persist (known k) ee)
      intro m
      simp [eq]
theorem group {A Key : Type} [Fintype A] (key : A → Key) (value : A → Pred M) (B : Bank n)
    {read : M → Fin n → Bool} (zero : Knows B read (fun _ => False)) (ready : ∀ a,Knows B read (value a)) :
    B.Grow (Fintype.card A) (fun D => ∀ k,Knows D read (fun m => ∃ a,key a=k ∧ value a m)) := by
  classical
  let l := (Finset.univ : Finset A).toList
  have b := groupList key value l B zero (fun a _ => ready a)
  simpa [l] using b
def semi {A B Key : Type} (kk : A → Key) (ll : B → Key) (src : A → Pred M) (dst : B → Pred M) (b : B) (m : M) :=
  dst b m ∧ ∃ a,kk a=ll b ∧ src a m
theorem semijoin {A B Key : Type} [Fintype A] [Fintype B] (kk : A → Key) (ll : B → Key) (src : A → Pred M)
    (dst : B → Pred M) (D : Bank n) {read : M → Fin n → Bool} (zero : Knows D read (fun _ => False))
    (hs : ∀ a,Knows D read (src a)) (ht : ∀ b,Knows D read (dst b)) :
    D.Grow (Fintype.card A+Fintype.card B) (fun E => ∀ b,Knows E read (semi kk ll src dst b)) := by
  obtain ⟨E,e,ce,groups⟩ := group kk src D zero hs
  have batch := E.collect (A:=B) 1 (fun b F => Knows F read (semi kk ll src dst b))
    (fun ex _ h => persist h ex) (fun F fe b => meet (persist (ht b) (fun h => fe (e h))) (persist (groups _) fe))
  obtain ⟨F,ef,cf,done⟩ := batch
  refine ⟨F,fun h => ef (e h),?_,done⟩
  simp only [Nat.mul_one] at cf
  omega
end Signals
end PEqualNP.Outside.L_meta_61174_aux

namespace PEqualNP.Outside.L_meta_61174_aux
structure TreeRows where
  Row : ℕ → Type
  Key : ℕ → Type
  parent : ℕ → ℕ
  source : ∀ i, Row i → Key i
  target : ∀ i, Row (parent i) → Key i
namespace TreeRows
variable (T : TreeRows) {M : Type}
abbrev Table := (i : ℕ) → T.Row i → M → Prop
def feasible (P : T.Table (M:=M)) (n : ℕ) (m : M) (a : ∀ i,T.Row i) :=
  (∀ i,i < n → P i (a i) m) ∧ ∀ i,0 < i → i < n → T.source i (a i)=T.target i (a (T.parent i))
def visible (P : T.Table (M:=M)) (n : ℕ) (i : ℕ) (r : T.Row i) (m : M) :=
  ∃ a, T.feasible P n m a ∧ a i=r
noncomputable def prune (P : T.Table (M:=M)) (i : ℕ) : T.Table (M:=M) :=
  Function.update P (T.parent i) (fun b m => P (T.parent i) b m ∧ ∃ c, T.source i c=T.target i b ∧ P i c m)
lemma restrict (P : T.Table (M:=M)) {n : ℕ} (pos : 0 < n) (pn : T.parent n < n) {m : M} {a}
    (all : T.feasible P (n+1) m a) : T.feasible (T.prune P n) n m a := by
  refine ⟨?_,fun i ip hi => all.2 i ip (by omega)⟩
  intro i hi
  by_cases eq : i=T.parent n
  · subst i
    simp only [prune,Function.update_self]
    exact ⟨all.1 _ (by omega),a n,all.2 n pos (by omega),all.1 n (by omega)⟩
  · simpa [prune,eq] using all.1 i (by omega)
lemma addLeaf (P : T.Table (M:=M)) {n : ℕ} (pos : 0 < n) (before : ∀ i,0 < i → i ≤ n → T.parent i < i)
    {m : M} {a : ∀ i,T.Row i} (pre : T.feasible (T.prune P n) n m a)
    (r : T.Row n) (ok : P n r m) (link : T.source n r=T.target n (a (T.parent n))) :
    T.feasible P (n+1) m (Function.update a n r) := by
  have pn := before n pos le_rfl
  constructor
  · intro i hi
    by_cases eq : i=n
    · subst i;simpa using ok
    · have old := pre.1 i (by omega)
      by_cases par : i=T.parent n
      · subst i
        simp only [prune,Function.update_self] at old
        simpa [Function.update_of_ne eq] using old.1
      · simpa [prune,par,Function.update_of_ne eq] using old
  · intro i ip hi
    by_cases eq : i=n
    · subst i
      simpa [Function.update_of_ne (Nat.ne_of_lt pn)] using link
    · have lt : i < n := by omega
      have pi := before i ip (by omega)
      simpa [Function.update_of_ne eq,Function.update_of_ne (show T.parent i≠n by omega)] using pre.2 i ip lt
lemma oldVisible (P : T.Table (M:=M)) {n i : ℕ} (pos : 0 < n) (before : ∀ j,0 < j → j ≤ n → T.parent j < j)
    (hi : i < n) (r : T.Row i) (m : M) : T.visible P (n+1) i r m ↔ T.visible (T.prune P n) n i r m := by
  have pn := before n pos le_rfl
  constructor
  · rintro ⟨a,all,eq⟩
    exact ⟨a,T.restrict P pos pn all,eq⟩
  · rintro ⟨a,pre,eq⟩
    have h := pre.1 _ pn
    simp only [prune,Function.update_self] at h
    obtain ⟨s,link,ok⟩ := h.2
    exact ⟨_,T.addLeaf P pos before pre s ok link,by simpa [Function.update_of_ne (Nat.ne_of_lt hi)] using eq⟩
lemma leafVisible (P : T.Table (M:=M)) {n : ℕ} (pos : 0 < n) (before : ∀ j,0 < j → j ≤ n → T.parent j < j)
    (r : T.Row n) (m : M) : T.visible P (n+1) n r m ↔ P n r m ∧
    ∃ b,T.target n b=T.source n r ∧ T.visible (T.prune P n) n (T.parent n) b m := by
  have pn := before n pos le_rfl
  constructor
  · rintro ⟨a,all,rfl⟩
    exact ⟨all.1 _ (by omega),a _,(all.2 n pos (by omega)).symm,⟨a,T.restrict P pos pn all,rfl⟩⟩
  · rintro ⟨ok,b,link,a,pre,eq⟩
    exact ⟨_,T.addLeaf P pos before pre r ok (by simpa [eq] using link.symm),Function.update_self ..⟩
end TreeRows
end PEqualNP.Outside.L_meta_61174_aux

namespace PEqualNP.Outside.L_meta_61174_aux
namespace TreeRows
open Signals
variable {M : Type} {k : ℕ}
theorem build (T : TreeRows) [∀ i,Fintype (T.Row i)] [∀ i,Nonempty (T.Row i)]
    (b cap : ℕ) (before : ∀ i, 0 < i → i ≤ b → T.parent i < i)
    (room : ∀ i, i ≤ b → Fintype.card (T.Row i) ≤ cap)
    (P : T.Table (M:=M)) (B : Bank k) {read : M → Fin k → Bool}
    (zero : Knows B read (fun _ => False)) (ready : ∀ i, i ≤ b → ∀ r,Knows B read (P i r)) :
    B.Grow (4*b*cap) (fun D => ∀ i, i ≤ b → ∀ r,Knows D read (T.visible P (b+1) i r)) := by
  classical
  induction b generalizing B P with
  | zero =>
    refine ⟨B,fun h => h,by simp,?_⟩
    intro i hi r
    have ei : i=0 := by omega
    subst i
    apply transfer (ready 0 le_rfl r)
    intro m
    constructor
    · intro live
      let a : ∀ i,T.Row i := Function.update (fun i => Classical.choice (inferInstance : Nonempty (T.Row i))) 0 r
      have root : a 0=r := Function.update_self ..
      refine ⟨a,⟨?_,fun i ip hi => by omega⟩,root⟩
      intro i hi
      have eq : i=0 := by omega
      subst i
      simpa [root] using live
    · rintro ⟨a,live,hr⟩
      simpa [hr] using live.1 0 (by omega)
  | succ b ih =>
    let n := b+1
    have pos : 0 < n := by dsimp [n]; omega
    have pn : T.parent n < n := before n pos le_rfl
    have pnb : T.parent n ≤ b := Nat.le_of_lt_succ pn
    have child := room n le_rfl
    have parent := room (T.parent n) (by omega)
    obtain ⟨D,ed,cd,up⟩ := semijoin (T.source n) (T.target n) (P n) (P (T.parent n)) B zero
      (ready n le_rfl) (ready (T.parent n) (by omega))
    have startRows : ∀ i, i ≤ b → ∀ r,Knows D read (T.prune P n i r) := by
      intro i hi r
      by_cases eq : i=T.parent n
      · subst i
        rw [prune,Function.update_self]
        exact up r
      · simpa [prune,eq] using persist (ready i (by omega) r) ed
    obtain ⟨F,ef,cf,glob⟩ := ih (fun i ip hi => before i ip (by omega))
      (fun i hi => room i (by omega)) (T.prune P n) D (persist zero ed) startRows
    obtain ⟨J,ej,cj,down⟩ := semijoin (T.target n) (T.source n) (T.visible (T.prune P n) n (T.parent n))
      (P n) F (persist (persist zero ed) ef) (glob (T.parent n) pnb)
      (fun r => persist (persist (ready n le_rfl r) ed) ef)
    refine ⟨J,fun h => ej (ef (ed h)),?_,?_⟩
    · rw [Nat.mul_succ,Nat.add_mul]
      omega
    · intro i hi r
      by_cases eq : i=n
      · subst i
        exact transfer (down r) (fun m => (T.leafVisible P pos before r m).symm)
      · have lt : i < n := by dsimp [n] at *;omega
        exact transfer (persist (glob i (by dsimp [n] at lt;omega) r) ej)
          (fun m => (T.oldVisible P pos before lt r m).symm)
end TreeRows
end PEqualNP.Outside.L_meta_61174_aux

namespace PEqualNP.Outside.L_meta_61174_aux
lemma symFold {P : Type*} (l : List P) (d : P → P → ℕ) (sym : ∀ i j,d i j=d j i) :
    ∀ i j,(l.foldl improve d) i j=(l.foldl improve d) j i := by
  induction l generalizing d with
  | nil => exact sym
  | cons k l ih =>
    apply ih (improve d k)
    intro i j
    simp only [improve]
    rw [sym i j,sym i k,sym k j,Nat.add_comm]
lemma symCanonical {p} (n : ℕ) (cost : Pins p → Pins p → ℕ) (sym : ∀ i j,cost i j=cost j i) :
    ∀ i j,canonical n cost i j=canonical n cost j i := by
  apply symFold
  intro i j
  by_cases eq : i=j
  · subst i;rfl
  · simp [base,eq,Ne.symm eq,sym i j]
structure Bag (P : Type) where
  width : ℕ
  pin : Fin width → P
  prev : Fin width → Fin width
  inj : Function.Injective pin
  lt : ∀ j, 0 < j.val → (prev j).val < j.val
namespace Bag
variable {P : Type} (S : Bag P) (D : P → P → ℕ) (d : ℕ)
def widthAt (j : Fin S.width) := if j.val=0 then 1 else 2*D (S.pin j) (S.pin (S.prev j))+1
abbrev Rng (d : ℕ) := Fin (2*d+1)
def Fits (x : Fin S.width → Rng d) := ∀ j, 0 < j.val →
  |((x j).val:ℤ)-(x (S.prev j)).val| ≤ D (S.pin j) (S.pin (S.prev j))
abbrev Row := {x : Fin S.width → Rng d // S.Fits D d x}
noncomputable instance (x : Fin S.width → Rng d) : Decidable (S.Fits D d x) := Classical.propDecidable _
lemma rowNonempty : Nonempty (S.Row D d) := ⟨⟨fun _ => 0,by simp [Fits]⟩⟩
def origin (x : S.Row D d) : Rng d := if hw : 0 < S.width then x.val ⟨0,hw⟩ else 0
def incr (x : S.Row D d) (j : Fin S.width) : Fin (S.widthAt D j) := by
  by_cases h : j.val=0
  · exact ⟨0,by simp [widthAt,h]⟩
  · let k := D (S.pin j) (S.pin (S.prev j))
    let z : ℤ := (x.val j).val-(x.val (S.prev j)).val
    have b : |z| ≤ (k:ℤ) := x.property j (by omega)
    have pp := abs_le.mp b
    exact ⟨(z+k).toNat,by rw [widthAt,if_neg h];change (z+k).toNat < 2*k+1;omega⟩
def encode (x : S.Row D d) := (S.origin D d x, S.incr D d x)
lemma encodeInj : Function.Injective (S.encode D d) := by
  intro x y eq
  have root := congrArg Prod.fst eq
  have inc := congrArg Prod.snd eq
  apply Subtype.ext
  funext j
  suffices h : ∀ t (i : Fin S.width),i.val=t → x.val i=y.val i from h j.val j rfl
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro i hit
    by_cases h : i.val=0
    · have hw := i.isLt
      have hw' : 0 < S.width := by omega
      have hi : i=⟨0,hw'⟩ := Fin.ext h
      simpa [encode,origin,hw',hi] using root
    · have hp := S.lt i (by omega)
      have same := ih (S.prev i).val (by omega) (S.prev i) rfl
      have w := congrArg Fin.val (congrFun inc i)
      simp only [encode,Prod.snd,incr,dif_neg h] at w
      have ax := abs_le.mp (x.property i (by omega))
      have ay := abs_le.mp (y.property i (by omega))
      rw [same] at w ax
      apply Fin.ext
      omega
lemma cardRows : Fintype.card (S.Row D d) ≤ (2*d+1)*∏ j,S.widthAt D j := by
  have h := Fintype.card_le_of_injective _ (S.encodeInj D d)
  simpa [encode,Fintype.card_prod,Fintype.card_pi] using h
def mem (a : P) := ∃ j,S.pin j=a
noncomputable def get (x : S.Row D d) (a : P) : ℤ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  if h : S.mem a then ((x.val h.choose).val:ℤ)-d else 0
lemma getPin (x : S.Row D d) (j : Fin S.width) : S.get D d x (S.pin j)=((x.val j).val:ℤ)-d := by
  classical
  have h : S.mem (S.pin j) := ⟨j,rfl⟩
  simp [get,h,S.inj h.choose_spec]
lemma bounds (x : S.Row D d) (a : P) : -(d:ℤ) ≤ S.get D d x a ∧ S.get D d x a ≤ d := by
  classical
  by_cases h : S.mem a
  · obtain ⟨j,rfl⟩ := h
    rw [getPin]
    have hj := (x.val j).isLt
    omega
  · simp [get,h]
def restrictRow (h : P → ℤ) (box : ∀ a, -(d:ℤ) ≤ h a ∧ h a ≤ d)
    (ok : respects D h) (sym : ∀ i j,D i j=D j i) : S.Row D d := by
  let x (j : Fin S.width) : Rng d := ⟨(h (S.pin j)+d).toNat,by have b := box (S.pin j);omega⟩
  have xv (j : Fin S.width) : ((x j).val:ℤ)=h (S.pin j)+d := by
    have b := box (S.pin j)
    dsimp [x]
    omega
  refine ⟨x,?_⟩
  intro j _
  rw [xv,xv,abs_le]
  have a := ok (S.pin j) (S.pin (S.prev j))
  have b := ok (S.pin (S.prev j)) (S.pin j)
  rw [sym (S.pin (S.prev j)) (S.pin j)] at b
  omega
lemma getRestrict (h : P → ℤ) (box : ∀ a, -(d:ℤ) ≤ h a ∧ h a ≤ d)
    (ok : respects D h) (sym : ∀ i j,D i j=D j i) (a : P) (mem : S.mem a) :
    S.get D d (S.restrictRow D d h box ok sym) a=h a := by
  obtain ⟨j,rfl⟩ := mem
  rw [getPin]
  have b := box (S.pin j)
  dsimp [restrictRow]
  omega
end Bag
end PEqualNP.Outside.L_meta_61174_aux

namespace PEqualNP.Outside.L_meta_61174_aux
structure Layout (P : Type) (b : ℕ) where
  bag : ℕ → Bag P
  parent : ℕ → ℕ
  before : ∀ i,0 < i → i ≤ b → parent i < i
  running : ∀ i a,0 < i → i ≤ b → (bag i).mem a → (∃ k,k < i ∧ (bag k).mem a) → (bag (parent i)).mem a
  cover : ∀ a,∃ i,i ≤ b ∧ (bag i).mem a
namespace Layout
variable {P : Type} {b : ℕ} (L : Layout P b) (D : P → P → ℕ) (d : ℕ)
noncomputable def mask (i : ℕ) (f : P → ℤ) (a : P) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  if (L.bag i).mem a ∧ (L.bag (L.parent i)).mem a then f a else 0
noncomputable abbrev tree : TreeRows where
  Row i := (L.bag i).Row D d
  Key _ := P → ℤ
  parent := L.parent
  source i r := L.mask i ((L.bag i).get D d r)
  target i r := L.mask i ((L.bag (L.parent i)).get D d r)
noncomputable def first (a : P) : ℕ := by
  classical
  exact Nat.find (L.cover a)
lemma firstSpec (a : P) : L.first a ≤ b ∧ (L.bag (L.first a)).mem a := by
  classical
  exact Nat.find_spec (L.cover a)
lemma least (a : P) (i : ℕ) (hi : i ≤ b) (ha : (L.bag i).mem a) : L.first a ≤ i := by
  classical
  exact Nat.find_min' (L.cover a) ⟨hi,ha⟩
noncomputable def assembled (rows : ∀ i,(L.bag i).Row D d) (a : P) := (L.bag (L.first a)).get D d (rows _) a
lemma glued (rows : ∀ i,(L.bag i).Row D d)
    (links : ∀ i,0 < i → i ≤ b → (L.tree D d).source i (rows i)=(L.tree D d).target i (rows (L.parent i)))
    (i : ℕ) (hi : i ≤ b) (a : P) (mem : (L.bag i).mem a) :
    (L.bag i).get D d (rows i) a=L.assembled D d rows a := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have least := L.least a i hi mem
    by_cases eq : L.first a=i
    · subst i; rfl
    · have lt : L.first a < i := by omega
      have ip : 0 < i := by omega
      have pp := L.before i ip hi
      have pm := L.running i a ip hi mem ⟨_,lt,(L.firstSpec a).2⟩
      have agree := congrFun (links i ip hi) a
      simp only [tree,mask,mem,pm,and_self,ite_true] at agree
      exact agree.trans (ih _ pp (by omega) pm)
def Norm {q : ℕ} (s : P) (u v : Fin q → P) (A : Fin q → ℤ → Prop) (h : P → ℤ) : Prop :=
  respects D h ∧ (∀ a, -(d:ℤ) ≤ h a ∧ h a ≤ d) ∧ h s=0 ∧ ∀ e,A e (h (v e)-h (u e))
def fixed (i : ℕ) (r : (L.bag i).Row D d) (s : P) : Prop :=
  ((L.bag i).mem s → (L.bag i).get D d r s=0) ∧
  ∀ a c,(L.bag i).mem a → (L.bag i).mem c → (L.bag i).get D d r c-(L.bag i).get D d r a ≤ D a c
def localMenu {q : ℕ} (i : ℕ) (r : (L.bag i).Row D d) (u v : Fin q → P) (A : Fin q → ℤ → Prop) (e : Fin q) : Prop :=
  (L.bag i).mem (u e) → (L.bag i).mem (v e) → A e ((L.bag i).get D d r (v e)-(L.bag i).get D d r (u e))
def localOK {q : ℕ} (i : ℕ) (r : (L.bag i).Row D d) (s : P) (u v : Fin q → P) (A : Fin q → ℤ → Prop) : Prop :=
  L.fixed D d i r s ∧ ∀ e,L.localMenu D d i r u v A e
lemma assembleOK {q : ℕ} (s : P) (u v : Fin q → P) (A : Fin q → ℤ → Prop)
    (edgeTransfer : ∀ h : P → ℤ,(∀ a, -(d:ℤ) ≤ h a ∧ h a ≤ d) →
      (∀ i, i ≤ b → ∀ a c, (L.bag i).mem a → (L.bag i).mem c → h c-h a ≤ D a c) → respects D h)
    (queries : ∀ e,∃ i,i ≤ b ∧ (L.bag i).mem (u e) ∧ (L.bag i).mem (v e))
    (rows : ∀ i,(L.bag i).Row D d) (localRows : ∀ i,i ≤ b → L.localOK D d i (rows i) s u v A)
    (links : ∀ i,0 < i → i ≤ b → (L.tree D d).source i (rows i)=(L.tree D d).target i (rows (L.parent i))) :
    Norm D d s u v A (L.assembled D d rows) := by
  have box (a : P) := (L.bag (L.first a)).bounds D d (rows _) a
  have glue := L.glued D d rows links
  refine ⟨edgeTransfer _ box ?_,box,?_,?_⟩
  · intro i hi a c ha hc
    rw [←glue i hi c hc,←glue i hi a ha]
    exact (localRows i hi).1.2 a c ha hc
  · exact (localRows _ (L.firstSpec s).1).1.1 (L.firstSpec s).2
  · intro e
    obtain ⟨i,hi,hu,hv⟩ := queries e
    rw [←glue i hi _ hv,←glue i hi _ hu]
    exact (localRows i hi).2 e hu hv
lemma normalizeRows {q : ℕ} (sym : ∀ i j,D i j=D j i) (s : P) (u v : Fin q → P) (A : Fin q → ℤ → Prop)
    (h : P → ℤ) (valid : Norm D d s u v A h) :
    ∃ rows : ∀ i,(L.bag i).Row D d,
      (∀ i a,(L.bag i).mem a → (L.bag i).get D d (rows i) a=h a) ∧
      (∀ i,L.localOK D d i (rows i) s u v A) ∧
      (∀ i,(L.tree D d).source i (rows i)=(L.tree D d).target i (rows (L.parent i))) := by
  classical
  let rows i := (L.bag i).restrictRow D d h valid.2.1 valid.1 sym
  have val (i a) (ha : (L.bag i).mem a) := (L.bag i).getRestrict D d h valid.2.1 valid.1 sym a ha
  refine ⟨rows,val,?_,?_⟩
  · intro i
    refine ⟨⟨fun ha => (val i s ha).trans valid.2.2.1,?_⟩,?_⟩
    · intro a c ha hc
      simpa only [rows,val i a ha,val i c hc] using valid.1 a c
    · intro e hu hv
      simpa only [rows,val i _ hu,val i _ hv] using valid.2.2.2 e
  · intro i
    funext a
    by_cases both : (L.bag i).mem a ∧ (L.bag (L.parent i)).mem a
    · simp [tree,mask,both,rows,val i _ both.1,val _ _ both.2]
    · simp [tree,mask,both]
end Layout
end PEqualNP.Outside.L_meta_61174_aux

namespace PEqualNP.Outside.L_meta_61174_aux
namespace Input
open Signals
variable {q K : ℕ}
abbrev Menu (q K : ℕ) := Fin q → Fin (2*K+1) → Bool
abbrev N (q K : ℕ) := q*(2*K+1)+2
def arr {l m : Nat} (a : Fin l → Fin m → Bool) (i : Fin (l*m)) :=
  a (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
theorem arrList {l m : Nat} (a : Fin l → Fin m → Bool) :
    List.ofFn (arr a) = (List.ofFn (fun i => List.ofFn (a i))).flatten := by
  rw [List.ofFn_mul]
  congr 1
  congr 1
  funext i
  congr 1
  funext j
  have h : arr a (finProdFinEquiv (i,j)) = a i j := by simp [arr]
  convert h using 2
  apply Fin.ext
  simp [finProdFinEquiv,Nat.add_comm,Nat.mul_comm]
def read (m : Menu q K) : Fin (N q K) → Bool := Fin.append (arr m) (![false,true] : Fin 2 → Bool)
theorem bits (m : Menu q K) :
    List.ofFn (read m)=(List.ofFn (fun i => List.ofFn (m i))).flatten ++ [false,true] := by
  have h : List.ofFn (![false,true] : Fin 2 → Bool)=[false,true] := by decide
  rw [read,List.ofFn_fin_append,arrList,h]
def allowed (m : Menu q K) (e : Fin q) (z : ℤ) := ∃ j,z=(j.val:ℤ)-K ∧ m e j=true
theorem constants (B : Bank (N q K)) (ext : (Bank.empty _).Ext B) (p : Prop) :
    Knows B read (fun _ => p) := by
  classical
  by_cases hp : p
  · let i : Fin (N q K) := Fin.natAdd (q*(2*K+1)) (1:Fin 2)
    refine ⟨fun x => x i,⟨0,ext (Bank.input i)⟩,fun m => ?_⟩
    simp [read,i,hp]
  · let i : Fin (N q K) := Fin.natAdd (q*(2*K+1)) (0:Fin 2)
    refine ⟨fun x => x i,⟨0,ext (Bank.input i)⟩,fun m => ?_⟩
    simp [read,i,hp]
theorem allowKnown (B : Bank (N q K)) (ext : (Bank.empty _).Ext B) (e : Fin q) (z : ℤ) :
    Knows B read (fun m => allowed m e z) := by
  classical
  by_cases ex : ∃ j : Fin (2*K+1),z=(j.val:ℤ)-K
  · obtain ⟨j,eq⟩ := ex
    let i : Fin (N q K) := Fin.castAdd 2 (finProdFinEquiv (e,j))
    refine ⟨fun x => x i,⟨0,ext (Bank.input i)⟩,fun m => ?_⟩
    simp only [i,read,Fin.append_left,arr,Equiv.symm_apply_apply,allowed]
    constructor
    · exact fun h => ⟨j,eq,h⟩
    · rintro ⟨k,ek,h⟩
      have same : k=j := Fin.ext (by omega)
      simpa only [same] using h
  · apply transfer (constants B ext False)
    intro m
    constructor
    · exact False.elim
    · rintro ⟨j,h,_⟩; exact ex ⟨j,h⟩
theorem every {I M : Type} [Fintype I] {n : ℕ} (B : Bank n) {r : M → Fin n → Bool} (p : I → Pred M)
    (known : ∀ i,Knows B r (p i)) : B.Grow (Fintype.card I+1) (fun D => Knows D r (fun m => ∀ i,p i m)) := by
  classical
  choose f w hf using known
  obtain ⟨D,ex,count,all⟩ := B.andAll f w
  exact ⟨D,ex,count,_,all,fun m => (Bank.all_true f (r m)).trans (forall_congr' (fun i => hf i m))⟩
end Input
end PEqualNP.Outside.L_meta_61174_aux

namespace PEqualNP.Outside.L_meta_61174_aux
namespace Layout
open Signals Input
variable {P : Type} {b q K : ℕ} (L : Layout P b) (D : P → P → ℕ) (d : ℕ)
abbrev Pool := (i : Fin (b+1)) × (L.bag i.val).Row D d
theorem localCircuit (i : ℕ) (r : (L.bag i).Row D d) (s : P) (u v : Fin q → P)
    (B : Bank (N q K)) (ext : (Bank.empty _).Ext B) :
    B.Grow (q+1) (fun F => Knows F read (fun m => L.localOK D d i r s u v (allowed m))) := by
  classical
  by_cases fixedOK : L.fixed D d i r s
  · have literal (e : Fin q) : Knows B read (fun m => L.localMenu D d i r u v (allowed m) e) := by
      by_cases h : (L.bag i).mem (u e) ∧ (L.bag i).mem (v e)
      · exact transfer (allowKnown B ext e ((L.bag i).get D d r (v e)-(L.bag i).get D d r (u e))) (fun m => by simp [localMenu,h.1,h.2])
      · apply transfer (constants B ext True)
        exact fun m => ⟨fun _ hu hv => False.elim (h ⟨hu,hv⟩),fun _ => trivial⟩
    obtain ⟨F,ex,c,done⟩ := every B _ literal
    exact ⟨F,ex,by simpa using c,transfer done (fun m => by simp [localOK,fixedOK])⟩
  · exact ⟨B,fun h => h,by omega,transfer (constants B ext False) (fun m => by simp [localOK,fixedOK])⟩
def answer (s t : P) (u v : Fin q → P) (z : ℤ) (m : Menu q K) :=
  ∃ h,Norm D d s u v (allowed m) h ∧ h t=z
theorem oneSource {C : Type} [Fintype C] (represent : C → P) (s : P) (u v : Fin q → P)
    (sym : ∀ i j,D i j=D j i) (cap : ℕ) (total : Fintype.card (L.Pool D d) ≤ cap)
    (room : ∀ i,i ≤ b → Fintype.card ((L.bag i).Row D d) ≤ cap)
    (edgeTransfer : ∀ h : P → ℤ,(∀ a, -(d:ℤ) ≤ h a ∧ h a ≤ d) →
      (∀ i, i ≤ b → ∀ a c, (L.bag i).mem a → (L.bag i).mem c → h c-h a ≤ D a c) → respects D h)
    (queries : ∀ e,∃ i,i ≤ b ∧ (L.bag i).mem (u e) ∧ (L.bag i).mem (v e))
    (B : Bank (N q K)) (ext : (Bank.empty _).Ext B) :
    B.Grow ((q+1+4*b+Fintype.card C)*cap)
      (fun F => ∀ c z,Knows F read (answer D d s (represent c) u v z)) := by
  classical
  let table : (L.tree D d).Table (M:=Menu q K) := fun i r m => L.localOK D d i r s u v (allowed m)
  obtain ⟨F,ef,cf,pre⟩ := B.collect (A:=L.Pool D d) (q+1)
    (fun ir F => Knows F read (table ir.1.val ir.2)) (fun ex _ w => persist w ex)
    (fun F ex ir => L.localCircuit D d ir.1.val ir.2 s u v F (fun h => ex (ext h)))
  have eF : (Bank.empty _).Ext F := fun h => ef (ext h)
  letI (i : ℕ) : Nonempty ((L.bag i).Row D d) := (L.bag i).rowNonempty D d
  obtain ⟨J,ej,cj,vis⟩ := (L.tree D d).build b cap L.before room table F (constants F eF False)
    (fun i hi r => pre ⟨⟨i,by omega⟩,r⟩)
  have forOne (F' : Bank (N q K)) (ex : J.Ext F') (c : C) :
      F'.Grow cap (fun B' => ∀ z,Knows B' read (answer D d s (represent c) u v z)) := by
    let t := represent c
    let i := L.first t
    have hi : i ≤ b := (L.firstSpec t).1
    have hm : (L.bag i).mem t := (L.firstSpec t).2
    let viable := (L.tree D d).visible table (b+1) i
    obtain ⟨F'',ee,cc,values⟩ := group (fun r => (L.bag i).get D d r t) viable F'
      (constants F' (fun h => ex (ej (eF h))) False) (fun r => persist (vis i hi r) ex)
    refine ⟨F'',ee,cc.trans (Nat.add_le_add_left (room i hi) _),?_⟩
    intro z
    apply transfer (values z)
    intro m
    constructor
    · rintro ⟨r,eq,rows,ok,atRow⟩
      have links := fun j jp (hj : j ≤ b) => ok.2 j jp (by omega)
      have valid := L.assembleOK D d s u v (allowed m) edgeTransfer queries rows
        (fun j hj => ok.1 j (by omega)) links
      refine ⟨_,valid,?_⟩
      rw [←L.glued D d rows links i hi t hm,atRow,eq]
    · rintro ⟨h,valid,zval⟩
      obtain ⟨rows,on,localR,links⟩ := L.normalizeRows D d sym s u v (allowed m) h valid
      exact ⟨rows i,(on i t hm).trans zval,rows,⟨fun j _ => localR j,fun j _ _ => links j⟩,rfl⟩
  obtain ⟨U,eu,cu,done⟩ := J.collect (A:=C) cap (fun c F' => ∀ z,Knows F' read (answer D d s (represent c) u v z))
    (fun ex _ w z => persist (w z) ex) forOne
  refine ⟨U,fun h => eu (ej (ef h)),?_,done⟩
  have tot := Nat.mul_le_mul_right (q+1) total
  rw [Nat.mul_comm cap (q+1)] at tot
  calc
    _ ≤ B.gates.length+(q+1)*cap+4*b*cap+Fintype.card C*cap := by omega
    _ = _ := by ring
end Layout
end PEqualNP.Outside.L_meta_61174_aux

namespace PEqualNP.Outside.L_meta_61174_aux
namespace Param
variable {P : Type} {b : ℕ}
def idx (b i : ℕ) : Fin (b+1) := ⟨min i b,by omega⟩
@[simp] lemma idxFin (i : Fin (b+1)) : idx b i.val=i := Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ i.isLt))
lemma valIdx {i : ℕ} (h : i ≤ b) : (idx b i).val=i := Nat.min_eq_left h
structure Data (P : Type) (b : ℕ) where
  B : Fin (b+1) → Bag P
  par : Fin (b+1) → Fin (b+1)
  lt : ∀ i,0 < i.val → par i < i
  running : ∀ i a,0 < i.val → (B i).mem a → (∃ k,k < i ∧ (B k).mem a) → (B (par i)).mem a
  cover : ∀ a,∃ i,(B i).mem a
namespace Data
variable (x : Data P b)
def layout : Layout P b where
  bag i := x.B (idx b i)
  parent i := (x.par (idx b i)).val
  before i ip hi := by
    have h := x.lt (idx b i) (by simpa [valIdx hi] using ip)
    simpa only [Fin.lt_def,valIdx hi] using h
  running i a ip hi ha earlier := by
    obtain ⟨k,hk,pre⟩ := earlier
    have hk' : k ≤ b := by omega
    simp only [idxFin]
    exact x.running _ a (by simpa [valIdx hi] using ip) ha
      ⟨idx b k,by simpa only [Fin.lt_def,valIdx hi,valIdx hk'] using hk,pre⟩
  cover a := by
    obtain ⟨i,hi⟩ := x.cover a
    exact ⟨i.val,Nat.le_of_lt_succ i.isLt,by simpa using hi⟩
def volume (D : P → P → ℕ) := ∑ i : Fin (b+1),∏ j,(x.B i).widthAt D j
lemma poolBound (D : P → P → ℕ) (d : ℕ) :
    Fintype.card ((i : Fin (b+1)) × (x.layout.bag i.val).Row D d) ≤ (2*d+1)*x.volume D := by
  classical
  rw [Fintype.card_sigma,volume,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [layout,idxFin] using (x.B i).cardRows D d
lemma room (D : P → P → ℕ) (d : ℕ) (i : ℕ) (hi : i ≤ b) :
    Fintype.card ((x.layout.bag i).Row D d) ≤ (2*d+1)*x.volume D := by
  classical
  have one : ∏ j,(x.B (idx b i)).widthAt D j ≤ x.volume D :=
    Finset.single_le_sum (f:=fun i => ∏ j,(x.B i).widthAt D j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  exact ((x.B (idx b i)).cardRows D d).trans (Nat.mul_le_mul_left _ one)
lemma mapPair {A : Type} (u v : A → P) (cover : ∀ e,∃ i,(x.B i).mem (u e) ∧ (x.B i).mem (v e)) :
    ∀ e,∃ i,i ≤ b ∧ (x.layout.bag i).mem (u e) ∧ (x.layout.bag i).mem (v e) := by
  intro e
  obtain ⟨i,l,r⟩ := cover e
  exact ⟨i.val,Nat.le_of_lt_succ i.isLt,by simpa [layout] using l,by simpa [layout] using r⟩
end Data
end Param
end PEqualNP.Outside.L_meta_61174_aux

namespace PEqualNP.Outside.L_meta_61174_aux
open Input
variable {n p q K : ℕ}
noncomputable def pinCost (G : SimpleGraph (Fin n)) (tip : Pins p → Fin n) (a c : Pins p) := G.dist (tip a) (tip c)/6
lemma physicalEquiv (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (tip : Pins p → Fin n) (u v : Fin q → Pins p)
    (conn : G.Connected) (bip : ∀ x y,G.Adj x y → side x≠side y) (tips : ∀ a,side (tip a)=false)
    (m : Menu q K) (h : Pins p → ℤ) :
    Good G tip u v (allowed m) h ↔ respects (canonical n (pinCost G tip)) h ∧ ∀ e,allowed m e (h (v e)-h (u e)) := by
  rw [good_iff_finite conn bip tips,exactTop]
  apply and_congr_left
  intro _
  constructor <;> intro hh i j
  · have hdist := hh i j
    change h j-h i ≤ ((G.dist (tip i) (tip j)/6:ℕ):ℤ)
    omega
  · have hdist := hh i j
    change h j-h i ≤ ((G.dist (tip i) (tip j)/6:ℕ):ℤ) at hdist
    omega
lemma answerEquiv (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (tip : Pins p → Fin n) (u v : Fin q → Pins p)
    (conn : G.Connected) (bip : ∀ x y,G.Adj x y → side x≠side y) (tips : ∀ a,side (tip a)=false)
    (D : Pins p → Pins p → ℕ) (isD : D=canonical n (pinCost G tip)) (s t a c : Pins p)
    (source : D s=D a) (target : D t=D c) (z : ℤ) (m : Menu q K) :
    Layout.answer D (diameter D) s t u v z m ↔ ∃ h, Good G tip u v (allowed m) h ∧ h c-h a=z := by
  have diag0 (i) : D i i=0 := isD ▸ diag n (pinCost G tip) i
  have phys (h) : Good G tip u v (allowed m) h ↔ respects D h ∧ ∀ e,allowed m e (h (v e)-h (u e)) := by
    rw [isD]
    exact physicalEquiv G side tip u v conn bip tips m h
  constructor
  · rintro ⟨h,ok,hit⟩
    have left := aliasEq D diag0 h ok.1 source
    have right := aliasEq D diag0 h ok.1 target
    have atZero := ok.2.2.1
    exact ⟨h,(phys h).mpr ⟨ok.1,ok.2.2.2⟩,by omega⟩
  · rintro ⟨h,good,hit⟩
    obtain ⟨ok,menus⟩ := (phys h).mp good
    let g i := h i-h s
    have del (i j) : g j-g i=h j-h i := by dsimp [g];ring
    refine ⟨g,⟨fun i j => (del i j) ▸ ok i j,anchored D h ok s,sub_self _,?_⟩,?_⟩
    · intro e;rw [del];exact menus e
    · have l := aliasEq D diag0 h ok source
      have r := aliasEq D diag0 h ok target
      dsimp [g];omega
end PEqualNP.Outside.L_meta_61174_aux

namespace PEqualNP.Outside.L_meta_61174_aux
open Signals Input
namespace Layout
variable {p b q K : ℕ} (L : Layout (Pins p) b) (D : Pins p → Pins p → ℕ) (d : ℕ)
theorem allSources (u v : Fin q → Pins p)
    (sym : ∀ i j,D i j=D j i) (cap : ℕ) (total : Fintype.card (L.Pool D d) ≤ cap)
    (room : ∀ i,i ≤ b → Fintype.card ((L.bag i).Row D d) ≤ cap)
    (edgeTransfer : ∀ h : Pins p → ℤ,(∀ a, -(d:ℤ) ≤ h a ∧ h a ≤ d) →
      (∀ i, i ≤ b → ∀ a c, (L.bag i).mem a → (L.bag i).mem c → h c-h a ≤ D a c) → respects D h)
    (queries : ∀ e,∃ i,i ≤ b ∧ (L.bag i).mem (u e) ∧ (L.bag i).mem (v e)) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let classes := (Finset.univ.image D).card
    ∃ (B : Bank (N q K)) (pick : Pins p → Pins p),
      B.gates.length ≤ classes*(q+8*b+classes+10)*cap ∧ (∀ a,D (pick a)=D a) ∧
      ∀ a c z,Knows B read (answer D d (pick a) (pick c) u v z) := by
  classical
  dsimp only
  let S := Finset.univ.image D
  let proj (a : Pins p) : S := ⟨D a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩
  have found (s : S) : ∃ i,D i=s.val := by
    obtain ⟨i,_,hit⟩ := Finset.mem_image.mp s.property
    exact ⟨i,hit⟩
  let rep (s : S) := (found s).choose
  have same (a : Pins p) : D (rep (proj a))=D a := (found (proj a)).choose_spec
  have sizeS : Fintype.card S=S.card := Fintype.card_coe _
  obtain ⟨B,_,budget,all⟩ := (Bank.empty (N q K)).collect (A:=S) ((q+1+4*b+Fintype.card S)*cap)
    (fun s B => ∀ t z,Knows B read (answer D d (rep s) (rep t) u v z))
    (fun ex _ w t z => persist (w t z) ex)
    (fun B e s => L.oneSource D d rep (rep s) u v sym cap total room edgeTransfer queries B e)
  refine ⟨B,fun a => rep (proj a),?_,same,fun a c => all (proj a) (proj c)⟩
  simp only [Bank.empty,List.length_nil,zero_add,sizeS] at budget
  apply budget.trans
  have eqCard (inst : DecidableEq (Pins p → ℕ)) : (@Finset.image (Pins p) (Pins p → ℕ) inst D Finset.univ).card=S.card := by
    congr 1
    ext y
    simp [S]
  calc
    S.card*((q+1+4*b+S.card)*cap) ≤ S.card*(q+8*b+S.card+10)*cap := by
      rw [←Nat.mul_assoc]
      exact Nat.mul_le_mul_right cap (Nat.mul_le_mul_left S.card (by omega))
    _ = _ := by
      exact congrArg (fun k => k*(q+8*b+k+10)*cap) (eqCard _).symm
end Layout
end PEqualNP.Outside.L_meta_61174_aux

open PEqualNP.Outside.L_meta_61174_aux
theorem PEqualNP.Outside.L_meta_61174 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n p : Nat,
  let V := Fin n
  let P := Fin (p+1)
  ∀ (G : SimpleGraph V) (side : V → Bool) (tip : P → V),
    G.Connected → (∀ x y, G.Adj x y → side x ≠ side y) →
    (∀ i, side (tip i) = false) →
    let cost := fun i j : P => G.dist (tip i) (tip j) / 6
    let close := fun (E : SimpleGraph P) =>
      (List.finRange (p+1)).foldl
        (fun (D : P → P → Nat) k => fun i j => min (D i j) (D i k + D k j))
        (fun i j => if i = j then 0 else if E.Adj i j then cost i j else n+1)
    let D := close ⊤
    ∀ E : SimpleGraph P, (∀ i j, close E i j = D i j) →
      ∀ q K b : Nat, ∀ (u v : Fin q → P) (s : Fin (b+1) → Nat)
        (atPin : (i : Fin (b+1)) → Fin (s i) → P)
        (back : (i : Fin (b+1)) → Fin (s i) → Fin (s i))
        (par : Fin (b+1) → Fin (b+1)),
        let mem := fun (i : Fin (b+1)) (a : P) => ∃ j, atPin i j = a
        (∀ i, Function.Injective (atPin i)) →
        (∀ i j, 0 < j.val → (back i j).val < j.val) →
        (∀ i, 0 < i.val → par i < i) →
        (∀ i a, 0 < i.val → mem i a → (∃ k, k < i ∧ mem k a) → mem (par i) a) →
        (∀ a, ∃ i, mem i a) →
        (∀ a c, E.Adj a c → ∃ i, mem i a ∧ mem i c) →
        (∀ e, ∃ i, mem i (u e) ∧ mem i (v e)) →
        let volume := ∑ i : Fin (b+1), ∏ j : Fin (s i),
          if j.val = 0 then 1 else 2*(D (atPin i j) (atPin i (back i j)))+1
        let inputs := q*(2*K+1)+2
        let J := Fin (2*K+1)
        let W := Fin (2*n+1)
        ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : P → P → W → Nat),
          PEqualNP.MetaComplexity.Monotone2 C ∧
          PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
          C.size ≤ (1+(p+1)^2*(2*n+1))*(q+b+5)*(2*n+1)*volume ∧
          C.output < inputs+C.size ∧ (∀ a c w, out a c w < inputs+C.size) ∧
          ∀ menu : Fin q → J → Bool,
            let bits := (List.ofFn (fun e => List.ofFn (menu e))).flatten ++ [false,true]
            let good := fun h : P → Int => ∃ (H : V → Int) (f : V → Fin 3)
                (mid : Fin q → Fin 3),
              (∀ x, H x % 3 = ((f x).val : Int)) ∧
              (∀ x y, G.Adj x y → |H x - H y| = 1) ∧
              (∀ a, H (tip a) = 6*h a) ∧
              (∀ e, mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧
                ∃ j : J, h (v e)-h (u e) = (j.val : Int)-K ∧ menu e j = true)
            ((C.wires bits).getD C.output false = true ↔ ∃ h, good h) ∧
            (∀ a c w, (C.wires bits).getD (out a c w) false = true ↔
              ∃ h, good h ∧ h c-h a = (w.val : Int)-n)) := by
  intro n p V P G side tip connected bip tips cost closeFn D E same q K b u v s atPin back par mem injective backLt parLt running cover edgeCover queries volume inputs J W
  classical
  let classes := (Finset.univ.image D).card
  let diam := diameter D
  let packs (i : Fin (b+1)) : Bag (Pins p) := ⟨s i,atPin i,back i,injective i,backLt i⟩
  let x : Param.Data (Pins p) b := ⟨packs,par,parLt,running,cover⟩
  have actual : D=canonical n (pinCost G tip) := rfl
  have symCost (i j) : pinCost G tip i j=pinCost G tip j i := congrArg (fun z : ℕ => z/6) G.dist_comm
  have sym (i j) : D i j=D j i := symCanonical n _ symCost i j
  have capCost (i j) : pinCost G tip i j ≤ n/6 := Nat.div_le_div_right (Nat.le_of_lt (dist_limit_vertices connected _ _))
  have transferEdges (h : Pins p → ℤ) (box : ∀ a,-(diam:ℤ) ≤ h a ∧ h a ≤ diam)
      (localRows : ∀ i,i ≤ b → ∀ a c,(x.layout.bag i).mem a → (x.layout.bag i).mem c → h c-h a ≤ D a c) : respects D h := by
    apply fromEdges n (pinCost G tip) capCost E same h box
    intro i j adj
    obtain ⟨k,l,r⟩ := edgeCover i j adj
    apply localRows k.val (Nat.le_of_lt_succ k.isLt)
    · change (x.B (Param.idx b k.val)).mem i
      rw [Param.idxFin]
      exact l
    · change (x.B (Param.idx b k.val)).mem j
      rw [Param.idxFin]
      exact r
  have volEq : x.volume D=volume := by
    unfold Param.Data.volume volume
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : j.val=0 <;> simp [x,packs,Bag.widthAt,h]
  have cc2 (inst : DecidableEq (P → ℕ)) : (@Finset.image P (P → ℕ) inst D Finset.univ).card=classes := by
    unfold classes
    congr 1
    ext z
    simp
  obtain ⟨B,pick,budget,rows,ready⟩ := x.layout.allSources (K:=K) D diam u v sym ((2*diam+1)*volume)
    (volEq ▸ x.poolBound D diam) (fun i hi => volEq ▸ x.room D diam i hi) transferEdges (x.mapPair u v queries)
  have physical (a c : Pins p) (z : ℤ) : Signals.Knows B Input.read
      (fun m => ∃ h,Good G tip u v (Input.allowed m) h ∧ h c-h a=z) :=
    Signals.transfer (ready a c z) (answerEquiv G side tip u v connected bip tips D actual _ _ a c (rows a) (rows c) z)
  have wires (a c : Pins p) (z : ℤ) : ∃ wire, wire < inputs+B.gates.length ∧ ∀ m,
      B.val wire (Input.read m)=true ↔ ∃ h,Good G tip u v (Input.allowed m) h ∧ h c-h a=z := by
    obtain ⟨f,⟨_,j,hj,_,eval⟩,ok⟩ := physical a c z
    exact ⟨j,hj,fun m => (eval (Input.read m)) ▸ ok m⟩
  choose wire bounds truth using wires
  refine ⟨⟨B.gates,wire 0 0 0⟩,fun a c w => wire a c ((w.val:ℤ)-n),B.mono,B.back,?_,bounds 0 0 0,
    fun a c w => bounds a c _,?_⟩
  · rw [cc2] at budget
    change B.gates.length ≤ _
    refine Nat.le_trans (m := classes*(q+8*b+classes+10)*(2*diam+1)*volume) (by simpa only [Nat.mul_assoc] using budget) ?_
    have hc : classes ≤ p+1 := by
      exact Finset.card_image_le.trans (by simp [P])
    have hd : diam ≤ n/6 := by
      apply PEqualNP.Outside.L_meta_61174_aux.diamBound n cost
      intro i j
      exact Nat.div_le_div_right (Nat.le_of_lt
        (PEqualNP.Outside.L_meta_61174_aux.dist_limit_vertices connected (tip i) (tip j)))
    have hn : 0 < n := Nat.zero_lt_of_lt (tip 0).isLt
    have hfac : 8*(2*diam+1) ≤ (2*n+1)^2 := by
      have low : 8*(2*diam+1) ≤ 6*n+2 := by omega
      apply low.trans
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      simp only [Nat.succ_eq_add_one]
      ring_nf
      omega
    apply Nat.mul_le_mul_right volume
    calc
      classes*(q+8*b+classes+10)*(2*diam+1)
          ≤ (p+1)*(q+8*b+(p+1)+10)*(2*diam+1) := by gcongr
      _ ≤ (8*(p+1)^2*(q+b+5))*(2*diam+1) := by
        apply Nat.mul_le_mul_right
        ring_nf
        omega
      _ = (p+1)^2*(q+b+5)*(8*(2*diam+1)) := by ring
      _ ≤ (p+1)^2*(q+b+5)*(2*n+1)^2 := Nat.mul_le_mul_left _ hfac
      _ ≤ (1+(p+1)^2*(2*n+1))*(q+b+5)*(2*n+1) := by
        ring_nf
        omega
  · intro m bits good
    have bitseq : bits=List.ofFn (Input.read m) := (Input.bits m).symm
    rw [bitseq]
    exact ⟨(truth 0 0 0 m).trans (by simp only [sub_self,and_true];rfl),fun a c w => truth a c ((w.val:ℤ)-n) m⟩
