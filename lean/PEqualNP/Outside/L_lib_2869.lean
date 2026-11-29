import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2869_aux

private theorem twoHelly {I V : Type} [Nonempty I] [DecidableEq V]
    (d : Finset V) (h : d.card ≤ 2) (P : I → V → Prop)
    (pairs : ∀ i j, ∃ z ∈ d, P i z ∧ P j z) :
    ∃ z ∈ d, ∀ i, P i z := by
  classical
  let i := Classical.arbitrary I
  obtain ⟨a, ha, _⟩ := pairs i i
  by_cases all : ∀ j, P j a
  · exact ⟨a, ha, all⟩
  push Not at all
  obtain ⟨j, hj⟩ := all
  obtain ⟨b, hb, hbj, _⟩ := pairs j j
  have hba : b ≠ a := fun e => hj (e ▸ hbj)
  refine ⟨b, hb, fun k => ?_⟩
  obtain ⟨c, hc, hjc, hkc⟩ := pairs j k
  have hca : c ≠ a := fun e => hj (e ▸ hjc)
  by_contra hk
  have hcb : c ≠ b := fun e => hk (e ▸ hkc)
  have sub : ({a,b,c} : Finset V) ⊆ d := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have many := Finset.card_le_card sub
  simp [Ne.symm hba, Ne.symm hca, Ne.symm hcb] at many
  omega

abbrev Table (I V : Type) := I → V → I → V → Prop

def pivot {I V : Type} (k : I) (R : Table I V) : Table I V :=
  fun i a j b => R i a j b ∧ ∃ c, R k c k c ∧ R k c i a ∧ R k c j b

def Fits {I V : Type} (S : Set I) (R : Table I V) (x : I → V) :=
  ∀ i ∈ S, ∀ j ∈ S, R i (x i) j (x j)

private theorem insert_iff {I V : Type} [DecidableEq V]
    (S : Set I) (hS : S.Nonempty) (k : I) (hk : k ∉ S)
    (R : Table I V) (sym : ∀ i a j b, R i a j b → R j b i a)
    (d : Finset V) (hd : d.card ≤ 2) (support : ∀ v, R k v k v → v ∈ d) :
    (∃ x, Fits (insert k S) R x) ↔ ∃ x, Fits S (pivot k R) x := by
  classical
  constructor
  · rintro ⟨x, h⟩
    refine ⟨x, fun i hi j hj => ⟨h i (Or.inr hi) j (Or.inr hj), x k,
      h k (Or.inl rfl) k (Or.inl rfl), h k (Or.inl rfl) i (Or.inr hi),
      h k (Or.inl rfl) j (Or.inr hj)⟩⟩
  · rintro ⟨x, h⟩
    let _ : Nonempty S := hS.to_subtype
    obtain ⟨v, _, hv⟩ := twoHelly d hd (fun (i : S) v => R k v k v ∧ R k v i (x i)) (by
      intro i j
      obtain ⟨v, hv, hi, hj⟩ := (h i i.2 j j.2).2
      exact ⟨v, support v hv, ⟨hv, hi⟩, hv, hj⟩)
    let y := Function.update x k v
    have yk : y k = v := Function.update_self ..
    have ys (i : I) (hi : i ∈ S) : y i = x i :=
      Function.update_of_ne (show i ≠ k from fun e => hk (e ▸ hi)) ..
    refine ⟨y, fun i hi j hj => ?_⟩
    rcases hi with rfl | hi <;> rcases hj with rfl | hj
    · rw [yk]
      exact (hv (Classical.arbitrary S)).1
    · rw [yk, ys _ hj]
      exact (hv ⟨_,hj⟩).2
    · rw [ys _ hi, yk]
      exact sym _ _ _ _ (hv ⟨_,hi⟩).2
    · rw [ys _ hi, ys _ hj]
      exact (h _ hi _ hj).1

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

lemma Has.raise {B : Bank n} {a b f} (h : B.Has a f) (le : a≤b) : B.Has b f := by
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

namespace Construction

variable {n : Nat}
abbrev Bits (n : Nat) := Fin n → Bool
abbrev Pred (n : Nat) := Bits n → Prop

noncomputable def encode (p : Pred n) : BitFn n := fun x => @decide (p x) (Classical.propDecidable _)

theorem encode_ok (p : Pred n) (x : Bits n) : encode p x = true ↔ p x := by simp [encode]

def Knows (B : Bank n) (p : Pred n) := B.Wire (encode p)
def Builds (B : Bank n) (cost : Nat) (p : Pred n) := B.Grow cost (fun E => Knows E p)

theorem wk {B E : Bank n} {p : Pred n} (h : Knows B p) (e : B.Ext E) : Knows E p :=
  Bank.Wire.extend h e

theorem eqEncode (f : BitFn n) (p : Pred n) (h : ∀ x, f x = true ↔ p x) : f = encode p := by
  funext x
  exact Bool.eq_iff_iff.mpr ((h x).trans (encode_ok p x).symm)

theorem atom {B : Bank n} (e : (Bank.empty n).Ext B) (i : Fin n) :
    Builds B 0 (fun x => x i = true) := by
  have he := eqEncode (fun x : Bits n => x i) (fun x => x i = true) (fun _ => Iff.rfl)
  apply Bank.Grow.pure
  simpa only [Knows, ← he] using Bank.literal e i

theorem fixed (B : Bank n) (p : Prop) : Builds B 1 (fun _ => p) := by
  classical
  exact (B.constant (decide p)).weaken le_rfl (fun _ h => h)

theorem both {B : Bank n} {p q : Pred n} (hp : Knows B p) (hq : Knows B q) :
    Builds B 1 (fun x => p x ∧ q x) := by
  have eq := eqEncode (fun x => encode p x && encode q x) (fun x => p x ∧ q x)
    (fun x => by simp [encode_ok])
  exact (Bank.andWire hp hq).weaken le_rfl (fun _ h => by simpa only [Knows, ← eq] using h)

theorem conj {B : Bank n} {a b : Nat} {p q : Pred n} (hp : Builds B a p)
    (hq : ∀ E : Bank n, B.Ext E → Builds E b q) :
    Builds B (a+(b+1)) (fun x => p x ∧ q x) :=
  hp.bind (fun E ex hp' => (hq E ex).bind (fun _ ey hq' => both (wk hp' ey) hq'))

theorem exs {B : Bank n} {A : Type} [Fintype A] (p : A → Pred n) (c : Nat)
    (one : ∀ E : Bank n, B.Ext E → ∀ i, Builds E c (p i)) :
    Builds B (Fintype.card A*c + (Fintype.card A+1)) (fun x => ∃ i, p i x) := by
  have eq := eqEncode (Bank.any (fun i => encode (p i))) (fun x => ∃ i, p i x) (fun x => by
    rw [Bank.any_true]; simp [encode_ok])
  exact (B.collect c (fun i E => Knows E (p i)) (fun ex _ h => wk h ex) one).bind
    (fun E _ h => (Bank.orAll E _ h).weaken le_rfl (fun _ h' => by simpa only [Knows, ← eq] using h'))

theorem alls {B : Bank n} {A : Type} [Fintype A] (p : A → Pred n) (c : Nat)
    (one : ∀ E : Bank n, B.Ext E → ∀ i, Builds E c (p i)) :
    Builds B (Fintype.card A*c + (Fintype.card A+1)) (fun x => ∀ i, p i x) := by
  have eq := eqEncode (Bank.all (fun i => encode (p i))) (fun x => ∀ i, p i x) (fun x => by
    rw [Bank.all_true]; simp [encode_ok])
  exact (B.collect c (fun i E => Knows E (p i)) (fun ex _ h => wk h ex) one).bind
    (fun E _ h => (Bank.andAll E _ h).weaken le_rfl (fun _ h' => by simpa only [Knows, ← eq] using h'))

theorem exFin {B : Bank n} {a : Nat} (p : Fin a → Pred n) (c : Nat)
    (one : ∀ E : Bank n, B.Ext E → ∀ i, Builds E c (p i)) :
    Builds B (a*c+(a+1)) (fun x => ∃ i, p i x) := by simpa using exs p c one

theorem allFin {B : Bank n} {a : Nat} (p : Fin a → Pred n) (c : Nat)
    (one : ∀ E : Bank n, B.Ext E → ∀ i, Builds E c (p i)) :
    Builds B (a*c+(a+1)) (fun x => ∀ i, p i x) := by simpa using alls p c one

end Construction

namespace Elimination

open Construction
variable {I V : Type} {n : Nat}
abbrev Rel (I V : Type) (n : Nat) := I → V → I → V → Pred n
def step (k : I) (r : Rel I V n) : Rel I V n :=
  fun i a j b x => pivot k (fun l z m w => r l z m w x) i a j b

def run (l : List I) (r : Rel I V n) : Rel I V n :=
  match l with
  | [] => r
  | k :: ks => run ks (step k r)

def stepCost (i v : Nat) := (i*v*(i*v))*(v*2+(v+1)+1)

theorem buildRun [Fintype I] [Fintype V] (l : List I) (r : Rel I V n) (B : Bank n)
    (ready : ∀ i a j b, Knows B (r i a j b)) :
    B.Grow (l.length * stepCost (Fintype.card I) (Fintype.card V))
      (fun E => ∀ i a j b, Knows E (run l r i a j b)) := by
  induction l generalizing r B with
  | nil => simpa [run] using Bank.Grow.pure B ready
  | cons k ks ih =>
    let cell := Fintype.card V*2 + (Fintype.card V+1) + 1
    have one (E : Bank n) (ex : B.Ext E) (ij : (I×V)×(I×V)) :
        Builds E cell (step k r ij.1.1 ij.1.2 ij.2.1 ij.2.2) := by
      let p (c : V) : Pred n := fun x => r k c k c x ∧ r k c ij.1.1 ij.1.2 x ∧ r k c ij.2.1 ij.2.2 x
      have body := exs (B:=E) p 2 (by
        intro D ed c
        have get := fun i a j b => wk (wk (ready i a j b) ex) ed
        exact (both (get k c ij.1.1 ij.1.2) (get k c ij.2.1 ij.2.2)).bind
          (fun _ ef h => both (wk (get k c k c) ef) h))
      exact body.bind (fun _ ey h => both (wk (wk (ready ..) ex) ey) h)
    have block := B.collect cell (fun (ij : (I×V)×(I×V)) E => Knows E (step k r ij.1.1 ij.1.2 ij.2.1 ij.2.2))
      (fun ex _ h => wk h ex) one
    have rest := block.bind (fun E _ h => ih (step k r) E (fun i a j b => h ((i,a),(j,b))))
    simpa [run, stepCost, cell, Nat.succ_mul, Nat.add_comm] using rest

theorem correct [DecidableEq V] (o : I) (l : List I) (hl : l.Nodup) (ho : o ∉ l)
    (r : Rel I V n) (x : Bits n)
    (sym : ∀ i a j b, r i a j b x → r j b i a x)
    (dom : ∀ i, ∃ d : Finset V, d.card ≤ 2 ∧ ∀ a, r i a i a x → a ∈ d) :
    (∃ y, Fits {i | i = o ∨ i ∈ l} (fun i a j b => r i a j b x) y) ↔
    ∃ a, run l r o a o a x := by
  classical
  induction l generalizing r with
  | nil =>
    simp only [run]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y o, hy o (Or.inl rfl) o (Or.inl rfl)⟩
    · rintro ⟨a, ha⟩
      refine ⟨fun _ => a, ?_⟩
      intro i hi j hj
      have ei : i=o := by simpa using hi
      have ej : j=o := by simpa using hj
      simpa only [ei,ej] using ha
  | cons k ks ih =>
    obtain ⟨d,hd,hs⟩ := dom k
    let S : Set I := {i | i=o ∨ i ∈ ks}
    have hk : k ∉ S := by
      rintro (rfl | h)
      · exact ho (List.mem_cons_self)
      · exact (List.nodup_cons.mp hl).1 h
    have sets : {i : I | i=o ∨ i ∈ k::ks} = insert k S := by
      ext i
      simp [S, or_left_comm]
    rw [sets]
    refine (insert_iff S ⟨o, Or.inl rfl⟩ k hk _ sym d hd hs).trans ?_
    apply ih (List.nodup_cons.mp hl).2 (fun h => ho (List.mem_cons_of_mem _ h)) (step k r)
    · intro i a j b h
      obtain ⟨hij,c,hcc,hci,hcj⟩ := h
      exact ⟨sym _ _ _ _ hij,c,hcc,hcj,hci⟩
    · intro i
      obtain ⟨e,he,hu⟩ := dom i
      exact ⟨e,he,fun a h => hu a h.1⟩

end Elimination

namespace Masks

open scoped Sym2
private theorem stars {t : Nat} (F : SimpleGraph (Fin t)) (noniso : ∀ i, ∃ j, F.Adj i j) :
    ∃ g : Fin t → Fin t, (∀ i, g (g i) = g i) ∧
      (∀ i, g i ≠ i → F.Adj (g i) i) ∧ ∀ i, g i = i → ∃ j, j ≠ i ∧ g j = i := by
  classical
  let viable (H : SimpleGraph (Fin t)) := ∀ i, ∃ j, H.Adj i j
  obtain ⟨H, hle, hmin⟩ := exists_minimal_le_of_wellFoundedLT viable F noniso
  choose f hf using hmin.prop
  let leaf (i : Fin t) := ∀ j, H.Adj i j → j = f i
  have ends (i j : Fin t) (e : H.Adj i j) : leaf i ∨ leaf j := by
    by_contra h
    obtain ⟨nli,nlj⟩ := not_or.mp h
    have other (a b : Fin t) (hn : ¬leaf a) : ∃ z, H.Adj a z ∧ z ≠ b := by
      by_contra bad
      push Not at bad
      apply hn
      intro z hz
      exact (bad z hz).trans (bad _ (hf a)).symm
    let D := H.deleteEdges {s(i,j)}
    have hD : viable D := by
      intro x
      by_cases xi : x=i
      · subst x
        obtain ⟨z,hz,hn⟩ := other i j nli
        exact ⟨z, SimpleGraph.deleteEdges_adj.mpr ⟨hz, by simp [ hn, e.ne]⟩⟩
      by_cases xj : x=j
      · subst x
        obtain ⟨z,hz,hn⟩ := other j i nlj
        exact ⟨z, SimpleGraph.deleteEdges_adj.mpr ⟨hz, by simp [ hn, e.ne.symm]⟩⟩
      exact ⟨f x, SimpleGraph.deleteEdges_adj.mpr ⟨hf x, by simp [xi,xj]⟩⟩
    have rev : H ≤ D := hmin.le_of_le hD (H.deleteEdges_le _)
    have bad := SimpleGraph.deleteEdges_adj.mp (rev e)
    exact bad.2 (Set.mem_singleton _)
  let center (i : Fin t) := ¬leaf i ∨ (leaf (f i) ∧ i < f i)
  have next (i : Fin t) (ni : ¬center i) : center (f i) := by
    have li : leaf i := Classical.byContradiction (fun h => ni (Or.inl h))
    by_cases lf : leaf (f i)
    · have fi := lf i (hf i).symm
      exact Or.inr ⟨fi ▸ li, by rw [← fi]; exact lt_of_le_of_ne (le_of_not_gt (fun lt => ni (Or.inr ⟨lf,lt⟩))) (hf i).ne.symm⟩
    · exact Or.inl lf
  have adjLeaf (i : Fin t) (ci : center i) : leaf (f i) := by
    rcases ci with h | h
    · exact (ends i (f i) (hf i)).resolve_left h
    · exact h.1
  have notNext (i : Fin t) (ci : center i) : ¬center (f i) := by
    have lf := adjLeaf i ci
    have fi := lf i (hf i).symm
    rintro (bad | ⟨ll,lt⟩)
    · exact bad lf
    rw [← fi] at ll lt
    rcases ci with h | h
    · exact h ll
    · exact (not_lt_of_ge h.2.le) lt
  let g (i : Fin t) := if center i then i else f i
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i
    by_cases h : center i
    · simp [g,h]
    · simp [g,h,next i h]
  · intro i h
    by_cases c : center i
    · exact False.elim (h (ite_eq_left c))
    · simpa only [g, ite_eq_right c] using hle (hf i).symm
  · intro i he
    have c : center i := by
      by_contra no
      exact (hf i).ne ((ite_eq_right no).symm.trans he).symm
    exact ⟨f i, (hf i).ne.symm, (ite_eq_right (notNext i c)).trans ((adjLeaf i c) i (hf i).symm).symm⟩

private def leftBit (m : Nat) : Fin 3 := Fin.ofNat 3 m
private def rightBit (m : Nat) : Fin 3 := Fin.ofNat 3 (1-m)

private theorem edgeMask : ∀ a b : Fin 3, b ≠ a → ∃ m : Fin 2,
    a ≠ leftBit m ∧ b ≠ rightBit m := by decide

theorem cover {t : Nat} (F : SimpleGraph (Fin t))
    (shift : Fin t → Fin t → Equiv.Perm (Fin 3)) (noniso : ∀ i, ∃ j, F.Adj i j) :
    ∃ Q : Finset (Fin t → Fin 3), Q.card^3 ≤ 3^t ∧
      ∀ c : Fin t → Fin 3, (∀ i j, i<j → F.Adj i j → c j ≠ shift i j (c i)) →
        ∃ m ∈ Q, ∀ i, c i ≠ m i := by
  classical
  obtain ⟨g,idemp,adj,hasLeaf⟩ := stars F noniso
  let C := {i : Fin t // g i = i}
  let ctr (i : Fin t) : C := ⟨g i,idemp i⟩
  let fiber (s : C) := Finset.univ.filter (fun i => ctr i = s)
  let leaf (s : C) := (hasLeaf s.val s.property).choose
  have lp (s : C) : leaf s ≠ s.val ∧ g (leaf s) = s.val := (hasLeaf s.val s.property).choose_spec
  have mem (s : C) (i : Fin t) : i ∈ fiber s ↔ g i = s.val := by
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
  have sub (s : C) : ({s.val,leaf s} : Finset _) ⊆ fiber s := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact (mem _ _).2 s.property
    · exact (mem _ _).2 (lp s).2
  have two (s : C) : 2 ≤ (fiber s).card := by
    simpa [(lp s).1.symm] using Finset.card_le_card (sub s)
  have unique (s : C) (h : (fiber s).card=2) (i : Fin t) (hi : g i = s.val) (ne : i ≠ s.val) :
      i = leaf s := by
    have eq := Finset.eq_of_subset_of_card_le (sub s) (by simp [h,(lp s).1.symm])
    have hz := (mem s i).2 hi
    rw [← eq] at hz
    simpa [ne] using hz
  let price (s : C) := if (fiber s).card=2 then 2 else 3
  let along (i j : Fin t) := if i<j then shift i j else (shift j i).symm
  let omitted (s : C) (m : Nat) (i : Fin t) : Fin 3 :=
    if (fiber s).card=2 then
      if i=s.val then leftBit m else along s.val i (rightBit m)
    else if i=s.val then leftBit m + 1 else along s.val i (leftBit m)
  let make (m : (s : C) → Fin (price s)) (i : Fin t) := omitted (ctr i) (m (ctr i)).val i
  refine ⟨Finset.univ.image make, ?_, ?_⟩
  · have each (s : C) : (price s)^3 ≤ 3^(fiber s).card := by
      by_cases h : (fiber s).card=2
      · simp [price,h]
      · have b := two s
        have l : 3 ≤ (fiber s).card := by omega
        simpa [price,h] using Nat.pow_le_pow_right (by decide : 0 < 3) l
    have total : ∑ s : C, (fiber s).card = t := by
      simpa [fiber] using (Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=Finset.univ)
        (f:=ctr) (fun _ _ => Finset.mem_univ _)).symm
    calc
      _ ≤ (Fintype.card ((s : C) → Fin (price s)))^3 := Nat.pow_le_pow_left (Finset.card_image_le) 3
      _ = ∏ s : C, (price s)^3 := by simp [Fintype.card_pi, Finset.prod_pow]
      _ ≤ ∏ s : C, 3^(fiber s).card := Finset.prod_le_prod (fun s _ => each s)
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum, total]
  · intro c legal
    have neq (s : C) (i : Fin t) (hi : g i=s.val) (ne : i ≠ s.val) :
        c i ≠ along s.val i (c s.val) := by
      have e := adj i (hi.trans_ne ne.symm)
      rw [hi] at e
      by_cases lt : s.val < i
      · simpa [along,lt] using legal _ _ lt e
      · have bad := legal _ _ (lt_of_le_of_ne (le_of_not_gt lt) ne) e.symm
        simp only [along, lt, ite_false]
        intro he
        exact bad (((shift i s.val).eq_symm_apply.mp he).symm)
    have one (s : C) : ∃ m : Fin (price s), ∀ i, g i = s.val → c i ≠ omitted s m.val i := by
      by_cases h : (fiber s).card=2
      · let p := along s.val (leaf s)
        have nh : p.symm (c (leaf s)) ≠ c s.val := by
          intro e
          exact neq s (leaf s) (lp s).2 (lp s).1 (p.symm_apply_eq.mp e)
        obtain ⟨m,hm,hn⟩ := edgeMask _ _ nh
        refine ⟨⟨m.val,by simpa [price,h] using m.isLt⟩,?_⟩
        intro i hi
        by_cases e : i=s.val
        · simpa [omitted,h,e] using hm
        · have ii := unique s h i hi e
          subst i
          simp only [omitted,h,ite_true,(lp s).1,ite_false]
          intro bad
          exact hn (p.symm_apply_eq.mpr bad)
      · refine ⟨⟨(c s.val).val,by simp [price,h]⟩,?_⟩
        intro i hi
        have self : leftBit (c s.val).val = c s.val := Fin.ext (Nat.mod_eq_of_lt (c s.val).isLt)
        by_cases e : i=s.val
        · simp [omitted,h,e,self]
        · simpa [omitted,h,e,self] using neq s i hi e
    choose m hm using one
    exact ⟨make m,Finset.mem_image.mpr ⟨m,Finset.mem_univ _,rfl⟩,fun i => hm (ctr i) i rfl⟩

end Masks

namespace Network
open Construction Elimination
abbrev P (t b : Nat) := Fin t ⊕ Fin b
abbrev J (D : Nat) := Fin (D+1)
abbrev W (K : Nat) := Fin (2*K+1)
abbrev N (t b q D K : Nat) := (t+b)*(D+1)+q*(2*K+1)+2
abbrev Query (q K : Nat) := Option (Fin q × W K)
structure Data (n t b q D K : Nat) where
  G : SimpleGraph (Fin n)
  side : Fin n → Bool
  root : Fin n
  tip : P t b → Fin n
  u : Fin q → P t b
  v : Fin q → P t b
  lev : P t b → J D → Int
  modes : Fin t → Fin 3 → J D

variable {n t b q D K : Nat}
abbrev Addr (t b q D K : Nat) := Fin (N t b q D K)
def ai (p : P t b) (j : J D) : Addr t b q D K :=
  Fin.castAdd 2 (Fin.castAdd (q*(2*K+1)) (finProdFinEquiv (finSumFinEquiv p,j)))
def mi (e : Fin q) (w : W K) : Addr t b q D K :=
  Fin.castAdd 2 (Fin.natAdd ((t+b)*(D+1)) (finProdFinEquiv (e,w)))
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

def pack (A : P t b → J D → Bool) (M : Fin q → W K → Bool) : Bits (N t b q D K) :=
  Fin.append (Fin.append (arr (Fin.append (fun i => A (.inl i)) (fun i => A (.inr i)))) (arr M))
    (![false,true] : Fin 2 → Bool)
theorem packA (A : P t b → J D → Bool) (M : Fin q → W K → Bool) (i : P t b) (j : J D) :
    pack A M (ai i j) = A i j := by cases i <;> simp [pack,ai,arr]
theorem packM (A : P t b → J D → Bool) (M : Fin q → W K → Bool) (e : Fin q) (w : W K) :
    pack A M (mi e w) = M e w := by simp [pack,mi,arr]
theorem packList (A : P t b → J D → Bool) (M : Fin q → W K → Bool) :
    List.ofFn (pack A M) = (List.ofFn (fun i => List.ofFn (A (.inl i)))).flatten ++
      (List.ofFn (fun i => List.ofFn (A (.inr i)))).flatten ++
      (List.ofFn (fun e => List.ofFn (M e))).flatten ++ [false,true] := by
  have h : List.ofFn (![false,true] : Fin 2 → Bool)=[false,true] := by decide
  rw [pack,List.ofFn_fin_append,List.ofFn_fin_append,arrList,arrList,h]
  have eq : (fun i => List.ofFn (Fin.append (fun i => A (.inl i)) (fun i => A (.inr i)) i)) =
      Fin.append (fun i => List.ofFn (A (.inl i))) (fun i => List.ofFn (A (.inr i))) := by
    funext i
    exact Fin.addCases (fun j => by simp) (fun j => by simp) i
  rw [eq,List.ofFn_fin_append,List.flatten_append]

def num {n : Nat} (a : W n) : Int := (a.val : Int)-n
theorem numInj {n : Nat} : Function.Injective (@num n) := by
  intro a b h
  apply Fin.ext
  unfold num at h
  omega

namespace Data
variable (d : Data n t b q D K)
abbrev Mask (t : Nat) := Fin t → Fin 3
def permitted (m : Mask t) (p : P t b) (j : J D) : Prop :=
  match p with
  | .inl i => ∃ c, c ≠ m i ∧ d.modes i c = j
  | .inr _ => True
def point (i : Option (P t b)) := i.elim d.root d.tip
def unary (m : Mask t) (i : Option (P t b)) (a : W n) : Pred (N t b q D K) :=
  match i with
  | none => fun _ => num a = 0
  | some p => fun x => ∃ j, (d.permitted m p j ∧ d.lev p j = num a) ∧ x (ai p j) = true
def allowed (Q : Query q K) (e : Fin q) (z : Int) : Pred (N t b q D K) :=
  fun x => ∃ w, (num w = z ∧ (∀ k, Q = some (e,k) → w=k)) ∧ x (mi e w) = true
def direction (Q : Query q K) (i : Option (P t b)) (a : W n) (j : Option (P t b)) (b' : W n) :
    Pred (N t b q D K) := fun x =>
  6*(num b'-num a) ≤ (d.G.dist (d.point i) (d.point j) : Int) ∧
    ∀ e, if i=some (d.u e) ∧ j=some (d.v e) then allowed Q e (num b'-num a) x else True
def half (m : Mask t) (Q : Query q K) (i : Option (P t b)) (a : W n) (j : Option (P t b)) (b' : W n) :
    Pred (N t b q D K) := fun x => d.unary m i a x ∧ d.direction Q i a j b' x
def rel (m : Mask t) (Q : Query q K) : Rel (Option (P t b)) (W n) (N t b q D K) :=
  fun i a j b' x => d.half m Q i a j b' x ∧ d.half m Q j b' i a x

def exCost (a c : Nat) := a*c+(a+1)
def uCost (D : Nat) := exCost (D+1) 2
def eCost (K : Nat) := exCost (2*K+1) 2
def dCost (q K : Nat) := 1+(exCost q (eCost K)+1)
def hCost (q D K : Nat) := uCost D+(dCost q K+1)
def rCost (q D K : Nat) := hCost q D K+(hCost q D K+1)

theorem buildU (m : Mask t) (B : Bank (N t b q D K)) (ex : (Bank.empty _).Ext B)
    (i : Option (P t b)) (a : W n) : Builds B (uCost D) (d.unary m i a) := by
  cases i with
  | none =>
    exact (fixed B _).weaken (by unfold uCost exCost; omega) (fun _ h => h)
  | some p =>
    apply exFin (c:=2)
    intro E ey j
    exact conj (fixed E _) (fun _ ez => atom (fun h => ez (ey (ex h))) _)

theorem buildA (Q : Query q K) (e : Fin q) (z : Int) (B : Bank (N t b q D K)) (ex : (Bank.empty _).Ext B) :
    Builds B (eCost K) (allowed Q e z) := by
  apply exFin (c:=2)
  intro E ey w
  exact conj (fixed E _) (fun _ ez => atom (fun h => ez (ey (ex h))) _)

theorem buildD (Q : Query q K) (i : Option (P t b)) (a : W n) (j : Option (P t b)) (b' : W n)
    (B : Bank (N t b q D K)) (ex : (Bank.empty _).Ext B) : Builds B (dCost q K) (d.direction Q i a j b') := by
  apply conj (fixed B _)
  intro E ey
  apply allFin (c:=eCost K)
  intro U eu e
  by_cases he : i=some (d.u e) ∧ j=some (d.v e)
  · simp only [he]
    exact buildA Q e _ U (fun h => eu (ey (ex h)))
  · simp only [he,ite_false]
    exact (fixed U True).weaken (by unfold eCost exCost; omega) (fun _ h => h)

theorem buildH (m : Mask t) (Q : Query q K) (i : Option (P t b)) (a : W n) (j : Option (P t b)) (b' : W n)
    (B : Bank (N t b q D K)) (ex : (Bank.empty _).Ext B) : Builds B (hCost q D K) (d.half m Q i a j b') :=
  conj (d.buildU m B ex i a) (fun E ey => d.buildD Q i a j b' E (fun h => ey (ex h)))

theorem buildR (m : Mask t) (Q : Query q K) (i : Option (P t b)) (a : W n) (j : Option (P t b)) (b' : W n)
    (B : Bank (N t b q D K)) (ex : (Bank.empty _).Ext B) : Builds B (rCost q D K) (d.rel m Q i a j b') :=
  conj (d.buildH m Q i a j b' B ex) (fun E ey => d.buildH m Q j b' i a E (fun h => ey (ex h)))

noncomputable def pivs (t b : Nat) : List (Option (P t b)) :=
  (Finset.univ : Finset (P t b)).toList.map some

def branch (m : Mask t) (Q : Query q K) : Pred (N t b q D K) :=
  fun x => ∃ a, run (pivs t b) (d.rel m Q) none a none a x

def branchCost (n t b q D K : Nat) :=
  let i := t+b+1
  let v := 2*n+1
  (i*v*(i*v)) * rCost q D K + ((t+b)*stepCost i v + exCost v 0)

theorem buildBranch (m : Mask t) (Q : Query q K) (B : Bank (N t b q D K)) (ex : (Bank.empty _).Ext B) :
    Builds B (branchCost n t b q D K) (d.branch m Q) := by
  let I := Option (P t b)
  let V := W n
  let r := d.rel m Q
  have ready := B.collect (rCost q D K) (fun (p : (I×V)×(I×V)) E => Knows E (r p.1.1 p.1.2 p.2.1 p.2.2))
    (fun ey _ h => wk h ey) (fun E ey p => d.buildR m Q _ _ _ _ E (fun h => ey (ex h)))
  have comp := ready.bind (fun E _ h =>
    (buildRun (pivs t b) r E (fun i a j b' => h ((i,a),(j,b')))).bind (fun U eu hu =>
      exFin (fun a => run (pivs t b) r none a none a) 0 (fun Z ez a => Bank.Grow.pure Z (wk (hu ..) ez))))
  change B.Grow _ (fun E => Knows E (fun x => ∃ a, run (pivs t b) (d.rel m Q) none a none a x))
  simpa [branchCost,exCost,pivs,I,V,P,W,r, Nat.add_comm 1] using comp

def result (masks : Finset (Mask t)) (Q : Query q K) : Pred (N t b q D K) :=
  fun x => ∃ m : masks, d.branch m.val Q x

def circuitCost (n t b q D K masks : Nat) :=
  (q*(2*K+1)+1)*exCost masks (branchCost n t b q D K)

theorem buildResult (masks : Finset (Mask t)) :
    ∃ (B : Bank (N t b q D K)), B.gates.length ≤ circuitCost n t b q D K masks.card ∧
      ∀ Q, Knows B (d.result masks Q) := by
  let B := Bank.empty (N t b q D K)
  have allQ := B.collect (exCost masks.card (branchCost n t b q D K))
    (fun (Q : Query q K) E => Knows E (d.result masks Q)) (fun ex _ h => wk h ex) (by
      intro E ex Q
      change Builds E _ (fun x => ∃ m : masks, d.branch m.val Q x)
      simpa [exCost] using exs (B:=E) (fun m : masks => d.branch m.val Q)
        (branchCost n t b q D K) (fun U eu m => d.buildBranch m.val Q U (fun h => eu (ex h))))
  obtain ⟨E,_,hs,he⟩ := allQ
  exact ⟨E,by simpa [B,Bank.empty,circuitCost,Query,W] using hs,he⟩

theorem sizeBound (n t b q D K m : Nat) (hm : m^3 ≤ 3^t) :
    (circuitCost n t b q D K m)^3 ≤ 3^t*(32*(n+t+b+q+D+K+2))^36 := by
  let z := n+t+b+q+D+K+1
  have hn : n ≤ z := by dsimp [z]; omega
  have ht : t ≤ z := by dsimp [z]; omega
  have hb : b ≤ z := by dsimp [z]; omega
  have hq : q ≤ z := by dsimp [z]; omega
  have hD : D ≤ z := by dsimp [z]; omega
  have hK : K ≤ z := by dsimp [z]; omega
  have lift : branchCost n t b q D K ≤ branchCost z z z z z z := by
    dsimp only [branchCost,rCost,hCost,dCost,eCost,uCost,exCost,stepCost]
    gcongr
  have poly : (z*(2*z+1)+1)*(branchCost z z z z z z+2) ≤ (32*(z+1))^12 := by
    unfold branchCost stepCost rCost hCost uCost dCost eCost exCost
    ring_nf
    omega
  let h := max m 1
  have mh : m ≤ h := le_max_left .. 
  have one : 1 ≤ h := le_max_right ..
  have linear : exCost m (branchCost n t b q D K) ≤ h*(branchCost z z z z z z+2) := by
    unfold exCost
    calc
      _ ≤ h*branchCost z z z z z z + (h+h) := by gcongr
      _ = _ := by ring
  have sz : circuitCost n t b q D K m ≤ h*(32*(z+1))^12 := calc
    _ ≤ (z*(2*z+1)+1)*(h*(branchCost z z z z z z+2)) := by unfold circuitCost; gcongr
    _ = h*((z*(2*z+1)+1)*(branchCost z z z z z z+2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ poly
  have h3 : h^3 ≤ 3^t := by
    by_cases h1 : m=0
    · simp only [h,h1,Nat.zero_max,one_pow]; exact Nat.one_le_pow _ _ (by decide)
    · simpa [h,max_eq_left (show 1 ≤ m by omega)] using hm
  calc
    _ ≤ (h*(32*(z+1))^12)^3 := Nat.pow_le_pow_left sz _
    _ = h^3 * (32*(z+1))^36 := by rw [mul_pow,←pow_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ h3

theorem extendPins {I : Type} (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (tip : I → Fin n) (h : I → ℤ)
    (connected : G.Connected) (bip : ∀ a b, G.Adj a b → side a ≠ side b)
    (tipSide : ∀ i, side (tip i)=false)
    (dist : ∀ i j, 6*(h j-h i) ≤ (G.dist (tip i) (tip j):ℤ)) :
    ∃ H : Fin n → ℤ, (∀ i, H (tip i)=6*h i) ∧ ∀ a b, G.Adj a b → |H a-H b|=1 := by
    classical
    let pin (a : Fin n) : Prop := ∃ i, tip i=a
    let value (a : Fin n) : ℤ := if pinned : pin a then 6*h (Classical.choose pinned) else 0
    have val (i : I) : value (tip i)=6*h i := by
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
    have exactTip (i : I) : H (tip i)=6*h i := (exactPins _ ⟨i,rfl⟩).trans (val i)
    exact ⟨H,exactTip,edges⟩

def color (z : ℤ) : Fin 3 :=
  ⟨(z % 3).toNat,by have h:=Int.emod_lt_of_pos z (by decide : (0:ℤ)<3); omega⟩

theorem color_val (z : ℤ) : ((color z).val:ℤ)=z % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
theorem color_zero {z : ℤ} (h : z % 3=0) : color z=0 := by
  apply Fin.ext
  exact Int.ofNat_inj.mp ((color_val z).trans h)

theorem dist_limit_vertices {G : SimpleGraph (Fin n)} (conn : G.Connected) (a b : Fin n) :
    G.dist a b< n := by
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist a b
  have short := (p.isPath_of_length_eq_dist hp).length_lt_natCard
  simpa only [hp,Nat.card_eq_fintype_card,Fintype.card_fin] using short

structure Valid : Prop where
  conn : d.G.Connected
  rootSide : d.side d.root = false
  bip : ∀ a b, d.G.Adj a b → d.side a ≠ d.side b
  tipSide : ∀ i, d.side (d.tip i)=false

def Witness (A : P t b → J D → Bool) (M : Fin q → W K → Bool) (Q : Query q K)
    (j : P t b → J D) (H : Fin n → Int) : Prop :=
  H d.root=0 ∧ (∀ x y, d.G.Adj x y → |H x-H y|=1) ∧
    (∀ i, A i (j i)=true ∧ H (d.tip i)=6*d.lev i (j i)) ∧
    ∀ e, ∃ w, M e w=true ∧ H (d.tip (d.v e))-H (d.tip (d.u e))=6*num w ∧
      ∀ k, Q=some (e,k) → w=k

def promiseB (A : P t b → J D → Bool) := ∀ i : Fin b,
  ((Finset.univ.filter (fun j => A (.inr i) j=true)).image (d.lev (.inr i))).card ≤ 2

theorem support (A : P t b → J D → Bool) (M : Fin q → W K → Bool) (m : Mask t)
    (small : d.promiseB A) (i : Option (P t b)) :
    ∃ s : Finset (W n), s.card ≤ 2 ∧ ∀ a, d.unary m i a (pack A M) → a ∈ s := by
  classical
  let s := Finset.univ.filter (fun a => d.unary m i a (pack A M))
  refine ⟨s,?_,fun a h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  rw [← Finset.card_image_of_injective s numInj]
  have inH {z : Int} (hz : z ∈ s.image num) : ∃ a : W n, d.unary m i a (pack A M) ∧ num a=z := by
    obtain ⟨a,ha,e⟩ := Finset.mem_image.mp hz
    exact ⟨a,(Finset.mem_filter.mp ha).2,e⟩
  cases i with
  | none =>
    have sub : s.image num ⊆ ({0}: Finset Int) := by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := inH hz
      exact Finset.mem_singleton.mpr ha
    exact (Finset.card_le_card sub).trans (by simp)
  | some p =>
    cases p with
    | inl i =>
      let f := fun c => d.lev (.inl i) (d.modes i c)
      have sub : s.image num ⊆ (Finset.univ.erase (m i)).image f := by
        intro z hz
        obtain ⟨a,⟨j,⟨⟨c,hc,eq⟩,hv⟩,_⟩,rfl⟩ := inH hz
        exact Finset.mem_image.mpr ⟨c,Finset.mem_erase.mpr ⟨hc,Finset.mem_univ _⟩,by simpa only [f,eq] using hv⟩
      exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))
    | inr i =>
      apply le_trans _ (small i)
      apply Finset.card_le_card
      intro z hz
      obtain ⟨a,⟨j,⟨_,hv⟩,on⟩,rfl⟩ := inH hz
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        simpa [packA] using on⟩,hv⟩

theorem tableSpec (vld : d.Valid) (A : P t b → J D → Bool) (M : Fin q → W K → Bool)
    (m : Mask t) (Q : Query q K) :
    (∃ z : Option (P t b) → W n, ∀ i j, d.rel m Q i (z i) j (z j) (pack A M)) ↔
      ∃ H j, (∀ p, d.permitted m p (j p)) ∧ d.Witness A M Q j H := by
  classical
  constructor
  · rintro ⟨z,h⟩
    have zero : num (z none) = 0 := (h none none).1.1
    have each (p : P t b) : ∃ j, (d.permitted m p j ∧ d.lev p j = num (z (some p))) ∧ A p j=true := by
      have pin := (h (some p) none).1.1
      simpa only [unary,packA] using pin
    choose j hj using each
    obtain ⟨H,ht,edge⟩ := extendPins d.G d.side d.point (fun i => num (z i)) vld.conn vld.bip
      (fun i => by cases i with | none => exact vld.rootSide | some p => exact vld.tipSide p)
      (fun i j => (h i j).1.2.1)
    have eq (p : P t b) : H (d.tip p)=6*num (z (some p)) := ht (some p)
    refine ⟨H,j,fun p => (hj p).1.1, ?_,edge,fun p => ⟨(hj p).2, by rw [(hj p).1.2,eq]⟩,?_⟩
    · simpa [point,zero] using ht none
    · intro e
      have w := (h (some (d.u e)) (some (d.v e))).1.2.2 e
      simp only [and_self,ite_true,allowed,packM] at w
      obtain ⟨k,⟨dk,mark⟩,on⟩ := w
      exact ⟨k,on,by rw [eq,eq,dk]; ring,mark⟩
  · rintro ⟨H,j,hj,origin,edge,pins,menu⟩
    let level (i : Option (P t b)) : Int := i.elim 0 (fun p => d.lev p (j p))
    have pos (i : Option (P t b)) : H (d.point i)=6*level i := by
      cases i with
      | none => simpa [point,level] using origin
      | some p => exact (pins p).2
    have conv (i : Option (P t b)) : ∃ a : W n, num a = level i := by
      have u := HeightExtension.dist_limit vld.conn H edge d.root (d.point i)
      have v := HeightExtension.dist_limit vld.conn H edge (d.point i) d.root
      have u' := dist_limit_vertices vld.conn d.root (d.point i)
      have v' := dist_limit_vertices vld.conn (d.point i) d.root
      rw [origin,pos] at u v
      refine ⟨⟨(level i+n).toNat,by omega⟩,?_⟩
      unfold num
      dsimp
      omega
    choose z hz using conv
    have unaryOk (i : Option (P t b)) : d.unary m i (z i) (pack A M) := by
      cases i with
      | none => exact hz none
      | some p => exact ⟨j p,⟨hj p,(hz (some p)).symm⟩,by rw [packA]; exact (pins p).1⟩
    have dir (i j : Option (P t b)) : d.direction Q i (z i) j (z j) (pack A M) := by
      constructor
      · have h := HeightExtension.dist_limit vld.conn H edge (d.point i) (d.point j)
        rw [pos,pos] at h
        rw [hz,hz]
        omega
      · intro e
        split
        next he =>
          obtain ⟨rfl,rfl⟩ := he
          obtain ⟨w,on,delta,mark⟩ := menu e
          refine ⟨w,⟨?_,mark⟩,by rw [packM]; exact on⟩
          have u := pos (some (d.u e))
          have v := pos (some (d.v e))
          change H (d.tip (d.u e))=6*level (some (d.u e)) at u
          change H (d.tip (d.v e))=6*level (some (d.v e)) at v
          rw [hz,hz]
          omega
        next => trivial
    exact ⟨z,fun i j => ⟨⟨unaryOk i,dir i j⟩,unaryOk j,dir j i⟩⟩

theorem branchSpec (vld : d.Valid) (A : P t b → J D → Bool) (M : Fin q → W K → Bool)
    (m : Mask t) (Q : Query q K) (small : d.promiseB A) :
    d.branch m Q (pack A M) ↔ ∃ H j, (∀ p, d.permitted m p (j p)) ∧ d.Witness A M Q j H := by
  have l := correct (V:=W n) none (pivs t b) (by exact List.Nodup.map (fun _ _ h => Option.some.inj h) (Finset.nodup_toList _))
    (by simp [pivs]) (d.rel m Q) (pack A M) (fun _ _ _ _ h => h.symm) (by
      intro i
      obtain ⟨s,hs,h⟩ := d.support A M m small i
      exact ⟨s,hs,fun a ha => h a ha.1.1⟩)
  refine l.symm.trans (Iff.trans ?_ (d.tableSpec vld A M m Q))
  have full (i : Option (P t b)) : i=none ∨ i ∈ pivs t b := by cases i <;> simp [pivs]
  exact ⟨fun ⟨z,h⟩ => ⟨z,fun i j => h i (full i) j (full j)⟩,
    fun ⟨z,h⟩ => ⟨z,fun i _ j _ => h i j⟩⟩

def Physical (A : P t b → J D → Bool) (M : Fin q → W K → Bool) (S : Finset (Fin t)) (a : Fin t → J D) :=
  let live (i : P t b) := Sum.elim (fun j => j ∈ S) (fun _ => True) i
  ∃ (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
    H d.root = 0 ∧ (∀ x, H x % 3 = ((f x).val : Int)) ∧
    (∀ x y, d.G.Adj x y → |H x-H y|=1) ∧
    (∀ i ∈ S, A (.inl i) (a i) = true ∧ H (d.tip (.inl i)) = 6*d.lev (.inl i) (a i)) ∧
    (∀ i : Fin b, ∃ j, A (.inr i) j = true ∧ H (d.tip (.inr i)) = 6*d.lev (.inr i) j) ∧
    ∀ e, live (d.u e) → live (d.v e) → mid e ≠ f (d.tip (d.u e)) ∧ mid e ≠ f (d.tip (d.v e)) ∧
      ∃ k : W K, M e k=true ∧ H (d.tip (d.v e))-H (d.tip (d.u e))=6*num k

def Global (A : P t b → J D → Bool) (M : Fin q → W K → Bool) (Q : Query q K) :=
  ∃ (H : Fin n → Int) (j : P t b → J D) (c : Fin t → Fin 3),
    (∀ i, d.modes i (c i)=j (.inl i)) ∧ d.Witness A M Q j H

theorem restrict {A : P t b → J D → Bool} {M : Fin q → W K → Bool} {Q : Query q K}
    {j : P t b → J D} {H : Fin n → Int} (wit : d.Witness A M Q j H)
    (S : Finset (Fin t)) : d.Physical A M S (fun i => j (.inl i)) := by
  obtain ⟨orig,edge,pins,menu⟩ := wit
  have cl (p : P t b) : color (H (d.tip p))=0 := by
    apply color_zero
    rw [(pins p).2]
    omega
  refine ⟨H,fun v => color (H v),fun _ => 1,orig,fun x => (color_val _).symm,edge,
    fun i _ => pins (.inl i),fun i => ⟨_,pins (.inr i)⟩,?_⟩
  intro e _ _
  obtain ⟨w,on,hd,_⟩ := menu e
  exact ⟨by simpa only [cl] using (by decide : (1:Fin 3) ≠ 0),by simpa only [cl] using (by decide : (1:Fin 3) ≠ 0),w,on,hd⟩

def promiseF (A : P t b → J D → Bool) (M : Fin q → W K → Bool)
    (F : SimpleGraph (Fin t)) (shift : Fin t → Fin t → Equiv.Perm (Fin 3)) :=
  ∀ i j, i<j → F.Adj i j → ∀ c : Fin t → Fin 3,
    d.Physical A M {i,j} (fun l => d.modes l (c l)) → c j ≠ shift i j (c i)

theorem resultSpec (vld : d.Valid) (A : P t b → J D → Bool) (M : Fin q → W K → Bool)
    (F : SimpleGraph (Fin t)) (shift : Fin t → Fin t → Equiv.Perm (Fin 3))
    (masks : Finset (Mask t)) (cover : ∀ c : Mask t,
      (∀ i j, i<j → F.Adj i j → c j ≠ shift i j (c i)) → ∃ m ∈ masks, ∀ i, c i ≠ m i)
    (small : d.promiseB A) (forbid : d.promiseF A M F shift) (Q : Query q K) :
    d.result masks Q (pack A M) ↔ d.Global A M Q := by
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨H,j,allow,wit⟩ := (d.branchSpec vld A M m Q small).mp h
    have per (i : Fin t) : ∃ c, c ≠ m.val i ∧ d.modes i c=j (.inl i) := allow (.inl i)
    choose c hc using per
    exact ⟨H,j,c,fun i => (hc i).2,wit⟩
  · rintro ⟨H,j,c,eq,wit⟩
    have legal (i l : Fin t) (lt : i<l) (adj : F.Adj i l) := forbid i l lt adj c (by
      simpa only [eq] using d.restrict wit {i,l})
    obtain ⟨m,hm,mc⟩ := cover c legal
    refine ⟨⟨m,hm⟩,(d.branchSpec vld A M m Q small).mpr ⟨H,j,?_,wit⟩⟩
    intro p
    cases p with
    | inl i => exact ⟨c i,mc i,eq i⟩
    | inr i => trivial

theorem globalNone (A : P t b → J D → Bool) (M : Fin q → W K → Bool) :
    d.Global A M none ↔ ∃ a : Fin t → J D, (∀ i, ∃ c, a i = d.modes i c) ∧
      d.Physical A M Finset.univ a := by
  constructor
  · rintro ⟨H,j,c,eq,wit⟩
    exact ⟨_,fun i => ⟨c i,(eq i).symm⟩,d.restrict wit Finset.univ⟩
  · rintro ⟨a,hm,H,_,_,orig,_,edge,tt,bb,menu⟩
    choose c hc using hm
    choose z hz using bb
    let j := Sum.elim a z
    have live (i : P t b) : Sum.elim (fun l => l ∈ (Finset.univ : Finset (Fin t))) (fun _ => True) i := by
      cases i <;> simp
    refine ⟨H,j,c,fun i => (hc i).symm,orig,edge,?_,?_⟩
    · intro p
      cases p with
      | inl i => exact tt i (Finset.mem_univ _)
      | inr i => exact hz i
    · intro e
      obtain ⟨w,hw,hd⟩ := (menu e (live _) (live _)).2.2
      exact ⟨w,hw,hd,by simp⟩

theorem globalSome (A : P t b → J D → Bool) (M : Fin q → W K → Bool) (e : Fin q) (k : W K) :
    d.Global A M (some (e,k)) ↔ M e k=true ∧
      ∃ (H : Fin n → Int) (a : Fin t → J D) (z : Fin b → J D),
        (∀ i, ∃ c, a i=d.modes i c) ∧ H d.root=0 ∧
        (∀ x y, d.G.Adj x y → |H x-H y|=1) ∧
        (∀ i, A (.inl i) (a i)=true ∧ H (d.tip (.inl i))=6*d.lev (.inl i) (a i)) ∧
        (∀ i, A (.inr i) (z i)=true ∧ H (d.tip (.inr i))=6*d.lev (.inr i) (z i)) ∧
        (∀ f, ∃ w : W K, M f w=true ∧ H (d.tip (d.v f))-H (d.tip (d.u f))=6*num w) ∧
        H (d.tip (d.v e))-H (d.tip (d.u e))=6*num k := by
  constructor
  · rintro ⟨H,j,c,hc,orig,edge,pins,menu⟩
    obtain ⟨w,hw,hd,mark⟩ := menu e
    obtain rfl := mark k rfl
    refine ⟨hw,H,fun i => j (.inl i),fun i => j (.inr i),fun i => ⟨c i,(hc i).symm⟩,
      orig,edge,fun i => pins (.inl i),fun i => pins (.inr i),?_,hd⟩
    intro f
    obtain ⟨w',hw',hd',_⟩ := menu f
    exact ⟨w',hw',hd'⟩
  · rintro ⟨on,H,a,z,hm,orig,edge,tt,bb,menu,delta⟩
    choose c hc using hm
    refine ⟨H,Sum.elim a z,c,fun i => (hc i).symm,orig,edge,?_,?_⟩
    · intro p
      cases p with
      | inl i => exact tt i
      | inr i => exact bb i
    · intro f
      by_cases h : f=e
      · subst f
        exact ⟨k,on,delta,by intro k' eq; simpa using eq⟩
      · obtain ⟨w,hw,hd⟩ := menu f
        refine ⟨w,hw,hd,fun k' eq => ?_⟩
        exact (h (congrArg Prod.fst (Option.some.inj eq)).symm).elim

end Data
end Network

end PEqualNP.Outside.L_lib_2869_aux

open PEqualNP.Outside.L_lib_2869_aux

theorem PEqualNP.Outside.L_lib_2869 : (∀ n t b q D K : Nat, let T := Fin t
  let B := Fin b
  let P := T ⊕ B
  let J := Fin (D+1)
  let W := Fin (2*K+1)
  ∀ (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (root : Fin n) (tip : P → Fin n)
      (u v : Fin q → P) (lev : P → J → Int),
    G.Connected → side root = false → (∀ x y, G.Adj x y → side x ≠ side y) →
    (∀ i, side (tip i) = false) →
    let inputs := (t+b)*(D+1)+q*(2*K+1)+2
    ∀ (modes : T → Fin 3 → J) (F : SimpleGraph T)
        (shift : T → T → Equiv.Perm (Fin 3)), (∀ i, ∃ j, F.Adj i j) →
      ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin q → W → Nat),
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
        C.size^3 ≤ 3^t*(32*(n+t+b+q+D+K+2))^36 ∧ C.output < inputs+C.size ∧
        (∀ e k, out e k < inputs+C.size) ∧
        ∀ (A : P → J → Bool) (M : Fin q → W → Bool),
          let bits := (List.ofFn (fun i : T => List.ofFn (A (.inl i)))).flatten ++
            (List.ofFn (fun i : B => List.ofFn (A (.inr i)))).flatten ++
            (List.ofFn (fun e => List.ofFn (M e))).flatten ++ [false,true]
          let physical := fun (S : Finset T) (a : T → J) =>
            let live := fun i : P => Sum.elim (fun j => j ∈ S) (fun _ => True) i
            ∃ (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
              H root = 0 ∧ (∀ x, H x % 3 = ((f x).val : Int)) ∧
              (∀ x y, G.Adj x y → |H x-H y|=1) ∧
              (∀ i ∈ S, A (.inl i) (a i) = true ∧ H (tip (.inl i)) = 6*lev (.inl i) (a i)) ∧
              (∀ i : B, ∃ j, A (.inr i) j = true ∧ H (tip (.inr i)) = 6*lev (.inr i) j) ∧
              ∀ e, live (u e) → live (v e) →
                mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧
                ∃ k : W, M e k = true ∧ H (tip (v e))-H (tip (u e))=6*((k.val : Int)-K)
          (∀ i : B, ((Finset.univ.filter (fun j => A (.inr i) j = true)).image (lev (.inr i))).card ≤ 2) →
          (∀ i j, i < j → F.Adj i j → ∀ c : T → Fin 3,
            physical ({i,j} : Finset T) (fun l => modes l (c l)) → c j ≠ shift i j (c i)) →
          let solutions := fun a : T → J => (∀ i, ∃ c, a i = modes i c) ∧ physical Finset.univ a
          ((C.wires bits).getD C.output false = true ↔ ∃ a, solutions a) ∧
          ∀ e k, ((C.wires bits).getD (out e k) false = true ↔
            M e k = true ∧ ∃ (H : Fin n → Int) (a : T → J) (z : B → J),
              (∀ i, ∃ c, a i = modes i c) ∧ H root = 0 ∧
              (∀ x y, G.Adj x y → |H x-H y|=1) ∧
              (∀ i, A (.inl i) (a i) = true ∧ H (tip (.inl i)) = 6*lev (.inl i) (a i)) ∧
              (∀ i, A (.inr i) (z i) = true ∧ H (tip (.inr i)) = 6*lev (.inr i) (z i)) ∧
              (∀ f, ∃ w : W, M f w = true ∧ H (tip (v f))-H (tip (u f))=6*((w.val : Int)-K)) ∧
              H (tip (v e))-H (tip (u e))=6*((k.val : Int)-K))) := by
  classical
  intro n t b q D K T B P J W G side root tip u v lev conn rootSide bip tips inputs modes F shift noniso
  let d : Network.Data n t b q D K := ⟨G,side,root,tip,u,v,lev,modes⟩
  have valid : d.Valid := ⟨conn,rootSide,bip,tips⟩
  obtain ⟨masks,mass,cover⟩ := Masks.cover F shift noniso
  obtain ⟨bank,budget,ready⟩ := d.buildResult masks
  choose depth addr bound _ evaluate using ready
  refine ⟨⟨bank.gates,addr none⟩,fun e k => addr (some (e,k)),bank.mono,bank.back,?_,
    bound none,fun e k => bound (some (e,k)),?_⟩
  · exact (Nat.pow_le_pow_left budget 3).trans (Network.Data.sizeBound _ _ _ _ _ _ _ mass)
  · intro A M bits phys small forbid solutions
    have bitsEq : bits = List.ofFn (Network.pack A M) := (Network.packList A M).symm
    have spec (Q : Network.Query q K) :
        bank.val (addr Q) (Network.pack A M)=true ↔ d.Global A M Q := by
      rw [evaluate]
      exact (Construction.encode_ok _ _).trans (d.resultSpec valid A M F shift masks cover small forbid Q)
    rw [bitsEq]
    exact ⟨(spec none).trans (d.globalNone A M),
      fun e k => (spec (some (e,k))).trans (d.globalSome A M e k)⟩
