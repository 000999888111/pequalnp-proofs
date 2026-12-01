import PEqualNP.Defs

-- The two-mode live-state and cofactor checker follows L_meta_1674 and L_meta_670.
-- The graph, restrictions and all search certificates below are for L_meta_121998.

-- Shared forest and cofactor certificates from L_meta_1674 and PR 11111 for L_meta_1677.
-- The original credit line is retained below. The two root certificates here cover the unpinned graph.

-- The checker and the bound certificates are adapted from PEqualNP/Outside/L_meta_1667.lean (Apache-2.0).
-- Two modes: u=false are monotone runs (AND, OR); u=true are runs up to complement, where negation is free.
namespace PEqualNP.Outside.L_meta_121998
open PEqualNP.CircuitLowerBounds
def natLimbs (xs : List Nat) : Nat := xs.foldl (fun a n => (a <<< 80) + n) 0
def bitLimbs {n : Nat} (xs : List Nat) : BitVec n := BitVec.ofNat n (natLimbs xs)
abbrev Sig := BitVec 512
def zero : Sig := 0
def one : Sig := BitVec.allOnes 512
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩ 
  all_goals simp_all [flipOp,allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Fin 512) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)

-- Remove a last computed signal from a backward derivation. A gate whose value
-- is already available, or is unused by the suffix, needs no entry in the plan.
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _

private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]

theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩

theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩

theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)

theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))

theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]

theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega


abbrev Row := Fin 512
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]

theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩

theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r

theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _

theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl

theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl

theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]

theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)


theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]

theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl

theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def inputs : List Sig := [(bitLimbs [0xaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa]),(bitLimbs [0xcccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc]),(bitLimbs [0xf0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0]),(bitLimbs [0xff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00]),(bitLimbs [0xffff0000,0xffff0000ffff0000ffff,0xffff0000ffff0000,0xffff0000ffff0000ffff,0xffff0000ffff0000,0xffff0000ffff0000ffff,0xffff0000ffff0000]),(bitLimbs [0xffffffff,0xffffffff0000,0xffffffff00000000,0xffffffff00000000ffff,0xffff00000000ffffffff,0xffffffff0000,0xffffffff00000000]),(bitLimbs [0xffffffff,0xffffffff000000000000,0xffffffffffffffff,65535,0xffffffffffff00000000,0xffffffffffff,0xffff0000000000000000]),(bitLimbs [0xffffffff,0xffffffffffffffffffff,0xffff0000000000000000,65535,0xffffffffffffffffffff,0xffffffff000000000000,0]),(bitLimbs [0xffffffff,0xffffffffffffffffffff,0xffffffffffffffffffff,0xffffffffffffffff0000,0,0,0])]
def graph : Sig := (bitLimbs [0xffffffff,0xfffffffeffffffffffff,0xfffefffffffffffffffe,0xfffeffeefefeeca0ffff,0xfffffffffffeffffffff,0xfffffffeffffffffffff,0xfffefffeffeefefeeca0])
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 2) || (x 1 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 2 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 5 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 7)
theorem edge_table : ∀ r : Row, bit r graph = edge (sample r) := by decide +kernel
theorem graph_proper : proper graph := by unfold proper; decide +kernel
theorem input_list : List.ofFn (fun j : Fin 9 => inputs.getD j.val zero) = inputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = inputs.map (bit r) := by
  rw [←input_list]
  rw [List.map_ofFn]
  rfl

theorem table_eval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates inputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl

def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]

theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h

def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S

def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv

theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega

theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega



def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))

theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w

def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2

def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws

theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]

theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]

theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp

def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p

def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))

theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h

theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))

theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h

abbrev Choice := Nat × Sig × Sig
def choiceVal (c : Choice) := bin c.1 c.2.1 c.2.2
def allowedB (u : Bool) (d : Nat) := decide (d<2) || (u && decide (d<4))
theorem allowedB_ok {u d} (h : allowedB u d=true) : allowed u d := by
  simpa [allowedB,allowed] using h
def choiceOK (u : Bool) (d : Sig) (pool : List Sig) (c : Choice) :=
  allowedB u c.1 && (availableB u d pool c.2.1 && availableB u d pool c.2.2)

theorem pay_choice {u} {f : Row → Row} {d : Sig} {roots bank pool q}
    (dom : ∀ r, bit (f r) d = true) (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (c : Choice) (valid : choiceOK u d pool c = true) :
    ∃ next, Reach u roots (q+1) next ∧ poolSupply u f next (choiceVal c :: pool) := by
  simp only [choiceOK,Bool.and_eq_true] at valid
  obtain ⟨op,x,y,e,hx,hy,_,_⟩ := comb_prime (allowedB_ok valid.1) (availableB_sound dom hs valid.2.1)
    (availableB_sound dom hs valid.2.2)
  refine ⟨_,Reach.two op hp hx hy,?_⟩
  intro a hm
  rcases List.mem_cons.mp hm with rfl | hm
  · rw [choiceVal,obs_bin,restrict_comb,e]
    exact Or.inl (by simp)
  · exact available_cons _ (hs _ hm)

def makePool (u : Bool) (d : Sig) (pool : List Sig) : List Choice → Option (List Sig)
  | [] => some pool
  | c::cs => if choiceOK u d pool c then makePool u d (choiceVal c::pool) cs else none

theorem makePool_sound {u} {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    {roots bank q pool} (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (cs : List Choice) {result} (ok : makePool u d pool cs = some result) :
    ∃ next, Reach u roots (q+cs.length) next ∧ poolSupply u f next result := by
  induction cs generalizing bank q pool with
  | nil => cases ok; exact ⟨_,hp,hs⟩
  | cons c cs ih =>
    simp only [makePool] at ok
    split at ok
    next h =>
      obtain ⟨next,hr,sh⟩ := pay_choice dom hp hs c h
      obtain ⟨out,hr',sh'⟩ := ih hr sh ok
      exact ⟨out,by simpa [Nat.add_assoc,Nat.add_comm 1] using hr',sh'⟩
    next => contradiction

def isMaskedConstant (d a : Sig) := masked d a == zero || masked d a == d
theorem count_constants {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    (ws : List Sig) : ws.countP (isMaskedConstant d) ≤ mass ((ws.map observe).map (restrictRows f)) := by
  classical
  induction ws with
  | nil => simp [mass]
  | cons a ws ih =>
    simp only [List.countP_cons,List.map_cons,mass_cons]
    cases h : isMaskedConstant d a
    · simpa using (Nat.le_add_left _ _ |> ih.trans)
    · have hc : Constant (restrictRows f (observe a)) := by
        have hh : masked d a = zero ∨ masked d a = d := by simpa only [isMaskedConstant,Bool.or_eq_true,beq_iff_eq] using h
        rcases hh with hz | ho
        · exact ⟨false,masked_zero dom hz⟩
        · exact ⟨true,masked_one dom ho⟩
      simpa [cost,hc,Nat.add_comm] using Nat.succ_le_succ ih

def poolCut (u : Bool) (d : Sig) (L k p : Nat) (pool ws : List Sig) :=
  decide (k+p < L+ws.countP (isMaskedConstant d)) && ws.all (availableB u d pool)

theorem poolCut_sound {u raw T d L} (slice : Slice u raw T d L) (cs : List Choice)
    {pool ws cap} (built : makePool u d raw cs = some pool)
    (nd : ws.Nodup) (cut : poolCut u d L cap cs.length pool ws = true) :
    Impossible u T cap ws.toFinset := by
  intro k hk h
  obtain ⟨f,roots,dom,base,nc,lo⟩ := slice
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) base cs built
  simp only [poolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
  obtain ⟨ineq,all⟩ := cut
  have coveredS : supply u bank ((ws.map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact availableB_sound dom hs (List.all_eq_true.mp all a ha)
  have b := projected_bound f (list_run h ws nd rfl) nc hr coveredS lo
  have massLo := count_constants dom ws
  have hu := ineq
  simp only [Nat.zero_add] at b
  omega



abbrev Move := Sig × Sig × Row
def shifted (d r : Row) : Row :=
  if h : r.val < 512-d.val then ⟨d.val+r.val,by omega⟩ else ⟨r.val-(512-d.val),by omega⟩
def backwards (d : Row) : Row := Fin.ofNat 512 (512-d.val)
def rowMove (m : Move) (r : Row) : Row :=
  if bit r m.1 then shifted m.2.2 r else if bit r m.2.1 then shifted (backwards m.2.2) r else r
def mux (m a b : Sig) := (m &&& a) ||| (~~~m &&& b)
def wordMove (m : Move) (a : Sig) :=
  mux m.1 (a.rotateRight m.2.2.val) (mux m.2.1 (a.rotateRight (backwards m.2.2).val) a)

theorem bit_shift (d r : Row) (a : Sig) : bit r (a.rotateRight d.val) = bit (shifted d r) a := by
  unfold bit
  rw [BitVec.getLsbD_rotateRight_of_lt d.isLt]
  by_cases h : r.val < 512-d.val <;> simp [shifted,h,r.isLt]

theorem bool_mux (p x y : Bool) : (p && x || !p && y) = (if p then x else y) := by cases p <;> simp

theorem bit_mux (r : Row) (m a b : Sig) :
    bit r (mux m a b) = if bit r m then bit r a else bit r b := by
  simp only [bit,mux,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,r.isLt,
    decide_true,Bool.true_and]
  exact bool_mux _ _ _

theorem bit_move (r : Row) (m : Move) (a : Sig) : bit r (wordMove m a) = bit (rowMove m r) a := by
  simp only [wordMove,bit_mux,bit_shift,rowMove]
  cases bit r m.1 <;> cases bit r m.2.1 <;> rfl

def movedRow (ms : List Move) (r : Row) := ms.foldl (fun j m => rowMove m j) r
def movedWord (ms : List Move) (a : Sig) := ms.foldr wordMove a
theorem bit_moved (ms : List Move) (a : Sig) (r : Row) :
    bit r (movedWord ms a) = bit (movedRow ms r) a := by
  induction ms generalizing r with
  | nil => rfl
  | cons m ms ih => exact (bit_move r m _).trans (ih _)
theorem moved_eq_rename (ms : List Move) (a : Sig) : movedWord ms a = rename (movedRow ms) a := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact (bit_moved ms a ⟨j,hj⟩).trans (bit_rename _ _ ⟨j,hj⟩).symm

def freeWord (roots : List Sig) (w : Sig) := w==zero || w==one || roots.contains w
theorem freeWord_ok {u roots w} (ok : freeWord roots w = true) :
    Available u (roots.map observe) (observe w) := by
  simp only [freeWord,Bool.or_eq_true,beq_iff_eq,List.contains_eq_mem,decide_eq_true_eq] at ok
  rcases ok with (rfl | rfl) | hm
  · exact Or.inr (Or.inl ⟨false,funext bit_zero⟩)
  · exact Or.inr (Or.inl ⟨true,funext bit_one⟩)
  · exact Or.inl (List.mem_map_of_mem hm)

def checkMap (ms : List Move) (raw : List Sig) (T : Sig) (base : List Sig) (G : Sig) :=
  movedWord ms T == G && raw.all (fun a => freeWord base (movedWord ms a))

theorem map_correct {u ms raw T base G} (ok : checkMap ms raw T base G = true) :
    rename (movedRow ms) T = G ∧
    ∀ a ∈ raw, Available u (base.map observe) (observe (rename (movedRow ms) a)) := by
  simp only [checkMap,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,moved_eq_rename] at ok
  exact ⟨ok.1,fun a ha => freeWord_ok (ok.2 a ha)⟩

theorem lower_map {u ms raw T base G L} (ok : checkMap ms raw T base G = true)
    (pT : proper T) (nT : plainWord T=true) (nR : raw.all plainWord=true) (pG : proper G)
    (hL : Lower u base G L) : Lower u raw T L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  simpa using lower_slice pT nT nR pG (movedRow ms) eq supp ∅ (by simp) (by simp) L hL

theorem slice_correct {u ms raw T base G L d} (ok : checkMap ms raw T base G = true)
    (all : movedWord ms d = one) (properG : proper G) (hL : Lower u base G L) :
    Slice u raw T d L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  have obs : restrictRows (movedRow ms) (observe T) = observe G :=
    (observe_rename _ _).symm.trans (congrArg observe eq)
  refine ⟨movedRow ms,base,?_,?_,?_,?_⟩
  · intro r
    rw [←bit_moved,all,bit_one]
  · intro a ha
    rw [←observe_rename]
    exact supp a ha
  · rw [obs]
    exact observe_proper properG
  · rw [obs]
    exact hL

def witnessB (T : Sig) (roots : List Sig) (a : Sig) (rs : Row × Row) :=
  (bit rs.1 T != bit rs.2 T) &&
  roots.all (fun w => w == a || bit rs.1 w == bit rs.2 w)
theorem witnessB_sound {T roots a rs} (ok : witnessB T roots a rs = true) : Essential T roots a := by
  simp only [witnessB,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  exact ⟨rs.1,rs.2,ok.1,fun w hw hne => (ok.2 w hw).resolve_left hne⟩

def checkEssential (T : Sig) (raw : List Sig) (xs : List (Sig × Row × Row)) :=
  plainWord T && raw.all plainWord && xs.all (fun a => witnessB T raw a.1 a.2)
theorem essential_ok {T raw xs} (ok : checkEssential T raw xs = true) :
    ∀ a ∈ (xs.map Prod.fst).toFinset, Essential T raw a := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  intro a ha
  obtain ⟨⟨a,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact witnessB_sound (List.all_eq_true.mp ok.2 _ hm)

theorem essential_plain {T raw xs} (ok : checkEssential T raw xs = true) :
    plainWord T=true ∧ raw.all plainWord=true := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  exact ok.1
theorem lower_count {u raw T} (properT : proper T) (xs : List (Sig × Row × Row))
    (ok : checkEssential T raw xs = true) :
    Lower u raw T ((xs.map Prod.fst).toFinset.card-1) := by
  intro p bank hr hit
  obtain ⟨k,S,hk,run,sub⟩ := reach_live properT (essential_plain ok).1 (essential_plain ok).2 hr hit
  have le : (xs.map Prod.fst).toFinset.card ≤ S.card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨r,s,hd,iso⟩ := essential_ok ok a ha
    exact raw_required run raw a sub r s hd iso
  have bound := live_size run
  omega

def checkLift (ms : List Move) (T : Sig) (raw : List Sig) (base : List Sig) (G : Sig)
    (xs : List (Sig × Row × Row)) :=
  checkMap ms raw T base G && checkEssential T raw xs &&
    xs.all (fun a => movedWord ms a.1 == zero || movedWord ms a.1 == one)

theorem lift_ok {u ms T raw base G xs L} (ok : checkLift ms T raw base G xs = true)
    (properT : proper T) (properG : proper G) (low : Lower u base G L) :
    Lower u raw T (L+(xs.map Prod.fst).toFinset.card) := by
  simp only [checkLift,Bool.and_eq_true] at ok
  obtain ⟨eq,supp⟩ := map_correct ok.1.1
  apply lower_slice properT (essential_plain ok.1.2).1 (essential_plain ok.1.2).2 properG _ eq supp _ (essential_ok ok.1.2) _ L low
  intro a ha
  obtain ⟨⟨v,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have hh := List.all_eq_true.mp ok.2 _ hm
  simp only [Bool.or_eq_true,beq_iff_eq,moved_eq_rename] at hh
  rcases hh with h | h
  · rw [h]
    exact ⟨false,funext bit_zero⟩
  · rw [h]
    exact ⟨true,funext bit_one⟩



def selected (m : Nat) : List (Nat × Sig) :=
  (List.range 9).filterMap fun i => if m.testBit i then some (i,inputs.getD i zero) else none
def vars (m : Nat) := (selected m).map Prod.snd
def typeWord (t : Nat) : Sig := bin (t/81) (inputs.getD (t/9 % 9) zero) (inputs.getD (t % 9) zero)
def varsX (m : Nat) : List Sig := if m<512 then vars m else vars m ++ [typeWord (m/512-1)]
def vertex (m j : Nat) := if m.testBit j then inputs.getD j zero else zero
def graphGoal (m : Nat) : Sig :=
  let x := vertex m
  (x 0 &&& x 2) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6) ||| (x 5 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 3 &&& x 7) ||| (x 4 &&& x 7) ||| (x 5 &&& x 7)
def cube0 : Nat → Nat
  | 0 => 0xff
  | 1 => 0x55
  | 2 => 0x33
  | 3 => 0x11
  | 4 => 0xf
  | 5 => 0x5
  | 6 => 0x3
  | _ => 0x1
def cube3 : Nat → Nat
  | 0 => 0x101010101010101
  | 1 => 0x1000100010001
  | 2 => 0x10100000101
  | 3 => 0x100000001
  | 4 => 0x1010101
  | 5 => 0x10001
  | 6 => 0x101
  | _ => 0x1
def cube6 : Nat → Nat
  | 0 => (natLimbs [0x1000000000000,0x10000000000000001,65536,4294967296,0x1000000000000,0x10000000000000001])
  | 1 => (natLimbs [0x10000000000000000,65536,0,0x1000000000000,1])
  | 2 => (natLimbs [1,65536,0,0,0x10000000000000001])
  | 3 => (natLimbs [65536,0,0,1])
  | 4 => (natLimbs [4294967296,0x1000000000000,0x10000000000000001])
  | 5 => (natLimbs [0x1000000000000,1])
  | 6 => 0x10000000000000001
  | _ => 0x1
def subcube (z o : Nat) : Sig :=
  let fixed := z ||| o
  if z &&& o != 0 then zero else
    BitVec.ofNat 512 ((cube0 (fixed &&& 7)*cube3 ((fixed >>> 3) &&& 7)*cube6 ((fixed >>> 6) &&& 7)) <<< o)
def fixRows (z o : Nat) : List Move :=
  (List.range 9).filterMap fun j =>
    let x := inputs.getD j zero
    let step := Fin.ofNat 512 (1 <<< j)
    if z.testBit j then some (zero,x,step)
    else if o.testBit j then some (~~~x,zero,step) else none
def swapRows (v : Nat) : Move :=
  let i := v &&& 15
  let j := v >>> 4
  let a := inputs.getD i zero
  let b := inputs.getD j zero
  let d := (1 <<< j)-(1 <<< i)
  (a &&& ~~~b,b &&& ~~~a,Fin.ofNat 512 d)

def supportPairs (t : Nat) (mask : Nat) : List (Sig × Row × Row) :=
  (selected mask).map fun (i,a) =>
    let r := if t/81==2 && i==t/9 % 9 then 1 <<< (t % 9) else if t/81==2 && i==t % 9 then 1 <<< (t/9 % 9) else 0
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))

def graphPairs (m hints : Nat) : List (Sig × Row × Row) :=
  (selected m).map fun (i,a) =>
    let r := 1 <<< ((hints >>> (4*i)) &&& 15)
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))

def properB (T : Sig) := T != zero && T != one
theorem proper_of (T : Sig) (h : properB T = true) : proper T := by
  simpa only [properB,proper,Bool.and_eq_true,bne_iff_ne] using h
abbrev ColumnInfo := Nat × Nat × Nat × Nat × Nat
def colFree (m z o : Nat) := m ^^^ (m &&& (z ||| o))
def chartGoal (m : Nat) : Sig := graphGoal m
def rawMask (m : Nat) (c : ColumnInfo) : Nat := m % 512+512*(c.1/512)
def colCheck (m : Nat) (c : ColumnInfo) (prior : Nat → Nat) : Bool :=
  let (z,o,q,s,L) := c
  let ms := fixRows z o
  let raw := rawMask m c
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs (z/512+80) s
  let count := (xs.map Prod.fst).toFinset.card
  properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G &&
    (movedWord ms (subcube z o)==one) &&
    (if q=0 then checkEssential G (varsX free) xs && decide (L ≤ count-1)
     else properB (graphGoal q) &&
       checkLift (fixRows (colFree free q 0) 0) G (varsX free) (varsX q) (graphGoal q) xs &&
       decide (L ≤ prior q+count))

theorem col_sound {u} {m : Nat} (c : ColumnInfo) (prior : Nat → Nat)
    (valid : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (ok : colCheck m c prior = true) : Slice u (varsX (rawMask m c)) (chartGoal m) (subcube c.1 c.2.1) c.2.2.2.2 := by
  revert ok
  obtain ⟨z,o,q,s,L⟩ := c
  intro ok
  let ms := fixRows z o
  let raw := rawMask m (z,o,q,s,L)
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs (z/512+80) s
  change (((properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G) &&
    (movedWord ms (subcube z o)==one)) && _) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  apply slice_correct ok.1.1.2 ok.1.2 (proper_of _ ok.1.1.1)
  intro p bank hr ha
  have hh := ok.2
  by_cases hq : q=0
  · simp only [colCheck,hq,if_true,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lower_count (proper_of _ ok.1.1.1) xs hh.1 p bank hr ha)
  · simp only [colCheck,hq,if_false,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lift_ok hh.1.2 (proper_of _ ok.1.1.1) (proper_of _ hh.1.1) (valid q) p bank hr ha)

def carryOK (old rep : Nat) (swaps : List Nat) :=
  (properB (graphGoal old) && plainWord (graphGoal old) && (varsX old).all plainWord) && properB (graphGoal rep) &&
    checkMap (swaps.map swapRows) (varsX old) (graphGoal old) (varsX rep) (graphGoal rep)
theorem carry_of {u old rep L swaps} (ok : carryOK old rep swaps = true)
    (h : Lower u (varsX rep) (graphGoal rep) L) : Lower u (varsX old) (graphGoal old) L := by
  simp only [carryOK,Bool.and_eq_true] at ok
  exact lower_map ok.2 (proper_of _ ok.1.1.1.1) ok.1.1.1.2 ok.1.1.2 (proper_of _ ok.1.2) h

def boundsBefore (entries : List (Nat × Nat)) (q : Nat) :=
  ((entries.find? (fun a => a.1 == q)).map Prod.snd).getD 0
theorem before_sound {u} (entries : List (Nat × Nat))
    (sound : ∀ e ∈ entries, Lower u (varsX e.1) (graphGoal e.1) e.2) (q : Nat) :
    Lower u (varsX q) (graphGoal q) (boundsBefore entries q) := by
  unfold boundsBefore
  cases h : entries.find? (fun a => a.1 == q) with
  | none => exact fun _ _ _ _ => Nat.zero_le _
  | some e =>
    have he := List.mem_of_find?_eq_some h
    have hit : (fun a : Nat × Nat => a.1 == q) e = true := List.find?_some (p:=fun a : Nat × Nat => a.1 == q) (a:=e) h
    have eq : e.1=q := beq_iff_eq.mp hit
    simpa only [Option.map_some,Option.getD_some,eq] using sound e he


abbrev BoundPool := Sig × Nat × Nat × List Sig
def BoundPool.domain (c : BoundPool) : Sig := c.1
def BoundPool.bound (c : BoundPool) : Nat := c.2.1
def BoundPool.paid (c : BoundPool) : Nat := c.2.2.1
def BoundPool.wires (c : BoundPool) : List Sig := c.2.2.2

def ValidPool (u : Bool) (raw : List Sig) (T : Sig) (c : BoundPool) :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),
    (∀ r, bit (f r) c.domain = true) ∧ ¬Constant (restrictRows f (observe T)) ∧
    (∀ q ws, Reach u (roots.map observe) q ws → Available u ws (restrictRows f (observe T)) → c.bound ≤ q) ∧
    Reach u (roots.map observe) c.paid bank ∧ poolSupply u f bank c.wires ∧ True

theorem build_valid {u raw T d lb} (h : Slice u raw T d lb) (cs : List Choice) {ws}
    (build : makePool u d raw cs = some ws) : ValidPool u raw T ⟨d,lb,cs.length,ws⟩ := by
  obtain ⟨f,roots,dom,sup,nc,prior⟩ := h
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) sup cs build
  exact ⟨f,roots,bank,dom,nc,prior,by simpa [BoundPool.paid] using hr,hs,trivial⟩

theorem valid_exclude {u raw T c} (valid : ValidPool u raw T c) (k : Nat) (rest : List Sig)
    (choice : Choice) (paid : Bool)
    (known : ∀ a ∈ rest, availableB u c.domain c.wires a = true)
    (buy : if paid then choiceOK u c.domain c.wires choice = true
       else availableB u c.domain c.wires (choiceVal choice) = true)
    (bound : k+c.paid+paid.toNat <
      c.bound+(choiceVal choice :: rest).countP (isMaskedConstant c.domain))
    (nd : (choiceVal choice :: rest).Nodup) :
    Impossible u T k (choiceVal choice :: rest).toFinset := by
  intro t ht run
  obtain ⟨f,roots,bank,dom,nc,lo,hp,hs,_⟩ := valid
  let ws := choiceVal choice::rest
  have done (n : Nat) (out : List (Wire Row)) (reach : Reach u (roots.map observe) n out)
      (zs : poolSupply u f out (choiceVal choice::rest)) (le : n = c.paid+paid.toNat) : False := by
    have covered : supply u out ((ws.map observe).map (restrictRows f)) := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact zs _ ha
    have b := projected_bound f (list_run run ws nd rfl) nc reach covered lo
    have cm := count_constants dom ws
    change k+c.paid+paid.toNat < c.bound+ws.countP (isMaskedConstant c.domain) at bound
    omega
  cases paid with
  | false =>
    apply done _ _ hp _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact availableB_sound dom hs buy
    · exact availableB_sound dom hs (known _ hm)
  | true =>
    obtain ⟨out,hr,hc⟩ := pay_choice dom hp hs choice buy
    apply done _ _ hr _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact hc _ (by simp)
    · have point : ∀ v ∈ c.wires, Available u out (restrictRows f (observe v)) :=
        fun v hu => hc v (List.mem_cons_of_mem _ hu)
      exact availableB_sound dom point (known _ hm)

def scalarPoolCut (u : Bool) (c : BoundPool) (k : Nat) (rest : List Sig) (op : Choice) :=
  let z := choiceVal op
  let extra := !(availableB u c.domain c.wires z)
  ((k+c.paid+extra.toNat < c.bound+(z::rest).countP (isMaskedConstant c.domain)) &&
    rest.all (availableB u c.domain c.wires)) && (!extra || choiceOK u c.domain c.wires op)

theorem scalarPoolCut_sound {u raw T c} (valid : ValidPool u raw T c) {k rest op}
    (nd : (choiceVal op::rest).Nodup) (cut : scalarPoolCut u c k rest op = true) :
    Impossible u T k (choiceVal op::rest).toFinset := by
  let extra := !(availableB u c.domain c.wires (choiceVal op))
  apply valid_exclude valid k rest op extra _ _ _ nd
  · simp only [scalarPoolCut,Bool.and_eq_true,List.all_eq_true] at cut
    exact cut.1.2
  · simp only [scalarPoolCut,Bool.and_eq_true,Bool.or_eq_true] at cut
    cases he : availableB u c.domain c.wires (choiceVal op) <;> simp_all [extra]
  · simp only [scalarPoolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
    exact cut.1.1

def materialize (u : Bool) (raw : List Sig) (cs : List Choice) (d : Sig) (lb : Nat) : Option BoundPool :=
  (makePool u d raw cs).map (fun pool => ⟨d,lb,cs.length,pool⟩)
theorem materialize_sound {u raw T d L cs c} (slice : Slice u raw T d L)
    (h : materialize u raw cs d L = some c) : ValidPool u raw T c := by
  unfold materialize at h
  cases he : makePool u d raw cs with
  | none => simp [he] at h
  | some pool =>
    simp only [he,Option.map_some,Option.some.injEq] at h
    subst c
    exact build_valid slice cs he


abbrev Bits := BitVec 152
abbrev Signals := Bits × Bits
abbrev Decor := Sig × Signals

def ofRows {n : Nat} (r : Fin n → Row) (v : Sig) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => bit (r i) v))).cast List.length_ofFn
theorem ofRows_bit {n : Nat} (r : Fin n → Row) (v : Sig) (i : Fin n) :
    (ofRows r v).getLsbD i.val = bit (r i) v := by
  simp only [ofRows,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
def pairSig (r s : Fin 152 → Row) (a : Sig) : Signals := (ofRows r a,ofRows s a)
def properPairs (T : Sig) (r s : Fin 152 → Row) :=
  ∀ i, bit (r i) T = true ∧ bit (s i) T = false
theorem pair_sep {T r s} (h : properPairs T r s) : Sep T 152 r s (pairSig r s) := by
  exact ⟨h,fun a i => ⟨ofRows_bit _ _ _,ofRows_bit _ _ _⟩⟩
def faithful (r s : Fin 152 → Row) (x : Decor) := x.2 = pairSig r s x.1
def bv {n : Nat} (d : Nat) (a b : BitVec n) : BitVec n :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def dbin (d : Nat) (x y : Decor) : Decor := (bin d x.1 y.1,bv d x.2.1 y.2.1,bv d x.2.2 y.2.2)

theorem ofRows_bin {n : Nat} (r : Fin n → Row) (d : Nat) (a b : Sig) :
    ofRows r (bin d a b) = bv d (ofRows r a) (ofRows r b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := ofRows_bit r (bin d a b) ⟨j,hj⟩
  rw [bit_bin,←ofRows_bit r a ⟨j,hj⟩,←ofRows_bit r b ⟨j,hj⟩] at h
  rw [h]
  unfold bv
  split_ifs <;> simp [hj]
theorem faithful_bin {r s x y} (d) (hx : faithful r s x) (hy : faithful r s y) :
    faithful r s (dbin d x y) := by
  change x.2 = _ at hx
  change y.2 = _ at hy
  simp only [faithful,dbin,pairSig,ofRows_bin,hx,hy]

def defaultDecor : Decor := (zero,0,0)
theorem faithful_default (r s) : faithful r s defaultDecor := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · change (0 : Bits).getLsbD j = (ofRows r zero).getLsbD j
    rw [show (ofRows r zero).getLsbD j = bit (r ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
  · change (0 : Bits).getLsbD j = (ofRows s zero).getLsbD j
    rw [show (ofRows s zero).getLsbD j = bit (s ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
theorem faithful_get {r s ws} (all : ∀ v ∈ ws, faithful r s v) (i : Nat) :
    faithful r s (List.getD ws i defaultDecor) := by
  simp only [List.getD_eq_getElem?_getD]
  cases e : ws[i]? with
  | none => exact faithful_default _ _
  | some v => exact all _ (List.mem_of_getElem? e)
def decodeBank (n : Nat) (bits : Nat) (ws : List Decor) : List Decor :=
  match n with
  | 0 => ws
  | k+1 =>
    let a := ws.getD (bits &&& 15) defaultDecor
    let b := ws.getD ((bits >>> 4) &&& 15) defaultDecor
    decodeBank k (bits >>> 10) (ws++[dbin ((bits >>> 8) &&& 3) a b])
theorem decode_faithful (n bits) (ws) (r s) (base : ∀ v ∈ ws, faithful r s v) :
    ∀ v ∈ decodeBank n bits ws, faithful r s v := by
  induction n generalizing ws bits with
  | zero => exact base
  | succ n ih =>
    apply ih
    intro v hv
    rcases List.mem_append.mp hv with hw | hz
    · exact base _ hw
    · obtain rfl := List.mem_singleton.mp hz
      exact faithful_bin _ (faithful_get base _) (faithful_get base _)

def asRow (cols : Nat → Bits) (i : Fin 152) : Row :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 9 => (cols j.val).getLsbD i.val))).toFin.cast
    (by simp [List.length_ofFn])
theorem coordinate0 : ∀ r : Row, bit r (inputs.getD 0 zero) = r.val.testBit 0 := by decide +kernel
theorem coordinate1 : ∀ r : Row, bit r (inputs.getD 1 zero) = r.val.testBit 1 := by decide +kernel
theorem coordinate2 : ∀ r : Row, bit r (inputs.getD 2 zero) = r.val.testBit 2 := by decide +kernel
theorem coordinate3 : ∀ r : Row, bit r (inputs.getD 3 zero) = r.val.testBit 3 := by decide +kernel
theorem coordinate4 : ∀ r : Row, bit r (inputs.getD 4 zero) = r.val.testBit 4 := by decide +kernel
theorem coordinate5 : ∀ r : Row, bit r (inputs.getD 5 zero) = r.val.testBit 5 := by decide +kernel
theorem coordinate6 : ∀ r : Row, bit r (inputs.getD 6 zero) = r.val.testBit 6 := by decide +kernel
theorem coordinate7 : ∀ r : Row, bit r (inputs.getD 7 zero) = r.val.testBit 7 := by decide +kernel
theorem coordinate8 : ∀ r : Row, bit r (inputs.getD 8 zero) = r.val.testBit 8 := by decide +kernel
theorem input_coords : ∀ (j : Fin 9) (r : Row),
    bit r (inputs.getD j.val zero) = r.val.testBit j.val := by
  intro j r
  fin_cases j
  · exact coordinate0 r
  · exact coordinate1 r
  · exact coordinate2 r
  · exact coordinate3 r
  · exact coordinate4 r
  · exact coordinate5 r
  · exact coordinate6 r
  · exact coordinate7 r
  · exact coordinate8 r
theorem asRow_bit (cols : Nat → Bits) (i : Fin 152) (j : Fin 9) :
    bit (asRow cols i) (inputs.getD j.val zero) = (cols j.val).getLsbD i.val := by
  rw [input_coords]
  change (BitVec.ofBoolListLE (List.ofFn (fun h : Fin 9 => (cols h.val).getLsbD i.val))).getLsbD j.val = _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [j.isLt]
def rawDecor (m : Nat) (p q : Nat → Bits) : List Decor :=
  (selected m).map (fun (j,a) => (a,p j,q j))
theorem selected_entry {m j a} (h : (j,a) ∈ selected m) :
    j<9 ∧ a=inputs.getD j zero := by
  obtain ⟨v,hv,hh⟩ := List.mem_filterMap.mp h
  simp only [List.mem_range] at hv
  split at hh
  next =>
    cases hh
    exact ⟨hv,rfl⟩
  next => contradiction
theorem raw_faithful (m) (p q : Nat → Bits) :
    ∀ a ∈ rawDecor m p q, faithful (asRow p) (asRow q) a := by
  intro a ha
  obtain ⟨⟨j,v⟩,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj,rfl⟩ := selected_entry hv
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · exact (asRow_bit p ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm
  · exact (asRow_bit q ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm

def liftGoal (m : Nat) (v : Nat → Bits) : Bits :=
  let x := fun j => if m.testBit j then v j else 0
  (x 0 &&& x 2) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6) ||| (x 5 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 3 &&& x 7) ||| (x 4 &&& x 7) ||| (x 5 &&& x 7)
theorem bit_vertex (m : Nat) (v : Nat → Bits) (i : Fin 152) (j : Fin 9) :
    bit (asRow v i) (vertex m j.val) =
    ((if m.testBit j.val then v j.val else 0) : Bits).getLsbD i.val := by
  by_cases hh : m.testBit j.val = true
  · simpa [vertex,hh] using asRow_bit v i j
  · simp [vertex,hh,bit_zero]
theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 152) :
    bit (asRow v i) (graphGoal m) = (liftGoal m v).getLsbD i.val := by
  have pos (j : Nat) (hj : j<9) : (vertex m j).getLsbD (asRow v i).val = ((if m.testBit j then v j else 0) : Bits).getLsbD i.val := bit_vertex m v i ⟨j,hj⟩
  simp only [bit,graphGoal,liftGoal,BitVec.getLsbD_and,BitVec.getLsbD_or]
  simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide),pos 6 (by decide),pos 7 (by decide),pos 8 (by decide)]
abbrev Cov := Bits × Bits × Bits

def addCov (z : Bits) (c : Cov) : Cov :=
  (z ||| c.1, (z &&& ~~~c.1) ||| (c.2.1 &&& ~~~z),
   (z &&& c.2.1) ||| (c.2.2 &&& ~~~z))

def coverage (d : Bool) (v : List Decor) : Cov :=
  v.foldr (fun a c => addCov (column d a.2) c) (0,0,0)

def takeOne (c : Cov) (a : Bits) : Bits := c.1 &&& ~~~(c.2.1 &&& a)
def takeTwo (c : Cov) (a b : Bits) : Bits :=
  c.1 &&& ~~~((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b)))

private theorem cov_one (c : Cov) (a : Bits) : takeOne (addCov a c) a=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeOne,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases c.1.getLsbD i <;> cases c.2.1.getLsbD i <;> rfl

private theorem cov_two (c : Cov) (a b : Bits) : takeTwo (addCov a (addCov b c)) a b=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeTwo,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
    cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem add_swap (c : Cov) (a b : Bits) : addCov a (addCov b c)=addCov b (addCov a c) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [addCov,BitVec.getLsbD_or]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  · apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp only [addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and] <;>
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
      cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem cov_perm (d : Bool) {l r : List Decor} (h : l.Perm r) : coverage d l=coverage d r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (column d a.2)) ih
  | swap a b t => exact add_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2



theorem cov_word (d : Bool) (v : List Decor) {r s} (good : ∀ a ∈ v, faithful r s a) :
    (coverage d v).1 = covered d (pairSig r s) (v.map Prod.fst) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change (column d a.2 ||| (coverage d v).1) = column d (pairSig r s a.1) ||| _
    rw [show a.2=pairSig r s a.1 from good _ (by simp),ih (fun a ha => good a (by simp [ha]))]

def delOne (ws : List Decor) (a : Decor) (keep : Bool) :=
  if keep then ws else ws.erase a
def delTwo (ws : List Decor) (a b : Decor) (ka kb : Bool) :=
  delOne (delOne ws a ka) b kb

theorem delOne_perm {ws : List Decor} (a : Decor) (ha : a ∈ ws) :
    ws.Perm (a::ws.erase a) := List.perm_cons_erase ha

theorem cover_one {ws : List Decor} (d : Bool) (a : Decor) (ha : a ∈ ws) (keep : Bool) :
    (coverage d (delOne ws a keep)).1 =
      (if keep then (coverage d ws).1 else takeOne (coverage d ws) (column d a.2)) := by
  cases keep
  · change (coverage d (ws.erase a)).1 = takeOne (coverage d ws) _
    rw [cov_perm d (delOne_perm a ha)]
    exact (cov_one _ _).symm
  · rfl
theorem delTwo_perm {ws : List Decor} (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (hne : a≠b) :
    ws.Perm (a::b::(ws.erase a).erase b) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm hne)).mpr hb
  exact (delOne_perm a ha).trans (List.Perm.cons _ (delOne_perm b hm))

theorem cover_two {ws : List Decor} (d : Bool) (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a ≠ b) (ka kb : Bool) :
    (coverage d (delTwo ws a b ka kb)).1 =
      (if ka then (if kb then (coverage d ws).1 else takeOne (coverage d ws) (column d b.2))
       else if kb then takeOne (coverage d ws) (column d a.2)
       else takeTwo (coverage d ws) (column d a.2) (column d b.2)) := by
  cases ka <;> cases kb
  · change (coverage d ((ws.erase a).erase b)).1 = takeTwo (coverage d ws) _ _
    rw [cov_perm d (delTwo_perm a b ha hb ne)]
    exact (cov_two _ _ _).symm
  · exact cover_one d a ha false
  · exact cover_one d b hb false
  · rfl

def sameWords (a b : List Sig) := (a.all (fun x => b.contains x)) && (b.all (fun x => a.contains x))
theorem sameWords_sound {xs ys} (h : sameWords xs ys = true) : xs.toFinset=ys.toFinset := by
  simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq] at h
  ext a
  simp only [List.mem_toFinset]
  exact ⟨h.1 a,h.2 a⟩


def keyWord (v : Sig) :=
  let n := v.toNat % 2305843009213693921
  (n*(n+971)) % 2305843009213693921
def keySet (xs : List Sig) := xs.foldl (fun v x => v+keyWord x) 0

def closeChild (u : Bool) (pools : List BoundPool) (links : Nat → List (List Sig)) (k : Nat)
    (rest : List Sig) (op : Choice) :=
  let ws := choiceVal op::rest
  (links (keySet ws)).any (sameWords ws) || pools.any (fun p => scalarPoolCut u p k rest op)

theorem closeChild_sound {u raw T pools links k rest op}
    (pValid : ∀ p ∈ pools, ValidPool u raw T p)
    (lValid : ∀ tag xs, xs ∈ links tag → Impossible u T k (List.toFinset xs))
    (nd : (choiceVal op :: rest).Nodup)
    (h : closeChild u pools links k rest op = true) :
    Impossible u T k (choiceVal op :: rest).toFinset := by
  simp only [closeChild,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ⟨xs,hx,ok⟩ | ⟨p,hp,ok⟩
  · rw [sameWords_sound ok]
    exact lValid _ _ hx
  · exact scalarPoolCut_sound (pValid _ hp) nd ok

abbrev CovPair := Cov × Bool
def preCov (u : Bool) (ws : List Decor) : CovPair := (coverage (!u) ws,u)
def restCov (v : Cov) (a b : Bits) (ka kb : Bool) :=
  if ka then (if kb then v.1 else takeOne v b) else if kb then takeOne v a else takeTwo v a b

theorem delOne_sub (ws : List Decor) (a : Decor) (k : Bool) : (delOne ws a k).Sublist ws := by
  cases k
  · exact List.erase_sublist
  · exact List.Sublist.refl _
theorem keep_sub (ws : List Decor) (a b : Decor) (ka kb : Bool) :
    (delTwo ws a b ka kb).Sublist ws := (delOne_sub _ _ _).trans (delOne_sub _ _ _)
theorem len_keep (ws : List Decor) (a b : Decor) (ka kb : Bool) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a≠b) :
    (delTwo ws a b ka kb).length =
      ws.length - (if ka then 0 else 1) - (if kb then 0 else 1) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  cases ka <;> cases kb <;> simp [delTwo,delOne,List.length_erase_of_mem ha,List.length_erase_of_mem hb,List.length_erase_of_mem hm]

def movedChoice (op : Nat) (a b : Decor) : Choice := (op,a.1,b.1)

abbrev NodeContext := Nat × Nat × List Decor × CovPair × List BoundPool × (Nat → List (List Sig))
def evalMove (c : NodeContext) (op : Nat) (a b z : Decor) (ka kb : Bool) :=
  let (cap,n,ws,cov,pools,links) := c
  let len := 1+(n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len>cap then true else
    let d := !cov.2
    let rs := restCov cov.1 (column d a.2) (column d b.2) ka kb
    if (rs ||| column d z.2) != BitVec.allOnes 152 then true else
    if !properB z.1 || ws.any (fun v => v.1==z.1) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      closeChild cov.2 pools links (cap-1) rest (movedChoice op a b)

def moveFront (ws : List Decor) (op : Nat) (a b : Decor) (ka kb : Bool) :=
  (dbin op a b).1 :: (delTwo ws a b ka kb).map Prod.fst
theorem evalMove_sound {u raw T r s ws pools links cap a b op ka kb}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a≠b) (hcap : 0<cap)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (pro : proper (dbin op a b).1) (fresh : (dbin op a b).1 ∉ ws.map Prod.fst)
    (test : evalMove (cap,ws.length,ws,preCov u ws,pools,links) op a b (dbin op a b) ka kb = true) :
    Impossible u T (cap-1) (moveFront ws op a b ka kb).toFinset := by
  let z := dbin op a b
  let rest := delTwo ws a b ka kb
  let child := z.1 :: rest.map Prod.fst
  have sub : rest.Sublist ws := keep_sub _ _ _ _ _
  have ndc : child.Nodup := List.nodup_cons.mpr ⟨fun hm => fresh ((sub.map _).subset hm),
    nd.sublist (sub.map _)⟩
  have fr : ws.any (fun v => v.1==z.1) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨x,hx,he⟩ := List.any_eq_true.mp hh
    exact fresh (beq_iff_eq.mp he ▸ List.mem_map_of_mem hx)
  have pp : properB z.1 = true := by simpa [properB,proper] using pro
  have leq : 1+(ws.length-(if ka then 0 else 1)-(if kb then 0 else 1)) = child.length := by
    change _ = (z.1::rest.map Prod.fst).length
    rw [List.length_cons,List.length_map,len_keep _ _ _ _ _ ha hb ne,Nat.add_comm 1]
  intro k hk h
  have hsz := live_size h
  change child.toFinset.card ≤ k+1 at hsz
  rw [List.toFinset_card_of_nodup ndc] at hsz
  have len : child.length ≤ cap := by omega
  unfold evalMove at test
  change (if 1+(ws.length-_ - _) > cap then true else _) = true at test
  rw [leq,if_neg (by omega)] at test
  have sep := cover_required h (pair_sep pairs)
  let d := !u
  have g : (coverage d rest).1 = covered d (pairSig r s) (rest.map Prod.fst) :=
    cov_word _ _ (fun v hv => faith _ (sub.subset hv))
  have rz : (coverage d rest).1 = restCov (coverage d ws) (column d a.2) (column d b.2) ka kb :=
    cover_two d a b ha hb ne ka kb
  have hf := faithful_bin op (faith _ ha) (faith _ hb)
  change column d (pairSig r s z.1) ||| covered d (pairSig r s) (rest.map Prod.fst) = _ at sep
  change z.2 = pairSig r s z.1 at hf
  rw [←hf,←g,rz,BitVec.or_comm] at sep
  have be : ((restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 152) = false := by
    simpa using sep
  change (if (restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 152 then true else if !properB z.1 || ws.any (fun v => v.1==z.1) then true else _) = true at test
  rw [be,pp,fr] at test
  exact closeChild_sound (op:=movedChoice op a b) (rest:=rest.map Prod.fst) pv lv ndc test k hk h

def testPair (ctx : NodeContext) (a b : Decor) (op : Nat) :=
  let z := dbin op a b
  let attempt := evalMove ctx op a b z
  attempt false false && attempt true false && attempt false true && attempt true true
def opsOf (u : Bool) : List Nat := if u then [0,1,2,3] else [0,1]
theorem opsOf_mem {u d} (h : allowed u d) : d ∈ opsOf u := by
  rcases allowed_four h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases u <;> simp [opsOf]
  · cases u <;> simp [opsOf]
  · simp [opsOf]
  · simp [opsOf]
def testRow (ctx : NodeContext) (a : Decor) (bs : List Decor) :=
    bs.all (fun b => (opsOf ctx.2.2.2.1.2).all (testPair ctx a b))
def testAll (ctx : NodeContext) : List Decor → Bool
  | [] => true
  | a::bs => testRow ctx a bs && testAll ctx bs

theorem all_binary {ctx ws} (h : testAll ctx ws=true) {a b : Decor} (ha : a∈ws) (hb : b∈ws)
    (ne : a≠b) : (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx a b d=true) ∨
      (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx b a d=true) := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    simp only [testAll,Bool.and_eq_true,testRow,List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | haTail
    · have bm := (List.mem_cons.mp hb).resolve_left (Ne.symm ne)
      exact Or.inl fun d hd => h.1 b bm d (opsOf_mem hd)
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · exact Or.inr fun d hd => h.1 a haTail d (opsOf_mem hd)
      · exact ih h.2 haTail hbTail

theorem testPair_at {ctx a b d} (h : testPair ctx a b d = true) (ka kb : Bool) :
    evalMove ctx d a b (dbin d a b) ka kb = true := by
  simp only [testPair,Bool.and_eq_true] at h
  cases ka <;> cases kb <;> first | exact h.1.1.1 | exact h.1.2 | exact h.1.1.2 | exact h.2

theorem keep_mem {v : List Sig} {w : Sig} (a : Sig) (k : Bool) :
    w ∈ kept k a v ↔ (w=a ∧ k=true) ∨ w∈v := by cases k <;> simp [kept]
theorem mem_delone {v : List Decor} (nd : v.Nodup) (a w : Decor) (k : Bool) :
    w ∈ delOne v a k ↔ w∈v ∧ (w≠a ∨ k=true) := by
  cases k <;> simp [delOne,nd.mem_erase_iff,and_comm]

theorem unique_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (eq : a.1=b.1) : a=b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | haTail <;> rcases List.mem_cons.mp hb with rfl | hbTail
    · rfl
    · exact False.elim (hn (eq ▸ List.mem_map_of_mem hbTail))
    · exact False.elim (hn (eq.symm ▸ List.mem_map_of_mem haTail))
    · exact ih ht haTail hbTail

theorem kept_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (ka kb : Bool) (v : Sig) :
    v ∈ (delTwo ws a b ka kb).map Prod.fst ↔
    v ∈ ws.map Prod.fst ∧ (v≠a.1 ∨ ka=true) ∧ (v≠b.1 ∨ kb=true) := by
  have wn := nd.of_map
  have dn := wn.sublist (delOne_sub ws a ka)
  simp only [delTwo,List.mem_map,mem_delone wn,mem_delone dn]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨_,hw.1.1,rfl⟩,hw.1.2.imp (fun ne eq => ne (unique_value nd hw.1.1 ha eq)) id,
          hw.2.imp (fun ne eq => ne (unique_value nd hw.1.1 hb eq)) id⟩
  · rintro ⟨⟨w,hm,rfl⟩,h1,h2⟩
    exact ⟨w,⟨⟨hm,h1.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,
        h2.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,rfl⟩

theorem binary_front {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (ne : a.1≠b.1) (d : Nat) (ka kb : Bool) :
    (moveFront ws d a b ka kb).toFinset =
      (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  ext v
  have av := List.mem_map_of_mem (f:=Prod.fst) ha
  have bv' := List.mem_map_of_mem (f:=Prod.fst) hb
  simp only [moveFront,childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    kept_value nd ha hb,keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,dbin]
  by_cases va : v=a.1 <;> by_cases vb : v=b.1 <;> cases ka <;> cases kb <;> simp_all

theorem childTwo_swap {u} (v : List Sig) (nd : v.Nodup) (a b : Sig) (d : Nat) (hd : allowed u d) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  ext x
  simp only [childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,bin_flip hd a b]
  tauto

theorem node_sound {u raw T r s ws pools links cap}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (out : T ∉ ws.map Prod.fst)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (checks : testAll (cap,ws.length,ws,preCov u ws,pools,links) ws = true) :
    Impossible u T cap (ws.map Prod.fst).toFinset := by
  by_cases hc : cap=0
  · intro k hk h
    have ke : k=0 := by omega
    subst k
    generalize he : (ws.map Prod.fst).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact out (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  have hc' : 0<cap := by omega
  apply enum_step nd out
  intro a ha b hb d hd ka kb ne fresh pro len
  obtain ⟨a,haW,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,hbW,rfl⟩ := List.mem_map.mp hb
  have ab : a≠b := fun e => ne (congrArg Prod.fst e)
  have one (a b : Decor) (d : Nat) (aa : a∈ws) (bb : b∈ws) (ne' : a.1≠b.1) (ka kb : Bool)
      (pr : proper (bin d a.1 b.1)) (fr : bin d a.1 b.1 ∉ ws.map Prod.fst)
      (test : testPair (cap,ws.length,ws,preCov u ws,pools,links) a b d = true) :
      Impossible u T (cap-1) (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
    rw [←binary_front nd aa bb ne']
    exact evalMove_sound pairs faith nd aa bb (fun e => ne' (congrArg Prod.fst e)) hc' pv lv
      pr fr (testPair_at test ka kb)
  rcases all_binary checks haW hbW ab with hh | hh
  · exact one a b d haW hbW ne ka kb pro fresh (hh d hd)
  · rw [childTwo_swap _ nd _ _ d hd]
    exact one b a (flipOp d) hbW haW (Ne.symm ne) kb ka (bin_flip hd a.1 b.1 ▸ pro)
      (bin_flip hd a.1 b.1 ▸ fresh) (hh _ (flip_flip hd).1)


theorem agree_inputs (r s : Row) (h : ∀ a ∈ inputs, bit r a = bit s a) : r=s := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<9
  · let i : Fin 9 := ⟨j,hj⟩
    have hm : inputs.getD i.val zero ∈ inputs := by
      rw [← input_list]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    exact (input_coords i r).symm.trans ((h _ hm).trans (input_coords i s))
  · have le : 512 ≤ 2^j := by
      change 2^9 ≤ 2^j
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le r.isLt le)).trans
      (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le s.isLt le)).symm

def composedOK (p q : List Move) := inputs.all (fun a => movedWord p (movedWord q a) == a)
theorem composed_id {p q} (h : composedOK p q = true) (r : Row) :
    movedRow q (movedRow p r) = r := by
  apply agree_inputs
  intro a ha
  rw [←bit_moved,←bit_moved]
  have eq := beq_iff_eq.mp (List.all_eq_true.mp h a ha)
  rw [eq]

def autoOK (T : Sig) (p : List Move) :=
  (movedWord p T == T) && composedOK p p.reverse && composedOK p.reverse p
theorem rotate_excluded {u T n} {ws : List Sig} (hi : Impossible u T n ws.toFinset)
    (p : List Move) (ok : autoOK T p = true) : Impossible u T n (ws.map (movedWord p.reverse)).toFinset := by
  simp only [autoOK,Bool.and_eq_true,beq_iff_eq] at ok
  have onto : Function.Surjective (movedRow p) := fun r => ⟨movedRow p.reverse r,composed_id ok.2 r⟩
  intro k hk h
  have run := live_rename h (movedRow p) onto
  have goal : rename (movedRow p) T = T := (moved_eq_rename p T).symm.trans ok.1.1
  have inv (x : Sig) : rename (movedRow p) (movedWord p.reverse x) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change bit ⟨j,hj⟩ _ = bit ⟨j,hj⟩ _
    rw [bit_rename,bit_moved,composed_id ok.1.2]
  have back : (ws.map (movedWord p.reverse)).toFinset.image (rename (movedRow p)) = ws.toFinset := by
    ext a
    simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
      simpa only [inv] using hw
    · intro ha
      exact ⟨_,⟨a,ha,rfl⟩,inv a⟩
  rw [goal,back] at run
  exact hi k hk run

abbrev Packing := Nat × Nat × Nat × Nat × Nat × Nat × Nat × (Nat → Nat)
def emptyPacking : Packing := (0,0,0,0,0,0,0,fun _ => 0)
def packedAt (word : Nat → Nat) (pos len : Nat) :=
  let i := pos/8192
  let shift := pos % 8192
  let lo := word i >>> shift
  if shift+len ≤ 8192 then lo &&& ((1 <<< len)-1)
  else (lo ||| (word (i+1) <<< (8192-shift))) &&& ((1 <<< len)-1)


def lookupWord (nb slots sw vw iw pw : Nat) (data : Nat → Nat) (h : Nat) : Option (Nat × Nat) :=
  let a := h % nb
  let sh := packedAt data (a*sw) sw
  let row := (h/nb+sh) % slots
  let word := packedAt data (nb*sw+row*vw) vw
  if (word >>> (iw+pw)) == h/(nb*slots) % 16 then
    some (word &&& ((1 <<< iw)-1),(word >>> iw) &&& ((1 <<< pw)-1))
  else none


def lookupShort (nb slots sw vw iw pw : Nat) (data : Nat → Nat) (h : Nat) : Option (Nat × Nat) :=
  let a := h % nb
  let sh := packedAt data (a*sw) sw
  let row := (h/nb+sh) % slots
  let word := packedAt data (nb*sw+row*vw) vw
  if (word >>> (iw+pw)) == h/(nb*slots) % 4 then
    some (word &&& ((1 <<< iw)-1),(word >>> iw) &&& ((1 <<< pw)-1))
  else none


abbrev Forest := Nat × Nat × (Nat → Bits × Bits) × List ColumnInfo × List (List Nat) ×
  (Nat → Packing) × (Nat → Nat → Option (Nat × Nat))
def Forest.mask (g : Forest) : Nat := g.1
def Forest.mode (g : Forest) : Bool := !(g.1.testBit 10)
def Forest.cap (g : Forest) : Nat := g.2.1
def Forest.samples (g : Forest) : Nat → Bits × Bits := g.2.2.1
def Forest.cols (g : Forest) : List ColumnInfo := g.2.2.2.1
def Forest.autos (g : Forest) : List (List Nat) := g.2.2.2.2.1
def Forest.levels (g : Forest) : Nat → Packing := g.2.2.2.2.2.1
def Forest.index (g : Forest) : Nat → Nat → Option (Nat × Nat) := g.2.2.2.2.2.2

def wiresOf (g : Forest) :=
  let ws := rawDecor g.mask (fun j => (g.samples j).1) (fun j => (g.samples j).2)
  ws
theorem wires_faithful (g : Forest) : ∀ a ∈ wiresOf g,
    faithful (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2) a := by
  exact raw_faithful g.mask (fun j => (g.samples j).1) (fun j => (g.samples j).2)

def targetOf (g : Forest) := chartGoal g.mask
def chartSamples (m : Nat) (v : Nat → Bits) :=
  liftGoal m v
theorem chart_bit (m : Nat) (v : Nat → Bits) (i : Fin 152) :
    bit (asRow v i) (chartGoal m) = (chartSamples m v).getLsbD i.val := by
  exact bit_liftGoal m v i
theorem chart_pairs {m : Nat} {p q : Nat → Bits}
    (hp : chartSamples m p = BitVec.allOnes 152) (hq : chartSamples m q = 0) :
    properPairs (chartGoal m) (asRow p) (asRow q) := by
  intro i
  simp only [chart_bit,hp,hq,BitVec.getLsbD_allOnes,i.isLt,decide_true,BitVec.getLsbD_zero]
  simp
def selectLive {α : Type} (bits : Nat) : List α → List α
  | [] => []
  | w::ws => if bits &&& 1 == 1 then w::selectLive (bits >>> 1) ws else selectLive (bits >>> 1) ws
theorem selectLive_sub {α : Type} (bits : Nat) (ws : List α) : (selectLive bits ws).Sublist ws := by
  induction ws generalizing bits with
  | nil => exact List.Sublist.slnil
  | cons a ws ih =>
    unfold selectLive
    split
    · exact List.Sublist.cons₂ _ (ih _)
    · exact List.Sublist.cons _ (ih _)

def prefixWidth (d : Nat) := 10*(d-1)
def denseRowWidth (d flags : Nat) := flags % 16 + (if d=0 then 0 else 10) + flags/16
def denseRowStart (d raw dict : Nat) :=
  (dict % 65536)*prefixWidth d + (dict/65536)*(raw+d)

def forestRecord (tab : Packing) (raw i : Nat) : Nat :=
  let (_,d,_,dict,flags,_,marker,word) := tab
  let width := 10*d+raw+d
  if marker<1024 then packedAt word (i*width) width else
    let off := denseRowStart d raw dict+i*denseRowWidth d flags
    let pre := packedAt word off (flags % 16)
    let lastBits := if d=0 then 0 else 10
    let last := packedAt word (off+flags % 16) lastBits
    let mask := packedAt word (off+flags % 16+lastBits) (flags/16)
    let base := (dict % 65536)*prefixWidth d
    packedAt word (pre*prefixWidth d) (prefixWidth d) |||
      (last <<< prefixWidth d) ||| (packedAt word (base+mask*(raw+d)) (raw+d) <<< (10*d))


def storedDepth (_g : Forest) (depth : Nat) := depth
def readNode (g : Forest) (k i : Nat) : Nat × List Decor × List Decor :=
  let raw := wiresOf g
  let (_,depth,_,_,_,_,_,data) := g.levels k
  let len := 10*storedDepth g depth
  let width := len+raw.length+depth
  let recp := forestRecord (g.levels k) raw.length i
  let stored := recp &&& ((1 <<< len)-1)
  let ops := stored
  let bank := decodeBank depth ops raw
  (ops,bank,selectLive (recp >>> len) bank)

def getFieldV (x pos width : Nat) := (x >>> pos) &&& ((1 <<< width)-1)
def chosenSteps (bank : List Decor) (ops paid : Nat) : Nat → List Choice
  | 0 => []
  | n+1 =>
    let more := chosenSteps bank (ops >>> 10) (paid >>> 1) n
    if paid &&& 1 == 0 then more else
      (getFieldV ops 8 2,(bank.getD (ops &&& 15) defaultDecor).1,
        (bank.getD (getFieldV ops 4 4) defaultDecor).1) :: more

def buildRule (g : Forest) (ops d : Nat) (bank : List Decor) (idx paid : Nat) : Option BoundPool :=
  (g.cols[idx]?).bind fun ci =>
    materialize g.mode (varsX (rawMask g.mask ci)) (chosenSteps bank ops paid d) (subcube ci.1 ci.2.1) ci.2.2.2.2

theorem buildRule_sound (g : Forest)
    (cols : ∀ ci ∈ g.cols, Slice g.mode (varsX (rawMask g.mask ci)) (targetOf g) (subcube ci.1 ci.2.1) ci.2.2.2.2)
    {i ops depth bank paid c} (h : buildRule g ops depth bank i paid = some c) :
    ValidPool g.mode (vars g.mask) (targetOf g) c := by
  unfold buildRule at h
  cases e : g.cols[i]? with
  | none => simp [e] at h
  | some ci =>
    simp only [e,Option.bind_some] at h
    apply materialize_sound _ h
    exact cols ci (List.mem_of_getElem? e)

def getPairs (data : Nat → Nat) (w v : Nat) : Nat → Nat → List (Nat × Nat)
  | 0,_ => []
  | n+1,pos =>
    let x := packedAt data pos (w+v)
    (x &&& ((1 <<< w)-1),x >>> w) :: getPairs data w v n (pos+w+v)

def forceDatum {α : Type} : Nat → (Nat → α) → α
  | 0, next => next 0
  | n+1, next => next (n+1)

def readSortedHints (data : Nat → Nat) (dict cw d gapBits : Nat) :
    Nat → Nat → Nat → List (Nat × Nat)
  | 0,_,_ => []
  | left+1,st,first =>
    forceDatum st fun pos => forceDatum first fun base =>
    forceDatum (packedAt data pos 32) fun head =>
    forceDatum (Nat.log2 (head ^^^ (head+1))) fun ones =>
    forceDatum (base+(ones <<< gapBits)+packedAt data (pos+ones+1) gapBits) fun key =>
    forceDatum (packedAt data (dict+key*(cw+d)) (cw+d)) fun pair =>
      (pair &&& ((1 <<< cw)-1),pair >>> cw) ::
        readSortedHints data dict cw d gapBits left (pos+ones+1+gapBits) (key+1)

def promoteHints {α : Type} (a b : Nat) (xs : List α) : List α :=
  let rec collect : List α → Nat → List α → List α → List α → List α
    | [],_,first,second,other => first ++ second ++ other.reverse
    | x::tail,i,first,second,other =>
      if i=a then collect tail (i+1) [x] second other
      else if i=b then collect tail (i+1) first [x] other
      else collect tail (i+1) first second (x::other)
  collect xs 0 [] [] []

def forestHints (tab : Packing) (raw i : Nat) : List (Nat × Nat) :=
  let (num,d,cw,dict,flags,ow,marker,data) := tab
  if marker<1024 then
    let start := num*(10*d+raw+d)
    let pos := start+num*ow+packedAt data (start+i*ow) ow
    getPairs data cw d (packedAt data pos 6) (pos+6+marker)
  else
    let off := denseRowStart d raw dict + num*denseRowWidth d flags
    let pairs := off+num*ow
    let priority := decide (4096≤marker)
    let pos := pairs+(marker-(if priority then 4096 else 1024))*(cw+d)+packedAt data (off+i*ow) ow
    let n := packedAt data pos 5
    let gap := packedAt data (pos+5) 3
    if !priority || decide (n≤1) then readSortedHints data pairs cw d gap n (pos+8) 0 else
      let width := (n-1).log2+1
      let a := packedAt data (pos+8) width
      let b := if n=2 then 1-a else packedAt data (pos+8+width) width
      let extra := if n=2 then width else 2*width
      let xs := readSortedHints data pairs cw d gap n (pos+8+extra) 0
      promoteHints a b xs

def stateSet (g : Forest) (k i : Nat) := (readNode g k i).2.2.map Prod.fst
def linkedSet (g : Forest) (k : Nat) (pair : Nat × Nat) : Option (List Sig) :=
  if pair.1 ≥ (g.levels k).1 then none else
    (g.autos[pair.2]?).map fun perm => (stateSet g k pair.1).map (movedWord (perm.map swapRows).reverse)

theorem linkedSet_sound (g : Forest) (k : Nat)
    (names : ∀ x ∈ g.autos, autoOK (targetOf g) (x.map swapRows) = true)
    (earlier : ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset)
    {pair out} (h : linkedSet g k pair = some out) :
    Impossible g.mode (targetOf g) k out.toFinset := by
  unfold linkedSet at h
  split at h
  · contradiction
  next valid =>
    cases e : g.autos[pair.2]? with
    | none => simp [e] at h
    | some perm =>
      simp only [e,Option.map_some,Option.some.injEq] at h
      subst out
      exact rotate_excluded (earlier _ (by omega)) _ (names _ (List.mem_of_getElem? e))

def nodeVerified (g : Forest) (k i : Nat) :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let values := ws.map Prod.fst
  let rules := (forestHints (g.levels k) raw.length i).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag => ((g.index k tag).bind (linkedSet g (k-1))).toList
  decide values.Nodup && !(values.contains (targetOf g)) &&
    (if k=0 then true else testAll (k,ws.length,ws,preCov g.mode ws,rules,ls) ws)

theorem nodeVerified_sound (g : Forest) (k i : Nat)
    (samples : properPairs (targetOf g) (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2))
    (cols : ∀ ci ∈ g.cols, Slice g.mode (varsX (rawMask g.mask ci)) (targetOf g) (subcube ci.1 ci.2.1) ci.2.2.2.2)
    (names : ∀ x ∈ g.autos, autoOK (targetOf g) (x.map swapRows) = true)
    (prior : k>0 → ∀ j < (g.levels (k-1)).1, Impossible g.mode (targetOf g) (k-1) (stateSet g (k-1) j).toFinset)
    (checked : nodeVerified g k i = true) : Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [nodeVerified,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.contains_eq_mem] at checked
  have hN := checked.1.1
  have hT : targetOf g ∉ stateSet g k i := by simpa [stateSet] using checked.1.2
  by_cases h0 : k=0
  · subst k
    intro t lo h
    have ht : t=0 := by omega
    subst t
    generalize he : (stateSet g 0 i).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact hT (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  apply node_sound (raw:=vars g.mask) samples _ hN hT _ _ (by simpa only [h0,if_false] using checked.2)
  · intro v hv
    apply decode_faithful _ _ _ _ _ (wires_faithful g) v
    exact (selectLive_sub _ _).subset hv
  · intro p hp
    obtain ⟨⟨a,b⟩,_,h⟩ := List.mem_filterMap.mp hp
    exact buildRule_sound g cols h
  · intro tag xs hx
    have e : ((g.index k tag).bind (linkedSet g (k-1)))=some xs := by simpa using hx
    obtain ⟨pair,_,h⟩ := Option.bind_eq_some_iff.mp e
    exact linkedSet_sound g _ names (prior (by omega)) h


def block (g : Forest) (k start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => nodeVerified g k (start+n) && block g k start n
theorem block_at {g k start n} (h : block g k start n=true) (j : Nat) (lo : start≤j) (hi : j<start+n) :
    nodeVerified g k j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [block,Bool.and_eq_true] at h
    by_cases eq : j=start+n
    · simpa [eq] using h.1
    · exact ih h.2 (by omega)
theorem block_merge {g k start a b} (h : block g k start a=true)
    (h' : block g k (start+a) b=true) : block g k start (a+b)=true := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    simp only [block,Bool.and_eq_true] at h'
    simp only [Nat.add_succ,block,Bool.and_eq_true]
    exact ⟨by simpa [Nat.add_assoc] using h'.1,ih h'.2⟩

def checkedTables (g : Forest) (top : Nat) :=
  ∀ k ≤ top, block g k 0 (g.levels k).1 = true
def graphValid (g : Forest) (prior : Nat → Nat) :=
  (chartSamples g.mask (fun j => (g.samples j).1) == BitVec.allOnes 152) &&
  (chartSamples g.mask (fun j => (g.samples j).2) == 0) &&
  g.cols.all (fun c => colCheck g.mask c prior) &&
  g.autos.all (fun p => autoOK (targetOf g) (p.map swapRows))

theorem forest_all (g : Forest) (top : Nat) (prior : Nat → Nat)
    (lower : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geometry : graphValid g prior = true) (rows : checkedTables g top) :
    ∀ k ≤ top, ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [graphValid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at geometry
  intro k
  induction k with
  | zero =>
    intro hk i hi
    apply nodeVerified_sound g 0 i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2 (by omega)
    exact block_at (rows 0 hk) i (by omega) (by omega)
  | succ k ih =>
    intro hk i hi
    apply nodeVerified_sound g _ i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2
      (fun _ => by simpa using ih (by omega))
    exact block_at (rows _ hk) i (by omega) (by omega)

def indexedRoot (g : Forest) (k i : Nat) (ws : List Sig) :=
  decide (i < (g.levels k).1) && sameWords (stateSet g k i) ws
theorem root_index {g top prior k i ws} (low : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g top) (le : k ≤ top)
    (idx : indexedRoot g k i ws = true) : Impossible g.mode (targetOf g) k ws.toFinset := by
  simp only [indexedRoot,Bool.and_eq_true,decide_eq_true_eq] at idx
  rw [←sameWords_sound idx.2]
  exact forest_all g top prior low geom blocks _ le i idx.1

theorem lower_forest {g prior i hints} (low : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g g.cap)
    (idx : indexedRoot g g.cap i (vars g.mask) = true) (hp : properB (targetOf g) = true)
    (ess : checkEssential (targetOf g) (vars g.mask) (graphPairs g.mask hints) = true)
    (all : (graphPairs g.mask hints).map Prod.fst = vars g.mask) :
    Lower g.mode (vars g.mask) (targetOf g) (g.cap+1) := by
  apply lower_impossible (proper_of _ hp) (essential_plain ess).1 (essential_plain ess).2 _ (root_index low geom blocks (Nat.le_refl _) idx)
  intro a ha
  apply essential_ok ess a
  rw [all]
  exact List.mem_toFinset.mpr ha

def Known (u : Bool) (entries : List (Nat × Nat)) := ∀ e ∈ entries, Lower u (varsX e.1) (graphGoal e.1) e.2
def extendKnown (old : List (Nat × Nat)) (L : Nat) (carries : List (Nat × List Nat)) :=
  carries.map (fun v => (v.1,L)) ++ old
theorem extend_ok {u old L m carries} (previous : Known u old)
    (main : Lower u (varsX m) (graphGoal m) L)
    (ok : carries.all (fun v => carryOK v.1 m v.2) = true) :
    Known u (extendKnown old L carries) := by
  intro e he
  rcases List.mem_append.mp he with hx | h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact carry_of (List.all_eq_true.mp ok _ hv) main
  · exact previous e h
theorem baseKnown : Known true [] := by simp [Known]
theorem known_down {u es} (h : Known true es) : Known u es := fun e he => lower_down (h e he)
def lanePlace (v : Nat) (upper : Nat) := 2^153*upper+v
def combineLanes {α : Type} (f : α → Bits) : List α → Nat
  | [] => 0
  | x::xs => lanePlace (f x).toNat (combineLanes f xs)
def units : Nat → Nat
  | 0 => 0
  | n+1 => lanePlace 1 (units n)
theorem laneSmall (x : Bits) : x.toNat < 2^153 :=
  lt_trans x.isLt (by decide +kernel)
theorem place_and (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u &&& lanePlace b.toNat v = lanePlace (a &&& b).toNat (u &&& v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_and,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<153 <;> simp only [h,ite_true,ite_false,BitVec.toNat_and,Nat.testBit_and]
theorem place_or (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u ||| lanePlace b.toNat v = lanePlace (a ||| b).toNat (u ||| v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_or,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<153 <;> simp only [h,ite_true,ite_false,BitVec.toNat_or,Nat.testBit_or]
theorem place_xor (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u ^^^ lanePlace b.toNat v = lanePlace (a ^^^ b).toNat (u ^^^ v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_xor,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<153 <;> simp only [h,ite_true,ite_false,BitVec.toNat_xor,Nat.testBit_xor]
theorem lanes_and {α} (f g : α → Bits) (xs) :
    combineLanes f xs &&& combineLanes g xs = combineLanes (fun x => f x &&& g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_and,ih]
theorem lanes_or {α} (f g : α → Bits) (xs) :
    combineLanes f xs ||| combineLanes g xs = combineLanes (fun x => f x ||| g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_or,ih]
theorem lanes_xor {α} (f g : α → Bits) (xs) :
    combineLanes f xs ^^^ combineLanes g xs = combineLanes (fun x => f x ^^^ g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_xor,ih]
def fullMarks (r packed : Nat) := ((packed+r) >>> 152) &&& r
theorem unit_bit (n i : Nat) (hi : i<n) : (units n).testBit (153*i) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [units,lanePlace,Nat.testBit_two_pow_mul_add _ (by decide +kernel : 1 < 2^153)]
    cases i with
    | zero => simp
    | succ i =>
      have di : 153*(i+1)-153=153*i := by omega
      have ge : ¬153*(i+1)<153 := by omega
      simp only [ge,ite_false,di]
      exact ih _ (by omega)
set_option maxRecDepth 8192 in
theorem guardBit (a : Bits) : (a.toNat+1).testBit 152 = (a==BitVec.allOnes 152) := by
  by_cases h : a=BitVec.allOnes 152
  · subst a
    decide +kernel
  · have lim := a.isLt
    have ne : a.toNat ≠ 2^152-1 := by
      intro eq
      apply h
      apply BitVec.eq_of_toNat_eq
      simpa only [BitVec.toNat_allOnes] using eq
    have lt : a.toNat+1<2^152 := by omega
    rw [Nat.testBit_eq_false_of_lt lt]
    exact (beq_eq_false_iff_ne.mpr h).symm

set_option maxRecDepth 8192 in
theorem mark_at {α} (f : α → Bits) (xs : List α) (i : Nat) (hi : i<xs.length) :
    (fullMarks (units xs.length) (combineLanes f xs)).testBit (153*i) =
      (f xs[i]==BitVec.allOnes 152) := by
  simp only [fullMarks,Nat.testBit_and,Nat.testBit_shiftRight,unit_bit _ _ hi,Bool.and_true]
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    simp only [combineLanes,List.length_cons,units,lanePlace]
    have sum (u v x : Nat) : 2^153*u+x+(2^153*v+1)=2^153*(u+v)+(x+1) := by omega
    rw [sum,Nat.testBit_two_pow_mul_add _ (show (f a).toNat+1<2^153 from by have := (f a).isLt; omega)]
    have hi' : i < xs.length+1 := hi
    cases i with
    | zero => simpa using guardBit (f a)
    | succ i =>
      have ge : ¬153*(i+1)+152<153 := by omega
      have di : 153*(i+1)+152-153=153*i+152 := by omega
      simp only [ge,ite_false,di,List.getElem_cons_succ]
      apply ih i (by omega)


abbrev PackedSig := Nat × Nat
abbrev PackedCov := Nat × Nat × Nat

def packedSig {α} (s : α → Signals) (xs : List α) : PackedSig :=
  (combineLanes (fun x => (s x).1) xs,combineLanes (fun x => (s x).2) xs)
def packedCov {α} (c : α → Cov) (xs : List α) : PackedCov :=
  (combineLanes (fun x => (c x).1) xs,combineLanes (fun x => (c x).2.1) xs,
   combineLanes (fun x => (c x).2.2) xs)
def packedColumn (d : Bool) (a : PackedSig) :=
  if d then a.1 ^^^ (a.1 &&& a.2) else a.1 ^^^ a.2

theorem xor_meet (a b : Bits) : a ^^^ (a &&& b) = a &&& ~~~b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

theorem packed_column {α} (s : α → Signals) (xs : List α) (d : Bool) :
    packedColumn d (packedSig s xs) = combineLanes (fun x => column d (s x)) xs := by
  cases d <;> simp only [packedColumn,packedSig,column,Bool.false_eq_true,ite_false,ite_true,lanes_and,lanes_xor,xor_meet]

def packedOp (op : Nat) (a b : PackedSig) : PackedSig :=
  if op=0 then (a.1 &&& b.1,a.2 &&& b.2) else if op=1 then (a.1 ||| b.1,a.2 ||| b.2)
  else if op=2 then (a.1 ^^^ (a.1 &&& b.1),a.2 ^^^ (a.2 &&& b.2))
  else (b.1 ^^^ (b.1 &&& a.1),b.2 ^^^ (b.2 &&& a.2))
theorem packed_op {α} (a b : α → Decor) (xs : List α) (op : Nat) :
    packedOp op (packedSig (fun x => (a x).2) xs) (packedSig (fun x => (b x).2) xs) =
    packedSig (fun x => (dbin op (a x) (b x)).2) xs := by
  by_cases h0 : op=0
  · simp only [packedOp,h0,ite_true,packedSig,lanes_and,dbin,bv]
  by_cases h1 : op=1
  · simp [packedOp,h1,packedSig,lanes_or,dbin,bv]
  by_cases h2 : op=2
  · simp [packedOp,h2,packedSig,lanes_and,lanes_xor,xor_meet,dbin,bv]
  · have e (x y : Bits) : ~~~x &&& y = y &&& ~~~x := BitVec.and_comm _ _
    simp only [packedOp,h0,h1,h2,ite_false,packedSig,lanes_and,lanes_xor,xor_meet,dbin,bv,e]

def takePacked (c : PackedCov) (a b : Nat) (ka kb : Bool) :=
  let without1 := fun w => c.1 ^^^ (c.1 &&& (c.2.1 &&& w))
  let without2 := c.1 ^^^ (c.1 &&& ((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b))))
  if ka then (if kb then c.1 else without1 b)
  else if kb then without1 a else without2

theorem takePacked_ok {α} (c : α → Cov) (a b : α → Bits) (xs : List α) (ka kb : Bool) :
    takePacked (packedCov c xs) (combineLanes a xs) (combineLanes b xs) ka kb =
    combineLanes (fun x => restCov (c x) (a x) (b x) ka kb) xs := by
  cases ka <;> cases kb <;>
    simp only [takePacked,packedCov,lanes_and,lanes_or,lanes_xor,xor_meet,restCov,takeOne,takeTwo,
      Bool.false_eq_true,ite_false,ite_true]

def contextWire (c : NodeContext) (i : Nat) := c.2.2.1.getD i defaultDecor
def checkAt (c : NodeContext) (i j op : Nat) (ka kb : Bool) :=
  let a := contextWire c i
  let b := contextWire c j
  evalMove c op a b (dbin op a b) ka kb
def combField (c : NodeContext) (d ka kb : Bool) (op i j : Nat) :=
  let a := contextWire c i
  let b := contextWire c j
  restCov c.2.2.2.1.1 (column d a.2) (column d b.2) ka kb |||
    column d (dbin op a b).2

def onMarks {α : Type} (f : α → Bool) (mask : Nat) : List α → Bool
  | [] => true
  | x::xs => if mask=0 then true else
    ((mask &&& 1 == 0) || f x) && onMarks f (mask >>> 153) xs
theorem marked_ok {α} (f : α → Bool) (mask : Nat) (xs : List α) (i : Nat) (hi : i<xs.length)
    (bitOn : mask.testBit (153*i)=true) (ok : onMarks f mask xs=true) : f xs[i]=true := by
  induction xs generalizing mask i with
  | nil => simp at hi
  | cons x xs ih =>
    have ne : mask≠0 := by intro e; simp [e] at bitOn
    simp only [onMarks,ne,ite_false,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
    cases i with
    | zero =>
      have nonzero : mask &&& 1 ≠ 0 := by
        intro he
        have at0 := congrArg (fun n : Nat => n.testBit 0) he
        simp only [Nat.testBit_and] at at0
        change mask.testBit 0=true at bitOn
        simp [bitOn] at at0
      exact ok.1.resolve_left nonzero
    | succ i =>
      apply ih (mask:=mask >>> 153) (i:=i) (by simpa using hi) _ ok.2
      simpa only [Nat.testBit_shiftRight,Nat.mul_succ,Nat.add_comm] using bitOn

abbrev Batch := Nat × Nat × Nat × List PackedSig × PackedCov
def makeBatch (k n : Nat) (xs : List NodeContext) : Batch :=
  (k,n,units xs.length,(List.range n).map (fun i => packedSig (fun c => (contextWire c i).2) xs),
    packedCov (fun c => c.2.2.2.1.1) xs)
def laneWire (b : Batch) (i : Nat) := b.2.2.2.1.getD i (0,0)
theorem laneWire_at (k n) (xs) {i : Nat} (h : i<n) :
    laneWire (makeBatch k n xs) i = packedSig (fun c => (contextWire c i).2) xs := by
  simp [laneWire,makeBatch,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,h]

theorem masked_comp (d x : Sig) : masked d (neg x) = d ^^^ masked d x := by
  apply bit_ext
  intro r
  simp only [masked,neg,bit,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_xor,r.isLt,decide_true,Bool.true_and]
  cases d.getLsbD r.val <;> cases x.getLsbD r.val <;> rfl
def constantLoss (p : Decor → Bool) (a : Decor) (keep : Bool) :=
  if keep then 0 else (p a).toNat
theorem lossBound (p : Decor → Bool) (ws : List Decor) (a : Decor) (keep : Bool) :
    ws.countP p ≤ (delOne ws a keep).countP p + constantLoss p a keep := by
  cases keep
  · simp only [delOne,Bool.false_eq_true,ite_false,constantLoss,List.countP_erase]
    split
    next h => simp [h.2]; omega
    next => omega
  · simp [delOne,constantLoss]

theorem keptCount (p : Decor → Bool) (ws : List Decor) (a b : Decor) (ka kb : Bool) :
    ws.countP p - constantLoss p a ka - constantLoss p b kb ≤
    (delTwo ws a b ka kb).countP p := by
  have h1 := lossBound p ws a ka
  have h2 := lossBound p (delOne ws a ka) b kb
  simp only [delTwo]
  omega

noncomputable def force {β : Type} (n : Nat) (f : Nat → β) : β := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n
theorem force_eq {β : Type} (n : Nat) (f : Nat → β) : force n f = f n := by cases n <;> rfl
noncomputable def forceMap {α β : Type} (f : α → Nat) (l : List α) : (List Nat → β) → β :=
  List.rec (fun k => k []) (fun a _ ih k => force (f a) fun x => ih fun xs => k (x::xs)) l
theorem forceMap_eq {α β : Type} (f : α → Nat) (l : List α) (k : List Nat → β) : forceMap f l k = k (l.map f) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    change force (f a) (fun x => forceMap f l fun xs => k (x::xs)) = _
    rw [force_eq,ih]
    rfl
def nmask (d : Nat) (a : Sig) : Nat := Nat.land a.toNat d
noncomputable def anyEq (m : Nat) (l : List Nat) : Bool := List.rec false (fun v _ ih => or (Nat.beq m v) ih) l
def nconst (d m : Nat) : Bool := or (Nat.beq m 0) (Nat.beq m d)
noncomputable def navail (u : Bool) (d : Nat) (pm : List Nat) (m : Nat) : Bool :=
  or (or (nconst d m) (anyEq m pm)) (and u (anyEq (Nat.xor d m) pm))
theorem nmask_eq (d a : Sig) : nmask d.toNat a = (masked d a).toNat := (BitVec.toNat_and _ _).symm
theorem beq_toNat (a b : Sig) : Nat.beq a.toNat b.toNat = (a==b) := by
  rw [Bool.eq_iff_iff,Nat.beq_eq,beq_iff_eq]
  exact BitVec.toNat_inj
theorem nconst_eq (d a : Sig) : nconst d.toNat (nmask d.toNat a) = isMaskedConstant d a := by
  rw [nmask_eq]
  have e : Nat.beq (masked d a).toNat 0 = (masked d a == zero) := by
    have z0 : zero.toNat=0 := by simp [zero]
    rw [←beq_toNat,z0]
  rw [nconst,e,beq_toNat]
  rfl
theorem anyEq_eq (x d : Sig) (pool : List Sig) : anyEq x.toNat (pool.map (nmask d.toNat)) = (pool.map (masked d)).any (fun v => v==x) := by
  induction pool with
  | nil => rfl
  | cons a l ih =>
    change or (Nat.beq x.toNat (nmask d.toNat a)) (anyEq x.toNat (l.map (nmask d.toNat))) = _
    rw [ih,nmask_eq,beq_toNat,List.map_cons,List.any_cons,Bool.beq_comm]
theorem navail_eq (u : Bool) (d a : Sig) (pool : List Sig) :
    navail u d.toNat (pool.map (nmask d.toNat)) (nmask d.toNat a) = availableB u d pool a := by
  have x : Nat.xor d.toNat (masked d a).toNat = (masked d (neg a)).toNat := by
    rw [masked_comp]
    exact (BitVec.toNat_xor _ _).symm
  rw [navail,nconst_eq,nmask_eq,x,anyEq_eq,anyEq_eq]
  simp only [availableB,isMaskedConstant]
def unav (u : Bool) (p : BoundPool) (w : Decor) : Nat := cond (availableB u p.domain p.wires w.1) 0 1
def slowCost (u : Bool) (p : BoundPool) (ws : List Decor) (k : Nat) (a b : Decor) (op : Nat) (ka kb : Bool) : Bool :=
  let const := fun w : Decor => isMaskedConstant p.domain w.1
  let z := bin op a.1 b.1
  let cm := ws.countP const - constantLoss const a ka - constantLoss const b kb + (isMaskedConstant p.domain z).toNat
  (((ws.map (unav u p)).sum == cond ka 0 (unav u p a) + cond kb 0 (unav u p b)) &&
    decide (k+p.paid+(!availableB u p.domain p.wires z).toNat < p.bound+cm)) &&
    (availableB u p.domain p.wires z || (availableB u p.domain p.wires a.1 && availableB u p.domain p.wires b.1))
def zN (op x y : Nat) : Nat := cond (Nat.beq op 0) (Nat.land x y) (cond (Nat.beq op 1) (Nat.lor x y)
  (cond (Nat.beq op 2) (Nat.xor x (Nat.land x y)) (Nat.xor y (Nat.land x y))))
theorem zN_eq (op : Nat) (d a b : Sig) : zN op (nmask d.toNat a) (nmask d.toNat b) = nmask d.toNat (bin op a b) := by
  have tn (x y : Sig) : Nat.land x.toNat y.toNat = (x &&& y).toNat := (BitVec.toNat_and x y).symm
  have tx (x y : Sig) : Nat.xor x.toNat y.toNat = (x ^^^ y).toNat := (BitVec.toNat_xor x y).symm
  have tor (x y : Sig) : Nat.lor x.toNat y.toNat = (x ||| y).toNat := (BitVec.toNat_or x y).symm
  simp only [nmask_eq]
  unfold zN
  by_cases h0 : op=0
  · subst h0
    change Nat.land _ _ = _
    rw [tn]
    congr 1
    apply bit_ext
    intro r
    simp only [masked,bin,bit,ite_true,BitVec.getLsbD_and]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  by_cases h1 : op=1
  · subst h1
    change Nat.lor _ _ = _
    rw [tor]
    congr 1
    apply bit_ext
    intro r
    simp only [masked,bin,bit,Nat.one_ne_zero,ite_true,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_or]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  have e0 : Nat.beq op 0=false := Bool.eq_false_iff.mpr (fun h => h0 (Nat.eq_of_beq_eq_true h))
  have e1 : Nat.beq op 1=false := Bool.eq_false_iff.mpr (fun h => h1 (Nat.eq_of_beq_eq_true h))
  by_cases h2 : op=2
  · subst h2
    change Nat.xor _ (Nat.land _ _) = _
    rw [tn,tx]
    congr 1
    apply bit_ext
    intro r
    simp only [masked,bin,bit,OfNat.ofNat_ne_zero,OfNat.ofNat_ne_one,ite_true,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_not,r.isLt,decide_true,Bool.true_and]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  have e2 : Nat.beq op 2=false := Bool.eq_false_iff.mpr (fun h => h2 (Nat.eq_of_beq_eq_true h))
  rw [e0,e1,e2]
  change Nat.xor _ (Nat.land _ _) = _
  rw [tn,tx]
  congr 1
  apply bit_ext
  intro r
  simp only [masked,bin,bit,h0,h1,h2,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_not,r.isLt,decide_true,Bool.true_and]
  cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
def nloss (d x : Nat) (keep : Bool) : Nat := cond keep 0 (cond (nconst d x) 1 0)
theorem nloss_eq (d : Sig) (a : Decor) (keep : Bool) :
    nloss d.toNat (nmask d.toNat a.1) keep = constantLoss (fun w : Decor => isMaskedConstant d w.1) a keep := by
  rw [nloss,nconst_eq,constantLoss]
  cases keep
  · cases isMaskedConstant d a.1 <;> rfl
  · rfl
abbrev QS := Nat × Nat × Nat × Nat × Nat × List Nat × List Nat × Bool
noncomputable def quickSpec (u : Bool) (k : Nat) (ws : List Decor) (p : BoundPool) : QS :=
  let d := p.domain.toNat
  let ms := ws.map (fun w : Decor => nmask d w.1)
  (d,ms.countP (nconst d),p.bound,Nat.add k p.paid,(ms.map fun m => cond (navail u d (p.wires.map (nmask d)) m) 0 1).sum,ms,p.wires.map (nmask d),u)
noncomputable def forceBool {β : Type} (b : Bool) (f : Bool → β) : β := Bool.rec (f false) (f true) b
noncomputable def forcePool {β : Type} (u : Bool) (k : Nat) (ws : List Decor) (p : BoundPool) (f : QS → β) : β :=
  force p.domain.toNat fun d => forceMap (nmask d) p.wires fun pm => forceMap (fun w : Decor => nmask d w.1) ws fun ms =>
  force (ms.countP (nconst d)) fun c => force p.bound fun l => force (Nat.add k p.paid) fun t =>
  force (ms.map fun m => cond (navail u d pm m) 0 1).sum fun v => forceBool u fun u => f (d,c,l,t,v,ms,pm,u)
theorem forcePool_eq {β : Type} (u k ws p) (f : QS → β) : forcePool u k ws p f = f (quickSpec u k ws p) := by
  have e (b : Bool) (f : Bool → β) : forceBool b f = f b := by cases b <;> rfl
  simp only [forcePool,force_eq,forceMap_eq,e]
  rfl
noncomputable def forcePools {β : Type} (u : Bool) (k : Nat) (ws : List Decor) (ps : List BoundPool) : (List QS → β) → β :=
  List.rec (fun f => f []) (fun p _ ih f => forcePool u k ws p fun q => ih fun qs => f (q::qs)) ps
theorem forcePools_eq {β : Type} (u k ws ps) (f : List QS → β) : forcePools u k ws ps f = f (ps.map (quickSpec u k ws)) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    change forcePool u k ws p (fun q => forcePools u k ws ps fun qs => f (q::qs)) = _
    rw [forcePool_eq,ih]
    rfl
def kwN (v : Nat) : Nat :=
  let n := v % 2305843009213693921
  (n*(n+971)) % 2305843009213693921
abbrev Lane := NodeContext × Nat × Nat × List QS × List Nat × Nat
noncomputable def laneOf (c : NodeContext) : Lane :=
  let ws := c.2.2.1.map (fun w : Decor => w.1.toNat)
  (c,c.2.2.1.length,cond c.2.2.2.1.2 4 2,c.2.2.2.2.1.map (quickSpec c.2.2.2.1.2 (c.1-1) c.2.2.1),ws,(ws.map kwN).sum)
noncomputable def forceLanes {β : Type} (cs : List NodeContext) : (List Lane → β) → β :=
  List.rec (fun f => f []) (fun c _ ih f => force c.2.2.1.length fun n => force (cond c.2.2.2.1.2 4 2) fun l =>
    forceMap (fun w : Decor => w.1.toNat) c.2.2.1 fun ws => force (ws.map kwN).sum fun t =>
    forcePools c.2.2.2.1.2 (c.1-1) c.2.2.1 c.2.2.2.2.1 fun qs => ih fun ys => f ((c,n,l,qs,ws,t)::ys)) cs
theorem forceLanes_eq {β : Type} (cs) (f : List Lane → β) : forceLanes cs f = f (cs.map laneOf) := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    change force c.2.2.1.length (fun n => force (cond c.2.2.2.1.2 4 2) fun l =>
      forceMap (fun w : Decor => w.1.toNat) c.2.2.1 fun ws => force (ws.map kwN).sum fun t =>
      forcePools c.2.2.2.1.2 (c.1-1) c.2.2.1 c.2.2.2.2.1 fun qs => forceLanes cs fun ys => f ((c,n,l,qs,ws,t)::ys)) = _
    rw [force_eq,force_eq,forceMap_eq,force_eq,forcePools_eq,ih]
    rfl
noncomputable def fastCost (s : QS) (i j op : Nat) (ka kb : Bool) : Bool :=
  force (s.2.2.2.2.2.1.getD i 0) fun x => force (s.2.2.2.2.2.1.getD j 0) fun y =>
  let av := navail s.2.2.2.2.2.2.2 s.1 s.2.2.2.2.2.2.1
  let hi := Nat.add s.2.2.1 (Nat.sub (Nat.sub s.2.1 (nloss s.1 x ka)) (nloss s.1 y kb))
  let lo := s.2.2.2.1
  and (Nat.beq s.2.2.2.2.1 (Nat.add (cond ka 0 (cond (av x) 0 1)) (cond kb 0 (cond (av y) 0 1))))
  (cond (Nat.ble (Nat.succ lo) hi)
    (force (zN op x y) fun z => or (av z) (and (Nat.ble (Nat.add lo 2) hi) (and (av x) (av y))))
    (cond (Nat.ble lo hi) (nconst s.1 (zN op x y)) false))
theorem spec_get {d : Nat} (ws : List Decor) (i : Nat) (hd : nmask d zero=0) :
    (ws.map (fun w : Decor => nmask d w.1)).getD i 0 = nmask d (ws.getD i defaultDecor).1 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ws[i]? with
  | none => exact hd.symm
  | some v => rfl
theorem fast_slow {u k p ws i j op ka kb} (h : fastCost (quickSpec u k ws p) i j op ka kb=true) :
    slowCost u p ws k (ws.getD i defaultDecor) (ws.getD j defaultDecor) op ka kb=true := by
  have z0 : nmask p.domain.toNat zero=0 := by
    have : zero.toNat=0 := by simp [zero]
    simp [nmask,this]
  have su : (((ws.map (fun w : Decor => nmask p.domain.toNat w.1)).map fun m => cond (navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat)) m) 0 1).sum) =
      (ws.map (unav u p)).sum := by
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left ?_)
    intro w _
    change cond (navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat)) (nmask p.domain.toNat w.1)) 0 1 = _
    rw [navail_eq]
    rfl
  simp only [fastCost,quickSpec,force_eq,spec_get _ _ z0,su,List.countP_map,Function.comp_def,nconst_eq] at h
  generalize ws.getD i defaultDecor=a at h ⊢
  generalize ws.getD j defaultDecor=b at h ⊢
  replace h : and (Nat.beq (ws.map (unav u p)).sum (Nat.add (cond ka 0 (cond ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat a.1)) 0 1)) (cond kb 0 (cond ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat b.1)) 0 1))))
   (cond (Nat.ble (Nat.succ (Nat.add k p.paid)) (Nat.add p.bound (Nat.sub (Nat.sub (ws.countP (fun w : Decor => isMaskedConstant p.domain w.1)) (nloss p.domain.toNat (nmask p.domain.toNat a.1) ka)) (nloss p.domain.toNat (nmask p.domain.toNat b.1) kb))))
    (or ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (zN op (nmask p.domain.toNat a.1) (nmask p.domain.toNat b.1))) (and (Nat.ble (Nat.add (Nat.add k p.paid) 2) (Nat.add p.bound (Nat.sub (Nat.sub (ws.countP (fun w : Decor => isMaskedConstant p.domain w.1)) (nloss p.domain.toNat (nmask p.domain.toNat a.1) ka)) (nloss p.domain.toNat (nmask p.domain.toNat b.1) kb)))) (and ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat a.1)) ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat b.1)))))
    (cond (Nat.ble (Nat.add k p.paid) (Nat.add p.bound (Nat.sub (Nat.sub (ws.countP (fun w : Decor => isMaskedConstant p.domain w.1)) (nloss p.domain.toNat (nmask p.domain.toNat a.1) ka)) (nloss p.domain.toNat (nmask p.domain.toNat b.1) kb)))) (nconst p.domain.toNat (zN op (nmask p.domain.toNat a.1) (nmask p.domain.toNat b.1))) false)) = true := h
  rw [zN_eq,nconst_eq,navail_eq,navail_eq,navail_eq,nloss_eq,nloss_eq] at h
  have ca : isMaskedConstant p.domain (bin op a.1 b.1)=true → availableB u p.domain p.wires (bin op a.1 b.1)=true := by
    intro zc
    simp only [availableB,isMaskedConstant,Bool.or_eq_true] at zc ⊢
    exact Or.inl (Or.inl zc)
  simp only [Nat.add_eq,Nat.sub_eq,Nat.succ_eq_add_one,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨hu,h⟩ := h
  simp only [slowCost,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  refine ⟨⟨hu,?_⟩,?_⟩
  all_goals
    generalize ws.countP (fun w => isMaskedConstant p.domain w.1) - constantLoss (fun w : Decor => isMaskedConstant p.domain w.1) a ka -
      constantLoss (fun w : Decor => isMaskedConstant p.domain w.1) b kb = c at h ⊢
    generalize isMaskedConstant p.domain (bin op a.1 b.1)=r at h ca ⊢
    generalize availableB u p.domain p.wires (bin op a.1 b.1)=q at h ca ⊢
    cases h1 : Nat.ble (k+p.paid+1) (p.bound+c)
    · rw [h1] at h
      cases h2 : Nat.ble (k+p.paid) (p.bound+c)
      · simp [h2] at h
      · have := Nat.ble_eq.mp h2
        simp only [h2,cond_true,cond_false] at h
        subst h
        rw [ca rfl]
        simp <;> omega
    · rw [h1] at h
      have l1 := Nat.ble_eq.mp h1
      simp only [cond_true,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at h
      rcases h with rfl | ⟨l2,ha,hb⟩
      · simp <;> omega
      · first
        | (have : (!q).toNat ≤ 1 := Bool.toNat_le _
           omega)
        | simp [ha,hb]

theorem anyEq_iff (m : Nat) (l : List Nat) : anyEq m l=true ↔ m ∈ l := by
  induction l with
  | nil => simp [anyEq]
  | cons a l ih =>
    change or (Nat.beq m a) (anyEq m l)=true ↔ _
    rw [Bool.or_eq_true,ih,Nat.beq_eq,List.mem_cons]
noncomputable def linkAt (fl : Nat → Option (List Nat)) (l : Lane) (i j op : Nat) (ka kb : Bool) : Bool :=
  force (l.2.2.2.2.1.getD i 0) fun x => force (l.2.2.2.2.1.getD j 0) fun y => force (zN op x y) fun z =>
  Option.rec false (fun ys => forceMap (fun v => v) ys fun ys =>
    and (anyEq z ys) (and (l.2.2.2.2.1.all fun v => or (and (not ka) (Nat.beq v x)) (or (and (not kb) (Nat.beq v y)) (anyEq v ys)))
      (ys.all fun v => or (Nat.beq v z) (and (and (or ka (not (Nat.beq v x))) (or kb (not (Nat.beq v y)))) (anyEq v l.2.2.2.2.1)))))
    (fl (Nat.add (kwN z) (Nat.sub (Nat.sub l.2.2.2.2.2 (cond ka 0 (kwN x))) (cond kb 0 (kwN y)))))
theorem keySet_sum (xs : List Sig) : keySet xs = (xs.map keyWord).sum := by
  have go (a : Nat) : xs.foldl (fun v x => v+keyWord x) a = a+(xs.map keyWord).sum := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,Nat.add_assoc]
  exact (go 0).trans (Nat.zero_add _)
theorem delTwo_sum (f : Decor → Nat) {ws : List Decor} {a b : Decor} (ha : a ∈ ws) (hb : b ∈ ws) (ne : a≠b) (ka kb : Bool) :
    ((delTwo ws a b ka kb).map f).sum = (ws.map f).sum - (cond ka 0 (f a)) - (cond kb 0 (f b)) := by
  have er {l : List Decor} {x : Decor} (hx : x ∈ l) : (l.map f).sum = f x + ((l.erase x).map f).sum := by
    have := ((List.perm_cons_erase hx).map f).sum_eq
    rwa [List.map_cons,List.sum_cons] at this
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  have e1 := er ha
  have e2 := er hb
  have e3 := er hm
  cases ka <;> cases kb <;> simp only [delTwo,delOne,Bool.false_eq_true,ite_true,ite_false,cond_true,cond_false] <;> omega
theorem fastCost_good {u p k ws a b op ka kb} (ha : a∈ws) (hb : b∈ws) (ne : a≠b) (al : allowedB u op=true)
    (h : slowCost u p ws k a b op ka kb=true) :
    scalarPoolCut u p k ((delTwo ws a b ka kb).map Prod.fst) (movedChoice op a b)=true := by
  let const := fun w : Decor => isMaskedConstant p.domain w.1
  let z := bin op a.1 b.1
  let rest := delTwo ws a b ka kb
  have ck := keptCount const ws a b ka kb
  change ws.countP const - constantLoss const a ka - constantLoss const b kb ≤ rest.countP const at ck
  simp only [slowCost,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨hu,hc⟩,hz⟩ := h
  have sum := delTwo_sum (unav u p) ha hb ne ka kb
  rw [hu] at sum
  have zs : ((delTwo ws a b ka kb).map (unav u p)).sum=0 := by omega
  have hs : (rest.map Prod.fst).all (availableB u p.domain p.wires)=true := by
    apply List.all_eq_true.mpr
    intro _ hm
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
    have v := List.sum_eq_zero_iff.mp zs _ (List.mem_map_of_mem hw)
    cases e : availableB u p.domain p.wires w.1
    · simp [unav,e] at v
    · rfl
  have opOK : (!(!availableB u p.domain p.wires z) || choiceOK u p.domain p.wires (movedChoice op a b))=true := by
    simp only [Bool.or_eq_true,Bool.and_eq_true] at hz
    rcases hz with hz | ⟨x,y⟩
    · simp [z,hz]
    · simp [choiceOK,movedChoice,x,y,al]
  change k+p.paid+(!availableB u p.domain p.wires z).toNat < p.bound+(ws.countP const - constantLoss const a ka -
        constantLoss const b kb+(isMaskedConstant p.domain z).toNat) at hc
  dsimp only [rest] at hs
  have ez : choiceVal (movedChoice op a b)=z := rfl
  simp only [scalarPoolCut,ez,hs,opOK,Bool.and_true,decide_eq_true_eq,List.countP_cons,
      List.countP_map,Function.comp_def]
  change k+p.paid+(!availableB u p.domain p.wires z).toNat <
      p.bound+(rest.countP const + if isMaskedConstant p.domain z then 1 else 0)
  cases hc' : isMaskedConstant p.domain z <;> simp [hc'] at hc ⊢ <;> omega

theorem zN_full (op : Nat) (a b : Sig) : zN op a.toNat b.toNat = (bin op a b).toNat := by
  have e (v : Sig) : nmask one.toNat v = v.toNat := by
    rw [nmask_eq]
    congr 1
    exact BitVec.and_allOnes
  have := zN_eq op one a b
  rwa [e,e,e] at this
theorem getW (ws : List Decor) (i : Nat) :
    (ws.map (fun w : Decor => w.1.toNat)).getD i 0 = (ws.getD i defaultDecor).1.toNat := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ws[i]? with
  | none =>
    have z0 : zero.toNat=0 := by simp [zero]
    exact z0.symm
  | some v => rfl
theorem wire_ne {c : NodeContext} {i j} (nd : (c.2.2.1.map Prod.fst).Nodup)
    (hi : i<c.2.2.1.length) (hj : j<c.2.2.1.length) (hij : i≠j) : (contextWire c i).1 ≠ (contextWire c j).1 := by
  have gi : contextWire c i = c.2.2.1[i] := by simp [contextWire,List.getD_eq_getElem?_getD,hi]
  have gj : contextWire c j = c.2.2.1[j] := by simp [contextWire,List.getD_eq_getElem?_getD,hj]
  rw [gi,gj]
  intro e
  apply hij
  apply (List.Nodup.getElem_inj_iff nd (hi:=by simpa using hi) (hj:=by simpa using hj)).mp
  simpa using e
theorem link_sound {c : NodeContext} {fl i j op ka kb} (nd : (c.2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ xs ∈ c.2.2.2.2.2 tag, ys=xs.map BitVec.toNat)
    (hi : i<c.2.2.1.length) (hj : j<c.2.2.1.length) (hij : i≠j) (h : linkAt fl (laneOf c) i j op ka kb=true) :
    (c.2.2.2.2.2 (keySet (choiceVal (movedChoice op (contextWire c i) (contextWire c j)) ::
      (delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst))).any (sameWords
      (choiceVal (movedChoice op (contextWire c i) (contextWire c j)) ::
      (delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst))=true := by
  have mem (t) (ht : t<c.2.2.1.length) : contextWire c t ∈ c.2.2.1 := by
    simp [contextWire,List.getD_eq_getElem?_getD,ht]
  have hne := wire_ne nd hi hj hij
  have ha := mem i hi
  have hb := mem j hj
  have hab : contextWire c i ≠ contextWire c j := fun e => hne (congrArg Prod.fst e)
  have kv (v : Sig) := kept_value nd ha hb ka kb v
  have sum := delTwo_sum (fun w : Decor => keyWord w.1) ha hb hab ka kb
  have wi : contextWire c i = c.2.2.1.getD i defaultDecor := rfl
  have wj : contextWire c j = c.2.2.1.getD j defaultDecor := rfl
  simp only [linkAt,laneOf,force_eq,getW,←wi,←wj,zN_full] at h
  generalize contextWire c i=a at *
  generalize contextWire c j=b at *
  change Option.rec false _ (fl (keyWord (bin op a.1 b.1)+(((c.2.2.1.map (fun w : Decor => w.1.toNat)).map kwN).sum -
    (cond ka 0 (keyWord a.1)) - (cond kb 0 (keyWord b.1)))))=true at h
  have tot : ((c.2.2.1.map (fun w : Decor => w.1.toNat)).map kwN).sum = (c.2.2.1.map (fun w : Decor => keyWord w.1)).sum := by
    rw [List.map_map]
    rfl
  rw [tot,←sum] at h
  have tag : keySet (choiceVal (movedChoice op a b) :: (delTwo c.2.2.1 a b ka kb).map Prod.fst) =
      keyWord (bin op a.1 b.1)+((delTwo c.2.2.1 a b ka kb).map (fun w : Decor => keyWord w.1)).sum := by
    rw [keySet_sum,List.map_cons,List.sum_cons,List.map_map]
    rfl
  rw [←tag] at h
  generalize keySet (choiceVal (movedChoice op a b) :: (delTwo c.2.2.1 a b ka kb).map Prod.fst)=t at h ⊢
  cases hf : fl t with
  | none => simp [hf] at h
  | some ys =>
    obtain ⟨xs,hx,rfl⟩ := hfl t ys hf
    rw [hf] at h
    simp only [forceMap_eq,List.map_id',Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,anyEq_iff,Nat.beq_eq,Bool.not_eq_true'] at h
    obtain ⟨h1,h2,h3⟩ := h
    have back {v : Sig} (hv : v.toNat ∈ xs.map BitVec.toNat) : v ∈ xs := by
      obtain ⟨w,hw,e⟩ := List.mem_map.mp hv
      exact BitVec.toNat_inj.mp e ▸ hw
    apply List.any_eq_true.mpr
    refine ⟨xs,hx,?_⟩
    simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq]
    constructor
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact back h1
      · obtain ⟨hw,va,vb⟩ := (kv v).mp hv
        obtain ⟨w,hm,rfl⟩ := List.mem_map.mp hw
        rcases h2 _ (List.mem_map_of_mem hm) with ⟨x,y⟩ | ⟨x,y⟩ | x
        · rcases va with va | va
          · exact absurd (BitVec.toNat_inj.mp y) va
          · simp [va] at x
        · rcases vb with vb | vb
          · exact absurd (BitVec.toNat_inj.mp y) vb
          · simp [vb] at x
        · exact back x
    · intro v hv
      rcases h3 _ (List.mem_map_of_mem hv) with x | ⟨⟨x,y⟩,m⟩
      · exact List.mem_cons.mpr (Or.inl (BitVec.toNat_inj.mp x))
      · refine List.mem_cons_of_mem _ ((kv v).mpr ⟨?_,?_,?_⟩)
        · obtain ⟨w,hw,e⟩ := List.mem_map.mp m
          exact BitVec.toNat_inj.mp e ▸ List.mem_map_of_mem hw
        · rcases x with x | x
          · exact Or.inr x
          · refine Or.inl fun e => ?_
            subst e
            simp at x
        · rcases y with x | x
          · exact Or.inr x
          · refine Or.inl fun e => ?_
            subst e
            simp at x
noncomputable def fallbackAt (fl : Nat → Option (List Nat)) (l : Lane) (i j op : Nat) (ka kb : Bool) : Bool :=
  or (and (and (Nat.ble (Nat.succ i) l.2.1) (and (Nat.ble (Nat.succ j) l.2.1) (and (Nat.ble (Nat.succ op) l.2.2.1) (not (Nat.beq i j)))))
    (or (l.2.2.2.1.any fun s => fastCost s i j op ka kb) (linkAt fl l i j op ka kb))) (checkAt l.1 i j op ka kb)
theorem fallback_sound {c : NodeContext} {fl i j op ka kb} (nd : (c.2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ xs ∈ c.2.2.2.2.2 tag, ys=xs.map BitVec.toNat)
    (h : fallbackAt fl (laneOf c) i j op ka kb=true) :
    checkAt c i j op ka kb=true := by
  simp only [fallbackAt,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ⟨⟨hi,hj,ho,hn⟩,h | h⟩ | h
  · have hi := Nat.ble_eq.mp hi
    have hj := Nat.ble_eq.mp hj
    have ho := Nat.ble_eq.mp ho
    change Nat.succ i ≤ c.2.2.1.length at hi
    change Nat.succ j ≤ c.2.2.1.length at hj
    change Nat.succ op ≤ cond c.2.2.2.1.2 4 2 at ho
    have al : allowedB c.2.2.2.1.2 op=true := by
      cases hu : c.2.2.2.1.2 <;> simp [hu] at ho <;> simp [allowedB] <;> omega
    have mem (t) (ht : t<c.2.2.1.length) : contextWire c t ∈ c.2.2.1 := by
      simp [contextWire,List.getD_eq_getElem?_getD,ht]
    obtain ⟨_,hm,ok⟩ := List.any_eq_true.mp h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    have hne := wire_ne nd hi hj (fun e => by simp [e] at hn)
    have closed := fastCost_good (mem i hi) (mem j hj) (fun e => hne (congrArg Prod.fst e)) al (fast_slow ok)
    have cut : c.2.2.2.2.1.any (fun p => scalarPoolCut c.2.2.2.1.2 p (c.1-1)
        ((delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst)
        (movedChoice op (contextWire c i) (contextWire c j)))=true :=
      List.any_eq_true.mpr ⟨p,hp,closed⟩
    simp only [checkAt,evalMove,closeChild,cut,Bool.or_true]
    repeat' split
    all_goals rfl
  · have cut := link_sound nd hfl (Nat.ble_eq.mp hi) (Nat.ble_eq.mp hj) (fun e => by simp [e] at hn) h
    simp only [checkAt,evalMove,closeChild,cut,Bool.true_or]
    repeat' split
    all_goals rfl
  · exact h
def swapIdx (v t : Nat) : Nat := cond (Nat.beq t (v &&& 15)) (v >>> 4) (cond (Nat.beq t (v >>> 4)) (v &&& 15) t)
def validSwap (v : Nat) : Bool := and (Nat.ble ((v &&& 15)+1) (v >>> 4)) (Nat.ble ((v >>> 4)+1) 9)
set_option maxRecDepth 8192 in
theorem swap_table : ∀ v : Fin 144, validSwap v.val=true → ∀ t : Fin 9, swapIdx v.val t.val<9 ∧
    wordMove (swapRows v.val) (inputs.getD t.val zero) = inputs.getD (swapIdx v.val t.val) zero := by decide +kernel
theorem swap_input {v t : Nat} (hv : validSwap v=true) (ht : t<9) : swapIdx v t<9 ∧
    wordMove (swapRows v) (inputs.getD t zero) = inputs.getD (swapIdx v t) zero := by
  have lt : v<144 := by
    simp only [validSwap,Bool.and_eq_true,Nat.ble_eq,Nat.shiftRight_eq_div_pow] at hv
    omega
  exact swap_table ⟨v,lt⟩ hv ⟨t,ht⟩
def idxOf (perm : List Nat) (t : Nat) : Nat := perm.foldl (fun t v => swapIdx v t) t
theorem idx_move {perm : List Nat} (ok : perm.all validSwap=true) {t : Nat} (ht : t<9) :
    movedWord (perm.map swapRows).reverse (inputs.getD t zero) = inputs.getD (idxOf perm t) zero := by
  rw [movedWord,List.foldr_reverse,List.foldl_map]
  induction perm generalizing t with
  | nil => rfl
  | cons v perm ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨lt,e⟩ := swap_input ok.1 ht
    rw [List.foldl_cons,e,ih ok.2 lt]
    rfl
noncomputable def decodeN : Nat → Nat → List Nat → List Nat
  | 0,_,ws => ws
  | n+1,bits,ws => force (zN ((bits >>> 8) &&& 3) (ws.getD (bits &&& 15) 0) (ws.getD ((bits >>> 4) &&& 15) 0))
      fun z => decodeN n (bits >>> 10) (ws++[z])
theorem decodeN_eq (F : Sig → Nat) (F0 : F zero=0) (Fb : ∀ op a b, F (bin op a b)=zN op (F a) (F b))
    (n bits : Nat) (ds : List Decor) :
    (decodeBank n bits ds).map (fun w => F w.1) = decodeN n bits (ds.map fun w => F w.1) := by
  have gd (ds : List Decor) (i : Nat) : (ds.map fun w => F w.1).getD i 0 = F (ds.getD i defaultDecor).1 := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases ds[i]? with
    | none => exact F0.symm
    | some v => rfl
  induction n generalizing bits ds with
  | zero => rfl
  | succ n ih =>
    rw [decodeN,force_eq,decodeBank,ih,gd,gd,←Fb,List.map_append]
    rfl
theorem selectLive_map {α β : Type} (f : α → β) (bits : Nat) (ws : List α) :
    (selectLive bits ws).map f = selectLive bits (ws.map f) := by
  induction ws generalizing bits with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons,selectLive,selectLive]
    split
    · rw [List.map_cons,ih]
    · exact ih _
noncomputable def fastState (g : Forest) (k i : Nat) (perm : List Nat) : List Nat :=
  let raw := (selected g.mask).map fun e => (inputs.getD (idxOf perm e.1) zero).toNat
  let (_,depth,_,_,_,_,_,data) := g.levels k
  let len := 10*depth
  force (forestRecord (g.levels k) (selected g.mask).length i) fun rec =>
  selectLive (rec >>> len) (decodeN depth (rec &&& ((1 <<< len)-1)) raw)
theorem fastState_eq (g : Forest) (k i : Nat) {perm : List Nat} (ok : perm.all validSwap=true) :
    fastState g k i perm = ((stateSet g k i).map (movedWord (perm.map swapRows).reverse)).map BitVec.toNat := by
  let ms := (perm.map swapRows).reverse
  let F (a : Sig) : Nat := (movedWord ms a).toNat
  have F0 : F zero=0 := by
    change (movedWord ms zero).toNat=0
    rw [moved_eq_rename,(rename_constants _).1]
    simp [zero]
  have Fb (op a b) : F (bin op a b)=zN op (F a) (F b) := by
    change (movedWord ms (bin op a b)).toNat = zN op (movedWord ms a).toNat (movedWord ms b).toNat
    rw [zN_full,moved_eq_rename,rename_bin,moved_eq_rename,moved_eq_rename]
  have raw : (wiresOf g).map (fun w => F w.1) = (selected g.mask).map fun e => (inputs.getD (idxOf perm e.1) zero).toNat := by
    simp only [wiresOf,rawDecor,List.map_map]
    apply List.map_congr_left
    rintro ⟨j,a⟩ hm
    obtain ⟨hj,rfl⟩ := selected_entry hm
    exact congrArg BitVec.toNat (idx_move ok hj)
  have len : (wiresOf g).length = (selected g.mask).length := by simp [wiresOf,rawDecor]
  unfold fastState stateSet readNode
  rcases g.levels k with ⟨a,depth,b,c,d,e,f,data⟩
  simp only [force_eq,storedDepth,len]
  rw [List.map_map,List.map_map,selectLive_map,←raw,←decodeN_eq F F0 Fb]
  rfl
noncomputable def linkedFast (g : Forest) (k : Nat) (pair : Nat × Nat) : Option (List Nat) :=
  if pair.1 ≥ (g.levels k).1 then none else
    (g.autos[pair.2]?).bind fun perm => cond (perm.all validSwap) (some (fastState g k pair.1 perm)) none
noncomputable def flOf (g : Forest) (k : Nat) : Nat → Option (List Nat) := fun tag => (g.index k tag).bind (linkedFast g (k-1))
noncomputable def batchMove (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) (i j op : Nat) (ka kb : Bool) :=
  let (k,n,r,_,cov) := b
  let len := 1+(n-(if ka then 0 else 1)-(if kb then 0 else 1))
  if len>k then true else
    let a := laneWire b i
    let b' := laneWire b j
    let z := packedOp op a b'
    let mask := fullMarks r (takePacked cov (packedColumn (!u) a) (packedColumn (!u) b') ka kb ||| packedColumn (!u) z)
    onMarks (fun c => fallbackAt fl c i j op ka kb) mask xs

theorem batchMove_at {fl u} (k n) (xs : List NodeContext) {i j op : Nat} {ka kb}
    (hi : i<n) (hj : j<n) {q : Nat} (hq : q<xs.length)
    (budget : xs[q].1=k) (arity : xs[q].2.1=n) (mode : xs[q].2.2.2.1.2=u) (nd : (xs[q].2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat)
    (pass : batchMove fl u (makeBatch k n xs) (xs.map laneOf) i j op ka kb=true) :
    checkAt xs[q] i j op ka kb=true := by
  let len := 1+(n-(if ka then 0 else 1)-(if kb then 0 else 1))
  have eval : checkAt xs[q] i j op ka kb =
      if len>k then true else if combField xs[q] (!u) ka kb op i j != BitVec.allOnes 152 then true
      else if !properB (dbin op (contextWire xs[q] i) (contextWire xs[q] j)).1 ||
        xs[q].2.2.1.any (fun v => v.1==(dbin op (contextWire xs[q] i) (contextWire xs[q] j)).1)
      then true else closeChild u xs[q].2.2.2.2.1 xs[q].2.2.2.2.2 (k-1)
        ((delTwo xs[q].2.2.1 (contextWire xs[q] i) (contextWire xs[q] j) ka kb).map Prod.fst)
        (movedChoice op (contextWire xs[q] i) (contextWire xs[q] j)) := by
    simp only [checkAt,evalMove,budget,arity,mode,len,combField] <;> rfl
  by_cases small : len>k
  · simp [eval,small]
  · let r := units xs.length
    let a := laneWire (makeBatch k n xs) i
    let b := laneWire (makeBatch k n xs) j
    let cov := packedCov (fun c : NodeContext => c.2.2.2.1.1) xs
    change (if len>k then true else onMarks _ (fullMarks r
       (takePacked cov (packedColumn (!u) a) (packedColumn (!u) b) ka kb |||
        packedColumn (!u) (packedOp op a b))) (xs.map laneOf)) = true at pass
    rw [if_neg small] at pass
    have ca : a = _ := laneWire_at k n xs hi
    have cb : b = _ := laneWire_at k n xs hj
    dsimp only [r,cov] at pass
    rw [ca,cb,packed_op,packed_column,packed_column,packed_column,takePacked_ok,lanes_or] at pass
    by_cases hit : combField xs[q] (!u) ka kb op i j = BitVec.allOnes 152
    · apply fallback_sound nd hfl
      have m := marked_ok _ _ _ q (by simpa using hq) (by
        rw [mark_at _ _ _ hq]
        exact beq_iff_eq.mpr hit) pass
      simpa only [List.getElem_map] using m
    · rw [eval,if_neg small,if_pos (bne_iff_ne.mpr hit)]


noncomputable def batchPair (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) (i j op : Nat) :=
  let f := batchMove fl u b xs i j op
  f false false && f true false && f false true && f true true
noncomputable def batchRow (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) (i : Nat) (js : List Nat) :=
    js.all (fun j => (opsOf u).all (batchPair fl u b xs i j))
noncomputable def batchRows (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) : List Nat → Bool
  | [] => true
  | i::js => batchRow fl u b xs i js && batchRows fl u b xs js

theorem batchRows_at {fl u} (k n) (xs : List NodeContext) {q : Nat} (hq : q<xs.length)
    (budget : xs[q].1=k) (arity : xs[q].2.1=n) (mode : xs[q].2.2.2.1.2=u) (nd : (xs[q].2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat)
    (js : List Nat)
    (bounds : ∀ j ∈ js, j<n) (allRows : batchRows fl u (makeBatch k n xs) (xs.map laneOf) js=true) :
    testAll xs[q] (js.map (contextWire xs[q])) = true := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    simp only [batchRows,Bool.and_eq_true,batchRow,List.all_eq_true] at allRows
    simp only [List.map_cons,testAll,testRow,Bool.and_eq_true,List.all_eq_true,List.mem_map]
    have hi := bounds i List.mem_cons_self
    refine ⟨?_,ih (fun j hj => bounds j (List.mem_cons_of_mem _ hj)) allRows.2⟩
    rintro _ ⟨j,hj,rfl⟩ op hop
    have hj' := bounds j (List.mem_cons_of_mem _ hj)
    rw [mode] at hop
    have pass := allRows.1 j hj op hop
    have check := @batchMove_at fl u k n xs i j op
    simp only [batchPair,Bool.and_eq_true] at pass
    simp only [testPair,Bool.and_eq_true]
    exact ⟨⟨⟨check hi hj' hq budget arity mode nd hfl pass.1.1.1,check hi hj' hq budget arity mode nd hfl pass.1.1.2⟩,
      check hi hj' hq budget arity mode nd hfl pass.1.2⟩,check hi hj' hq budget arity mode nd hfl pass.2⟩

noncomputable def runBatch (fl : Nat → Option (List Nat)) (u : Bool) (k n : Nat) (xs : List NodeContext) :=
    batchRows fl u (makeBatch k n xs) (xs.map laneOf) (List.range n)
theorem runBatch_at {fl u k n} {xs : List NodeContext} {q} (hq : q<xs.length)
    (hb : xs[q].1=k) (ha : xs[q].2.1=n) (hm : xs[q].2.2.2.1.2=u) (nd : (xs[q].2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat)
    (hn : xs[q].2.2.1.length=n)
    (pass : runBatch fl u k n xs=true) : testAll xs[q] xs[q].2.2.1=true := by
  have all := batchRows_at k n xs hq hb ha hm nd hfl (List.range n) (fun _ => List.mem_range.mp) pass
  have eq : (List.range n).map (contextWire xs[q]) = xs[q].2.2.1 := by
    apply List.ext_getElem
    · simp [hn]
    · intro i h1 h2
      simp [contextWire,List.getD_eq_getElem?_getD,h2]
  rwa [eq] at all

def contextOf (g : Forest) (k i : Nat) : NodeContext :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let rules := (forestHints (g.levels k) raw.length i).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag => ((g.index k tag).bind (linkedSet g (k-1))).toList
  (k,ws.length,ws,preCov g.mode ws,rules,ls)


theorem flOf_ok (g : Forest) (k i tag : Nat) (ys) (h : flOf g k tag=some ys) :
    ∃ xs ∈ (contextOf g k i).2.2.2.2.2 tag, ys=xs.map BitVec.toNat := by
  change ∃ xs ∈ ((g.index k tag).bind (linkedSet g (k-1))).toList, _
  unfold flOf at h
  cases hp : g.index k tag with
  | none => simp [hp] at h
  | some pair =>
    simp only [hp,Option.bind_some,linkedFast] at h
    simp only [Option.bind_some,linkedSet]
    split at h
    · contradiction
    next v =>
      cases ha : g.autos[pair.2]? with
      | none => simp [ha] at h
      | some perm =>
        simp only [ha,Option.bind_some] at h
        cases hv : perm.all validSwap with
        | false => simp [hv] at h
        | true =>
          simp only [hv,cond_true,Option.some.injEq] at h
          refine ⟨(stateSet g (k-1) pair.1).map (movedWord (perm.map swapRows).reverse),?_,?_⟩
          · simp [v]
          · exact h.symm.trans (fastState_eq g _ _ hv)

def prelim (T : Sig) (c : NodeContext) :=
  let ws := c.2.2.1.map Prod.fst
  decide ws.Nodup && !(ws.contains T)
theorem from_context (g : Forest) (k i : Nat) :
    nodeVerified g k i = (prelim (targetOf g) (contextOf g k i) &&
      (if k=0 then true else testAll (contextOf g k i) (contextOf g k i).2.2.1)) := rfl

theorem makeBlock {g k start n} (h : ∀ (i : Nat), start ≤ i → i < start + n → nodeVerified g k i = true) :
    block g k start n=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [block,Bool.and_eq_true]
    exact ⟨h _ (by omega) (by omega),ih (fun i le lt => h i le (by omega))⟩

def contexts (g : Forest) (k start n : Nat) :=
  ((List.range n).map (start+·)).map (contextOf g k)
def header (g : Forest) (k start n ar : Nat) :=
  (contexts g k start n).all (fun c => c.2.1==ar && prelim (targetOf g) c)
noncomputable def rowCut (g : Forest) (k start n ar lo len : Nat) :=
  let xs := contexts g k start n
  let b := makeBatch k ar xs
  forceLanes xs fun ys => (List.range len).all (fun d =>
    let i := lo+d
    batchRow (flOf g k) g.mode b ys i (List.range' (i+1) (ar-(i+1))))
theorem rowCut_at {g k start n ar lo len} (h : rowCut g k start n ar lo len=true)
    (i : Nat) (l : lo ≤ i) (r : i < lo+len) :
    batchRow (flOf g k) g.mode (makeBatch k ar (contexts g k start n)) ((contexts g k start n).map laneOf)
      i (List.range' (i+1) (ar-(i+1)))=true := by
  simp only [rowCut,forceLanes_eq] at h
  have ha := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le l] using ha

theorem rowCut_merge {g k start n ar lo a b}
    (h : rowCut g k start n ar lo a=true) (t : rowCut g k start n ar (lo+a) b=true) :
    rowCut g k start n ar lo (a+b)=true := by
  simp only [rowCut,forceLanes_eq]
  apply List.all_eq_true.mpr
  intro j hj
  have jlt := List.mem_range.mp hj
  by_cases first : j<a
  · exact rowCut_at h (lo+j) (by omega) (by omega)
  · exact rowCut_at t (lo+j) (by omega) (by omega)

theorem cutsRun {g k start n ar} (h : rowCut g k start n ar 0 ar=true) :
    runBatch (flOf g k) g.mode k ar (contexts g k start n)=true := by
  let xs := contexts g k start n
  have go (lo num : Nat) (eq : lo+num=ar) :
      batchRows (flOf g k) g.mode (makeBatch k ar xs) (xs.map laneOf) (List.range' lo num)=true := by
    induction num generalizing lo with
    | zero => rfl
    | succ num ih =>
      simp only [List.range'_succ,batchRows,Bool.and_eq_true]
      refine ⟨?_,ih (lo+1) (by omega)⟩
      have ok := rowCut_at h lo (by omega) (by omega)
      simpa only [show ar-(lo+1)=num by omega] using ok
  unfold runBatch
  rw [List.range_eq_range']
  exact go 0 ar (by omega)

theorem cutsBlock {g k start n ar} (hd : header g k start n ar=true)
    (h : rowCut g k start n ar 0 ar=true) : block g k start n=true := by
  apply makeBlock
  intro i lo hi
  let xs := contexts g k start n
  have hm : contextOf g k i ∈ xs := by
    apply List.mem_map.mpr
    exact ⟨i,List.mem_map.mpr ⟨i-start,List.mem_range.mpr (by omega),by omega⟩,rfl⟩
  obtain ⟨q,hq,e⟩ := List.getElem_of_mem hm
  have one := List.all_eq_true.mp hd _ hm
  simp only [Bool.and_eq_true,beq_iff_eq] at one
  have hb : xs[q].1=k := by rw [e]; rfl
  have ha : xs[q].2.1=ar := e ▸ one.1
  have nd : (xs[q].2.2.1.map Prod.fst).Nodup := by
    have p := one.2
    simp only [prelim,Bool.and_eq_true,decide_eq_true_eq] at p
    rw [e]
    exact p.1
  have hfl : ∀ tag ys, flOf g k tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat := by
    rw [e]
    exact fun tag ys h => flOf_ok g k i tag ys h
  have hm : xs[q].2.2.2.1.2=g.mode := by rw [e]; rfl
  have hn : xs[q].2.2.1.length=ar := by rw [e]; exact one.1
  rw [from_context,Bool.and_eq_true]
  refine ⟨one.2,?_⟩
  split
  · rfl
  · exact e ▸ runBatch_at hq hb ha hm nd hfl hn (cutsRun h)

def boxes (g : Forest) (k start n ar lo num : Nat) : Nat → Prop
  | 0 => rowCut g k start n ar lo num=true
  | d+1 => boxes g k start n ar lo (num/2) d ∧ boxes g k start n ar (lo+num/2) (num-num/2) d
theorem boxesCut {g k start n ar lo num d} (h : boxes g k start n ar lo num d) :
    rowCut g k start n ar lo num=true := by
  induction d generalizing lo num with
  | zero => exact h
  | succ d ih =>
    have v := rowCut_merge (ih h.1) (ih h.2)
    simpa only [Nat.add_sub_of_le (Nat.div_le_self num 2)] using v

def cells (g : Forest) (k start n ar rows : Nat) : Nat → Prop
  | 0 => header g k start n ar=true ∧ boxes g k start n ar 0 ar rows
  | d+1 => cells g k start (n/2) ar rows d ∧ cells g k (start+n/2) (n-n/2) ar rows d
theorem cellsBlock {g k start n ar rows d} (h : cells g k start n ar rows d) :
    block g k start n=true := by
  induction d generalizing start n with
  | zero => exact cutsBlock h.1 (boxesCut h.2)
  | succ d ih =>
    have v := block_merge (ih h.1) (ih h.2)
    simpa only [Nat.add_sub_of_le (Nat.div_le_self n 2)] using v

def listPieces {α} (f : α → Bool) (xs : List α) : Nat → Prop
  | 0 => xs.all f=true
  | d+1 => listPieces f (xs.take (xs.length/2)) d ∧ listPieces f (xs.drop (xs.length/2)) d
theorem pieces_all {α f xs d} (h : @listPieces α f xs d) : xs.all f=true := by
  induction d generalizing xs with
  | zero => exact h
  | succ d ih =>
    have ap : ((xs.take (xs.length/2)) ++ (xs.drop (xs.length/2))).all f=true := by
      simp only [List.all_append,ih h.1,ih h.2,Bool.and_self]
    simpa only [List.take_append_drop] using ap
theorem slice_self {u} {raw : List Sig} {T : Sig} {L : Nat} (pT : proper T) (h : Lower u raw T L) :
    Slice u raw T one L := by
  refine ⟨id,raw,fun r => bit_one r,fun a ha => ?_,observe_proper pT,h⟩
  exact Or.inl (List.mem_map_of_mem ha)

theorem plainA {u} {m q cap : Nat} {prior : Nat → Nat} (low : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (e : (graphGoal q == graphGoal m && (varsX q == vars m) && (prior q == cap+1) && properB (graphGoal m) &&
      decide (vars m).Nodup && poolCut u one (cap+1) cap 0 (vars m) (vars m)) = true) :
    Impossible u (graphGoal m) cap (vars m).toFinset := by
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨⟨e1,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩ := e
  have h := low q
  rw [e1,e2,e3] at h
  exact poolCut_sound (slice_self (proper_of _ e4) h) [] rfl e5 e6

theorem cut_root {u} {m cap : Nat} {prior : Nat → Nat} {ws : List Sig}
    (low : ∀ q, Lower u (varsX q) (graphGoal q) (prior q)) (ci : ColumnInfo)
    (ok : colCheck m ci prior = true)
    (cut : (decide ws.Nodup && poolCut u (subcube ci.1 ci.2.1) ci.2.2.2.2 cap 0 (varsX (rawMask m ci)) ws)=true) :
    Impossible u (graphGoal m) cap ws.toFinset := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at cut
  exact poolCut_sound (col_sound ci prior low ok) [] rfl cut.1 cut.2

theorem index_root {u} {g : Forest} {m cap i : Nat} {prior : Nat → Nat} {ws : List Sig}
    (hm : g.mask=m) (hu : g.mode=u) (low : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g cap)
    (idx : indexedRoot g cap i ws = true) : Impossible u (graphGoal m) cap ws.toFinset := by
  subst hm
  subst hu
  exact root_index low geom blocks (Nat.le_refl _) idx

def essOK (m hints : Nat) : Bool :=
  let xs := graphPairs m hints
  properB (graphGoal m) && checkEssential (graphGoal m) (vars m) xs && (xs.map Prod.fst == vars m)
theorem plain_low {u} {m hints cap : Nat} (ok : essOK m hints = true)
    (a : Impossible u (graphGoal m) cap (vars m).toFinset) : Lower u (vars m) (graphGoal m) (cap+1) := by
  simp only [essOK,Bool.and_eq_true,beq_iff_eq] at ok
  apply lower_impossible (proper_of _ ok.1.1) (essential_plain ok.1.2).1 (essential_plain ok.1.2).2 _ a
  intro v hv
  apply essential_ok ok.1.2 v
  rw [ok.2]
  exact List.mem_toFinset.mpr hv



def target (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
def smallCircuit : Circuit := ⟨[⟨.or,[7,6]⟩,⟨.or,[4,3]⟩,⟨.or,[4,2]⟩,⟨.or,[3,0]⟩,⟨.or,[8,5]⟩,⟨.or,[8,0]⟩,⟨.or,[5,10]⟩,⟨.or,[12,9]⟩,⟨.and,[13,14]⟩,⟨.and,[15,1]⟩,⟨.and,[12,11]⟩,⟨.and,[4,2]⟩,⟨.or,[16,17]⟩,⟨.or,[20,18]⟩,⟨.or,[21,19]⟩], 22⟩

theorem witnessMonotone : ∀ g ∈ smallCircuit.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [smallCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr rfl,by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem witnessCorrect : ∀ x : Fin 8 → Bool, smallCircuit.eval (List.ofFn x) = target x := by
  decide +kernel

theorem witnessSize : smallCircuit.gates.length = 15 := rfl

theorem noNotReuse {gates : List Gate} (fit : ∀ g ∈ gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (h : ∀ g ∈ gates, g.op ≠ GateOp.not) :
    ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  obtain ⟨ops,arity⟩ := fit g hg
  refine ⟨?_,arity⟩
  rcases ops with a | b | c
  · exact Or.inl a
  · exact Or.inr b
  · exact (h g hg c).elim


def sevenInputs : List Sig := vars 255
def sampleSeven (r : Row) (i : Fin 8) : Bool := bit r (sevenInputs.getD i.val zero)
theorem sevenList : List.ofFn (fun i : Fin 8 => sevenInputs.getD i.val zero) = sevenInputs := rfl
theorem sevenSampled (r : Row) : List.ofFn (sampleSeven r) = sevenInputs.map (bit r) := by
  rw [←sevenList,List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sevenTable : ∀ r : Row, bit r graph = target (sampleSeven r) := by decide +kernel

theorem sevenEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates sevenInputs).getD i zero) =
      (C.wires (List.ofFn (sampleSeven r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sevenSampled]
  rfl

def lowRow (i : Fin 8) : Row := Fin.ofNat 512 (1 <<< ([2, 3, 0, 1, 0, 0, 0, 0] : List Nat).getD i.val 0)
def highRow (i : Fin 8) : Row := Fin.ofNat 512 ((1 <<< i.val) ||| (1 <<< ([2, 3, 0, 1, 0, 0, 0, 0] : List Nat).getD i.val 0))

set_option maxHeartbeats 1000000 in
theorem allSevenRequired :
    (∀ i : Fin 8, bit (lowRow i) graph ≠ bit (highRow i) graph) ∧
    (∀ i j : Fin 8, i ≠ j →
      bit (lowRow i) (sevenInputs.getD j.val zero) =
      bit (highRow i) (sevenInputs.getD j.val zero)) := by decide +kernel

theorem physicalSigned (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k sevenInputs.toFinset := by
  have goalEq : (execute C.gates sevenInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (sevenEval C legal C.output r).trans ((computes (sampleSeven r)).trans (sevenTable r).symm)
  have out := get_rep (u:=true) (execute C.gates sevenInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by decide +kernel
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=true) C.gates sevenInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : sevenInputs.all plainWord = true := by decide +kernel
  rw [nrm_map ns] at sub
  have idx (a : Sig) (ha : a ∈ sevenInputs) : ∃ i : Fin 8, sevenInputs.getD i.val zero = a := by
    rw [←sevenList] at ha
    exact List.mem_ofFn.mp ha
  have eq : S = sevenInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨i,rfl⟩ := idx a (List.mem_toFinset.mp ha)
      apply raw_required run sevenInputs (sevenInputs.getD i.val zero) sub (lowRow i) (highRow i)
        (allSevenRequired.1 i)
      intro v hv hn
      obtain ⟨j,rfl⟩ := idx v hv
      apply allSevenRequired.2 i j
      rintro rfl
      exact hn rfl
  exact ⟨k,hk,eq ▸ run⟩

theorem replaceShort 
    (lower : Impossible true graph 13 sevenInputs.toFinset) (gates : List Gate) (o : Nat)
    (fit : ∀ g ∈ gates, (g.op=GateOp.and ∨ g.op=GateOp.or ∨ g.op=GateOp.not) ∧ g.inputs.length≤2)
    (correct : ∀ x : Fin 8 → Bool, (Circuit.mk gates o).eval (List.ofFn x)=target x) :
    ∃ (gs : List Gate) (out : Nat), (∀ g ∈ gs, (g.op=GateOp.and ∨ g.op=GateOp.or) ∧ g.inputs.length≤2) ∧
       gs.length≤gates.length ∧ ∀ x : Fin 8 → Bool, (Circuit.mk gs out).eval (List.ofFn x)=target x := by
  classical
  by_cases big : 15 ≤ gates.length
  · exact ⟨smallCircuit.gates,smallCircuit.output,witnessMonotone,witnessSize.symm ▸ big,witnessCorrect⟩
  by_cases mono : ∀ g ∈ gates, g.op ≠ GateOp.not
  · exact ⟨gates,o,noNotReuse fit mono,Nat.le_refl _,correct⟩
  push Not at mono
  obtain ⟨g,hg,hop⟩ := mono
  have lt : gates.countP (fun q => !isNot q) < gates.length := by
    rcases Nat.lt_or_ge (gates.countP (fun q => !isNot q)) gates.length with h | h
    · exact h
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
      simp [isNot,hop] at eq
  have legal : PEqualNP.MetaComplexity.FanInTwo (Circuit.mk gates o) := by
    intro g hg
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using fit g hg
  obtain ⟨k,hk,run⟩ := physicalSigned (Circuit.mk gates o) legal correct
  change k ≤ gates.countP (fun q => !isNot q) at hk
  exact (lower k (by omega) run).elim
def g21Y : Array (Bits × Bits) := #[((bitLimbs [0x3ff63ff63ff63ff63f,0xf63ff63ff63ff63ff63f]),(bitLimbs [0x492049204920492049,0x20492049204920492049])),(0x0,0x0),((bitLimbs [0xc7fbc7fbc7fbc7fbc7,0xfbc7fbc7fbc7fbc7fbc7]),(bitLimbs [0x924092409240924092,0x40924092409240924092])),(0x0,0x0),((bitLimbs [0xf8fdf8fdf8fdf8fdf8,0xfdf8fdf8fdf8fdf8fdf8]),(bitLimbs [0x248124812481248124,0x81248124812481248124])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g21C : List ColumnInfo := []
def g21A : List (List Nat) := [[],[66],[32],[32,64],[64,32],[64]]
def g21D3 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7
def g21L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g21D3)
  | _ => emptyPacking
def g21I (_ _ : Nat) : Option (Nat × Nat) := none
def g21 : Forest := ⟨21,3,fun i => g21Y[i]?.getD (0,0),g21C,g21A,g21L,g21I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g21P3_0 : block g21 3 0 1=true := by
  apply cellsBlock (ar:=3) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g21B3 : block g21 3 0 1=true := g21P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g21T : checkedTables g21 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g21 0 0 0 = true)
  · exact (rfl : block g21 1 0 0 = true)
  · exact (rfl : block g21 2 0 0 = true)
  · exact g21B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g21G : graphValid g21 (boundsBefore []) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low21 : Lower true (varsX 21) (graphGoal 21) 4 := lower_forest (g:=g21) (i:=0) (hints:=2) (before_sound [] baseKnown) g21G g21T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K21 := extendKnown [] 4 [(21,[]),(42,[16,50,84]),(69,[100,84]),(74,[16,50,100,84]),(81,[66,50,99,83]),(82,[16,66,50,99,83]),(84,[32,16,65,49,99,83]),(97,[82,50,100]),(98,[16,82,50,100]),(104,[48,16,82,100])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V21 : Known true K21 := extend_ok (m:=21) baseKnown low21 (by decide +kernel)
def g23Y : Array (Bits × Bits) := #[((bitLimbs [0xfdf00fff81fc7e3ffb,0xe01fff03f8fc7ff7c03f]),(bitLimbs [0x45c09245142904808b,0x81248a28520901170249])),((bitLimbs [0xe6a8703ffe007fc7cd,0x50e07ffc00ff8f9aa1c0]),(bitLimbs [0x96a9b6d618b228112d,0x536dac316450225aa6db])),((bitLimbs [0xfbb781ffffff8007f7,0x6f03ffffff000feede07]),(bitLimbs [0x235249820c0312204,0x6a49304180624408d492])),(0x0,0x0),((bitLimbs [0x64ffe3ffffffff80c,0x9ffc7ffffffff0193ff8]),(bitLimbs [0x249204100400400,0x4924082008008000924])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g23C : List ColumnInfo := [(2,0,21,0,4)]
def g23A : List (List Nat) := [[],[32]]
def g23D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
def g23L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g23D4)
  | _ => emptyPacking
def g23I (_ _ : Nat) : Option (Nat × Nat) := none
def g23 : Forest := ⟨23,4,fun i => g23Y[i]?.getD (0,0),g23C,g23A,g23L,g23I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g23P4_0 : block g23 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g23B4 : block g23 4 0 1=true := g23P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g23T : checkedTables g23 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g23 0 0 0 = true)
  · exact (rfl : block g23 1 0 0 = true)
  · exact (rfl : block g23 2 0 0 = true)
  · exact (rfl : block g23 3 0 0 = true)
  · exact g23B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g23G : graphValid g23 (boundsBefore K21) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low23 : Lower true (varsX 23) (graphGoal 23) 5 := lower_forest (g:=g23) (i:=0) (hints:=66) (before_sound K21 V21) g23G g23T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K23 := extendKnown K21 5 [(23,[]),(43,[16,50,84]),(53,[32,81,64,49]),(58,[48,65,82]),(71,[100,84]),(75,[16,50,100,84]),(77,[49,100,84]),(78,[16,32,48,100,84]),(89,[49,66,98,82]),(92,[32,49,64,16,97,81]),(102,[16,32,80,48,100]),(108,[48,33,81,100]),(116,[32,81,64,48,99]),(120,[48,65,82,97,33])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V23 : Known true K23 := extend_ok (m:=23) V21 low23 (by decide +kernel)
def g27Y : Array (Bits × Bits) := #[((bitLimbs [0x2fc38ff01fff1ff02,0xfc38ff01fff1ff02fc38]),(bitLimbs [0x42ccdb2a5451240242,0xccdb2a5451240242ccdb])),((bitLimbs [0xfdcbc7fffe07fe3ffd,0xcbc7fffe07fe3ffdcbc7]),(bitLimbs [0x1448490c1860408414,0x48490c18604084144849])),(0x0,0x0),((bitLimbs [0xece607fffff8003fec,0xe607fffff8003fece607]),(bitLimbs [0x8a7b6b06085892808,0xa7b6b06085892808a7b6])),((bitLimbs [0x1b3df8ffffffffc01b,0x3df8ffffffffc01b3df8]),(bitLimbs [0x893124c08106003089,0x3124c081060030893124])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g27C : List ColumnInfo := []
def g27A : List (List Nat) := [[],[48,65]]
def g27D3 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xf
def g27L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g27D3)
  | _ => emptyPacking
def g27I (_ _ : Nat) : Option (Nat × Nat) := none
def g27 : Forest := ⟨27,3,fun i => g27Y[i]?.getD (0,0),g27C,g27A,g27L,g27I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g27P3_0 : block g27 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g27B3 : block g27 3 0 1=true := g27P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g27T : checkedTables g27 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g27 0 0 0 = true)
  · exact (rfl : block g27 1 0 0 = true)
  · exact (rfl : block g27 2 0 0 = true)
  · exact g27B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g27G : graphValid g27 (boundsBefore K23) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low27 : Lower true (varsX 27) (graphGoal 27) 4 := lower_forest (g:=g27) (i:=0) (hints:=4148) (before_sound K23 V23) g27G g27T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K27 := extendKnown K23 4 [(27,[]),(30,[32]),(39,[16,50,84]),(45,[32,81,16,64]),(54,[32,83]),(57,[48,16,33,66,82])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V27 : Known true K27 := extend_ok (m:=27) V23 low27 (by decide +kernel)
def g83Y : Array (Bits × Bits) := #[((bitLimbs [0xfe7d01c7fc0fc7cfe7,0xd01c7fc0fc7cfe7d01c7]),(bitLimbs [0x51d124928a290a051,0xd124928a290a051d1249])),((bitLimbs [0x3f8b8e38fff007f3f8,0xb8e38fff007f3f8b8e38]),(bitLimbs [0x884b924930c3210884,0xb924930c3210884b9249])),(0x0,0x0),(0x0,0x0),((bitLimbs [0x3fe7703ffffff803fe,0x7703ffffff803fe7703f]),(bitLimbs [0x100024924104020100,0x2492410402010002492])),(0x0,0x0),((bitLimbs [0xc018ffc0fffffffc01,0x8ffc0fffffffc018ffc0]),(bitLimbs [0x200049248208040200,0x4924820804020004924])),(0x0,0x0),(0x0,0x0)]
def g83C : List ColumnInfo := [(1,0,82,0,4)]
def g83A : List (List Nat) := [[],[100],[16],[16,100]]
def g83D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
def g83L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g83D4)
  | _ => emptyPacking
def g83I (_ _ : Nat) : Option (Nat × Nat) := none
def g83 : Forest := ⟨83,4,fun i => g83Y[i]?.getD (0,0),g83C,g83A,g83L,g83I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g83P4_0 : block g83 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g83B4 : block g83 4 0 1=true := g83P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g83T : checkedTables g83 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g83 0 0 0 = true)
  · exact (rfl : block g83 1 0 0 = true)
  · exact (rfl : block g83 2 0 0 = true)
  · exact (rfl : block g83 3 0 0 = true)
  · exact g83B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g83G : graphValid g83 (boundsBefore K27) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low83 : Lower true (varsX 83) (graphGoal 83) 5 := lower_forest (g:=g83) (i:=0) (hints:=68) (before_sound K27 V27) g83G g83T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K83 := extendKnown K27 5 [(83,[]),(86,[16,32]),(90,[48,65,32]),(99,[84]),(101,[32,81,16,64]),(113,[64,81,33,50]),(114,[64,81,32,50,49])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V83 : Known true K83 := extend_ok (m:=83) V27 low83 (by decide +kernel)
def g85Y : Array (Bits × Bits) := #[((bitLimbs [0xdf7ec03c3ffe0fbefd,0x80787ffc1f7dfb00f0ff]),(bitLimbs [0x820404444444210408,0x8888888420810111111])),(0x0,0x0),((bitLimbs [0x1fbf43c3c3fff03f7e,0x878787ffe07efd0f0f0f]),(bitLimbs [0x40808888888420810,0x11111110841020222222])),(0x0,0x0),((bitLimbs [0xe03fbc03fc3fffc07f,0x7807f87fff80fef00ff0]),(bitLimbs [0x81011111110841020,0x22222221082040444444])),(0x0,0x0),((bitLimbs [0xffc03ffc003fffff80,0x7ff8007fffff00fff000]),(bitLimbs [0x102022222221082040,0x44444442104080888888])),(0x0,0x0),(0x0,0x0)]
def g85C : List ColumnInfo := [(1,0,84,0,4),(4,0,81,0,4),(16,0,69,0,4),(64,0,21,0,4)]
def g85A : List (List Nat) := [[],[100],[66],[66,98],[98,66],[98],[32],[32,100],[32,64],[32,64,96],[32,96,64],[32,96],[64,32],[64,32,98],[64],[64,96],[64,98],[64,98,32],[96,32,66],[96,32],[96,64],[96],[96,66,32],[96,66]]
def g85D3 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [32808,0x23ea6a1221e12148110])
def g85D4 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x609085870,0x2fd0910bd42443e48110])
def g85H4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xe8
def g85D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xd1027d10
def g85H5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x69584007236,0x2e0000046b0c004])
def g85D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3904f
def g85H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [245760,0x681d00082002442a])
def g85L : Nat → Packing
  | 3 => (2,3,2,0,0,5,0,g85D3)
  | 4 => (3,2,2,0,0,5,0,g85D4)
  | 5 => (1,1,2,0,0,0,0,g85D5)
  | 6 => (1,0,2,0,0,0,0,g85D6)
  | _ => emptyPacking
def g85I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 2 0 5 1 0 g85H4
  | 5 => lookupWord 2 13 3 9 2 3 g85H5
  | 6 => lookupWord 1 11 0 9 0 5 g85H6
  | _ => fun _ => none
def g85 : Forest := ⟨85,6,fun i => g85Y[i]?.getD (0,0),g85C,g85A,g85L,g85I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85P3_0 : block g85 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g85B3 : block g85 3 0 2=true := g85P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85P4_0 : block g85 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g85B4 : block g85 4 0 3=true := g85P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85P5_0 : block g85 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g85B5 : block g85 5 0 1=true := g85P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85P6_0 : block g85 6 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g85B6 : block g85 6 0 1=true := g85P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85T : checkedTables g85 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g85 0 0 0 = true)
  · exact (rfl : block g85 1 0 0 = true)
  · exact (rfl : block g85 2 0 0 = true)
  · exact g85B3
  · exact g85B4
  · exact g85B5
  · exact g85B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85G : graphValid g85 (boundsBefore K83) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low85 : Lower true (varsX 85) (graphGoal 85) 7 := lower_forest (g:=g85) (i:=0) (hints:=2) (before_sound K83 V83) g85G g85T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K85 := extendKnown K83 7 [(85,[]),(106,[16,50,84])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V85 : Known true K85 := extend_ok (m:=85) V83 low85 (by decide +kernel)
def g31Y : Array (Bits × Bits) := #[((bitLimbs [0xf003ff87fe1fffc01f,0xfff87fffe474a4007c1f]),(bitLimbs [0xa12845108440228940,0xa01108826014a45294a5])),((bitLimbs [0xfffc0007ffe1ffffe0,0xfffffc0335be20f83e0]),(bitLimbs [0xc030162028040b0182,0xc0a00108225922318c63])),((bitLimbs [0xfffffff80001ffffff,0xf0007ffccfd11df0001f]),(bitLimbs [0x240980130884c0203,0x2c2120087c108a5294a])),((bitLimbs [33554431,0xffff80004d2fe80003e0]),(bitLimbs [0xb82e045c111702c14,0xb005c104d26c9ce739c])),((bitLimbs [0xfffffffffffe000000,0x33aa61bfffc00]),(bitLimbs [0xc0300060001803018,0xc046021182211084210])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g31C : List ColumnInfo := [(0,8,21,2,5),(8,0,23,0,5),(2,8,21,0,4),(1,0,30,0,4),(4,0,27,0,4)]
def g31A : List (List Nat) := [[],[32]]
def g31D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x5bd4940
def g31D5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [8210,0x260d140ff40fd40fd20])
def g31H5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1
def g31D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x18d09f
def g31H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [855,0x200000000000000a9b58])
def g31L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g31D4)
  | 5 => (3,1,3,0,0,5,0,g31D5)
  | 6 => (1,0,3,0,0,0,0,g31D6)
  | _ => emptyPacking
def g31I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g31H5
  | 6 => lookupWord 1 19 0 7 2 1 g31H6
  | _ => fun _ => none
def g31 : Forest := ⟨31,6,fun i => g31Y[i]?.getD (0,0),g31C,g31A,g31L,g31I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P4_0 : block g31 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B4 : block g31 4 0 1=true := g31P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P5_0 : block g31 5 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B5 : block g31 5 0 3=true := g31P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P6_0 : block g31 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B6 : block g31 6 0 1=true := g31P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31T : checkedTables g31 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g31 0 0 0 = true)
  · exact (rfl : block g31 1 0 0 = true)
  · exact (rfl : block g31 2 0 0 = true)
  · exact (rfl : block g31 3 0 0 = true)
  · exact g31B4
  · exact g31B5
  · exact g31B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31G : graphValid g31 (boundsBefore K85) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low31 : Lower true (varsX 31) (graphGoal 31) 7 := lower_forest (g:=g31) (i:=0) (hints:=4146) (before_sound K85 V85) g31G g31T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K31 := extendKnown K85 7 [(31,[]),(47,[16,50,84]),(61,[32,81,64]),(62,[48,65,82,32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V31 : Known true K31 := extend_ok (m:=31) V85 low31 (by decide +kernel)
def g55Y : Array (Bits × Bits) := #[((bitLimbs [0xff00ffffc3fff007fe,0x1ff0fffff85e060f00ff]),(bitLimbs [0xa0a05008800a05014,0x40220020980602111111])),((bitLimbs [0xffff007ffc3ffff800,0x1fff0ff01cb4b9f00f00]),(bitLimbs [0x2c0c16050082c06058,0x81402042189431333333])),((bitLimbs [0xffffff80003fffffff,0xe0000fff23b56600f00f]),(bitLimbs [0x301018261113048260,0x984448021b064666666])),(0x0,0x0),((bitLimbs [0x3fffffff,0xfffff000134bf800fff0]),(bitLimbs [0x40a0a0482224090480,0x12000904024988888888])),((bitLimbs [0xffffffffffc0000000,0xcea8c5ff0000]),(bitLimbs [0x80c0c07000380e0701,0x1c088e084628c4cccccc])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g55C : List ColumnInfo := [(2,0,53,0,5)]
def g55A : List (List Nat) := [[],[64,81]]
def g55D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g55L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g55D5)
  | _ => emptyPacking
def g55I (_ _ : Nat) : Option (Nat × Nat) := none
def g55 : Forest := ⟨55,5,fun i => g55Y[i]?.getD (0,0),g55C,g55A,g55L,g55I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P5_0 : block g55 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g55B5 : block g55 5 0 1=true := g55P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55T : checkedTables g55 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g55 0 0 0 = true)
  · exact (rfl : block g55 1 0 0 = true)
  · exact (rfl : block g55 2 0 0 = true)
  · exact (rfl : block g55 3 0 0 = true)
  · exact (rfl : block g55 4 0 0 = true)
  · exact g55B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55G : graphValid g55 (boundsBefore K31) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low55 : Lower true (varsX 55) (graphGoal 55) 6 := lower_forest (g:=g55) (i:=0) (hints:=66) (before_sound K31 V31) g55G g55T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K55 := extendKnown K31 6 [(55,[]),(59,[16,50,84])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V55 : Known true K55 := extend_ok (m:=55) V31 low55 (by decide +kernel)
def g79Y : Array (Bits × Bits) := #[((bitLimbs [0xffc01ff87fc3fff00,0xffff1ffed2e680007c1f]),(bitLimbs [0x222894451108808a4a,0xa02444252268a5294a5])),((bitLimbs [0xffffe0007ffc3ffff,0xffffe11773400f83e0]),(bitLimbs [0x40b018162050082c0c,0x2c140089146346318c63])),((bitLimbs [0xffffffff80003ffff,0xff001ffce8f541f0001f]),(bitLimbs [0x84c120980261113010,0x30588900a8d154a5294a])),((bitLimbs [0xf0000000000003ffff,0xffffe0005f98fe0003e0]),(bitLimbs [0x701c0e0438221c060,0x40600e104b9898c6318c])),(0x0,0x0),(0x0,0x0),((bitLimbs [0xfffffffffffffc0000,0x3280bbffffc00]),(bitLimbs [0x80201000400020080,0x80801000000021084210])),(0x0,0x0),(0x0,0x0)]
def g79C : List ColumnInfo := [(1,0,78,0,5),(2,0,77,0,5),(4,0,75,0,5),(8,0,71,0,5),(5,0,74,0,4),(10,0,69,0,4)]
def g79A : List (List Nat) := [[],[49],[16,50],[16,32,48],[32],[32,49],[48,16,33],[48,33]]
def g79D4 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x31825f635474,0x9bd89544426d6215110])
def g79D5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0xc110204810001,0x882188201141080d176b,0xcc8d018160c02faa3a07,0xbd4940bfa8a81fb40502,0xfea8885f95110beaa221,0x7c54443f280885bd4940])
def g79H5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [2228400,0xe800d9000000b10000])
def g79D6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x3140cc503,0x540a0380ff40fd40fd10])
def g79H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x3d99500000289,0x78645a100071bc800000,0x18300000001c000000,0x309910020725c81002d3])
def g79D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1605f
def g79H7 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x3d00000120,0x6900000000000002,0xa20000000c0000040882,0x7e95999005c85540])
def g79L : Nat → Packing
  | 4 => (3,3,3,0,0,4,0,g79D4)
  | 5 => (10,2,3,0,0,7,0,g79D5)
  | 6 => (3,1,3,0,0,6,0,g79D6)
  | 7 => (1,0,3,0,0,0,0,g79D7)
  | _ => emptyPacking
def g79I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 13 0 8 2 2 g79H5
  | 6 => lookupWord 4 29 0 10 4 2 g79H6
  | 7 => lookupWord 3 31 3 9 2 3 g79H7
  | _ => fun _ => none
def g79 : Forest := ⟨79,7,fun i => g79Y[i]?.getD (0,0),g79C,g79A,g79L,g79I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P4_0 : block g79 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g79B4 : block g79 4 0 3=true := g79P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P5_0 : block g79 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P5_1 : block g79 5 1 9=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g79B5 : block g79 5 0 10=true := (@block_merge g79 5 0 1 9 g79P5_0 g79P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P6_0 : block g79 6 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g79B6 : block g79 6 0 3=true := g79P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P7_0 : block g79 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g79B7 : block g79 7 0 1=true := g79P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79T : checkedTables g79 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g79 0 0 0 = true)
  · exact (rfl : block g79 1 0 0 = true)
  · exact (rfl : block g79 2 0 0 = true)
  · exact (rfl : block g79 3 0 0 = true)
  · exact g79B4
  · exact g79B5
  · exact g79B6
  · exact g79B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79G : graphValid g79 (boundsBefore K55) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low79 : Lower true (varsX 79) (graphGoal 79) 8 := lower_forest (g:=g79) (i:=0) (hints:=4146) (before_sound K55 V55) g79G g79T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K79 := extendKnown K55 8 [(79,[]),(124,[32,49,64,81])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V79 : Known true K79 := extend_ok (m:=79) V55 low79 (by decide +kernel)
def g87Y : Array (Bits × Bits) := #[((bitLimbs [0xff0ff01fe3f8ffe0,0x3fc7f1ffd675000f00ff]),(bitLimbs [0xa0a20a14148120142,0x82902402163411111111])),((bitLimbs [0xff000fffe003ff1fff,0xc007fe3f317a00f00f00]),(bitLimbs [0x2c2c42c18590a04583,0xb214084b17a33333333])),((bitLimbs [0xffffffc001fff,0xfff8003fede10f00f00f]),(bitLimbs [0x303083020600c48604,0xc01890829c122222222])),(0x0,0x0),((bitLimbs [0xfffff0000000001fff,0xffffffc01388f000fff0]),(bitLimbs [0x404004040801000808,0x10020010000044444444])),(0x0,0x0),((bitLimbs [0xffffffffffffffe000,0x2816ffff0000]),(bitLimbs [0x808008081002001010,0x20040020000088888888])),(0x0,0x0),(0x0,0x0)]
def g87C : List ColumnInfo := [(2,0,85,0,7)]
def g87A : List (List Nat) := [[],[100],[32],[32,100]]
def g87D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g87L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g87D7)
  | _ => emptyPacking
def g87I (_ _ : Nat) : Option (Nat × Nat) := none
def g87 : Forest := ⟨87,7,fun i => g87Y[i]?.getD (0,0),g87C,g87A,g87L,g87I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g87P7_0 : block g87 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g87B7 : block g87 7 0 1=true := g87P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g87T : checkedTables g87 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g87 0 0 0 = true)
  · exact (rfl : block g87 1 0 0 = true)
  · exact (rfl : block g87 2 0 0 = true)
  · exact (rfl : block g87 3 0 0 = true)
  · exact (rfl : block g87 4 0 0 = true)
  · exact (rfl : block g87 5 0 0 = true)
  · exact (rfl : block g87 6 0 0 = true)
  · exact g87B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g87G : graphValid g87 (boundsBefore K79) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low87 : Lower true (varsX 87) (graphGoal 87) 8 := lower_forest (g:=g87) (i:=0) (hints:=66) (before_sound K79 V79) g87G g87T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K87 := extendKnown K79 8 [(87,[]),(117,[32,81,64,49]),(122,[48,65,82])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V87 : Known true K87 := extend_ok (m:=87) V79 low87 (by decide +kernel)
def g91Y : Array (Bits × Bits) := #[((bitLimbs [0xfe1ff007f87f87ffc0,0x3fff8ffc48be5000f0f0]),(bitLimbs [0x5442a1505109100a8a,0x85092009489a53333333])),((bitLimbs [0x1ffff8007ff87fff,0xc07ff1ffbb19600f0f0f]),(bitLimbs [0x1880c0606202010303,0x6020410290941111111])),(0x0,0x0),((bitLimbs [0x1fffffff80007fff,0xff8001ff941fb0f0000f]),(bitLimbs [0x610b0582802c222c0c,0x82c48a01416b6666666])),((bitLimbs [0xffe000000000007fff,0xfffffe000be4bf000ff0]),(bitLimbs [0x800c06030430443010,0x103000c20264a4444444])),(0x0,0x0),((bitLimbs [0xffffffffffffff8000,0x6442cffff000]),(bitLimbs [0x1008040040004020,0x20400100000008888888])),(0x0,0x0),(0x0,0x0)]
def g91C : List ColumnInfo := [(1,0,90,0,5),(2,0,89,0,5),(8,0,83,0,5),(16,0,75,0,5)]
def g91A : List (List Nat) := [[],[48,65]]
def g91D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x4689f
def g91L : Nat → Packing
  | 6 => (1,0,2,0,0,0,0,g91D6)
  | _ => emptyPacking
def g91I (_ _ : Nat) : Option (Nat × Nat) := none
def g91 : Forest := ⟨91,6,fun i => g91Y[i]?.getD (0,0),g91C,g91A,g91L,g91I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91P6_0 : block g91 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g91B6 : block g91 6 0 1=true := g91P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91T : checkedTables g91 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g91 0 0 0 = true)
  · exact (rfl : block g91 1 0 0 = true)
  · exact (rfl : block g91 2 0 0 = true)
  · exact (rfl : block g91 3 0 0 = true)
  · exact (rfl : block g91 4 0 0 = true)
  · exact (rfl : block g91 5 0 0 = true)
  · exact g91B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91G : graphValid g91 (boundsBefore K87) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low91 : Lower true (varsX 91) (graphGoal 91) 7 := lower_forest (g:=g91) (i:=0) (hints:=4148) (before_sound K87 V87) g91G g91T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K91 := extendKnown K87 7 [(91,[]),(94,[32]),(103,[16,50,84]),(109,[32,81,16,64]),(118,[32,83]),(121,[48,16,33,66,82])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V91 : Known true K91 := extend_ok (m:=91) V87 low91 (by decide +kernel)
def g93Y : Array (Bits × Bits) := #[((bitLimbs [0xfe1ff00ff0ff87ffc0,0x7fff8fffdcb91000f0ff]),(bitLimbs [0x244121202209100489,0x20920084c8901111111])),(0x0,0x0),((bitLimbs [0x1ffff000fff87fff,0x80fff1ffb31f200f0f0f]),(bitLimbs [0x488240414412010902,0x14120410311602222222])),((bitLimbs [0x1fffffff00007fff,0xff0001fc0c1ef0f00000]),(bitLimbs [0x710b8585805c222e0c,0x185c48a10c1ef7777777])),((bitLimbs [0xffe000000000007fff,0xfffffe000be4bf000ff0]),(bitLimbs [0x800c06060860443010,0x206000c20260b4444444])),(0x0,0x0),((bitLimbs [0xffffffffffffff8000,0x6442cffff000]),(bitLimbs [0x1008080080004020,0x40800100000008888888])),(0x0,0x0),(0x0,0x0)]
def g93C : List ColumnInfo := [(8,0,85,0,7)]
def g93A : List (List Nat) := [[],[66],[32],[32,64],[64,32],[64]]
def g93D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g93L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g93D7)
  | _ => emptyPacking
def g93I (_ _ : Nat) : Option (Nat × Nat) := none
def g93 : Forest := ⟨93,7,fun i => g93Y[i]?.getD (0,0),g93C,g93A,g93L,g93I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g93P7_0 : block g93 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g93B7 : block g93 7 0 1=true := g93P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g93T : checkedTables g93 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g93 0 0 0 = true)
  · exact (rfl : block g93 1 0 0 = true)
  · exact (rfl : block g93 2 0 0 = true)
  · exact (rfl : block g93 3 0 0 = true)
  · exact (rfl : block g93 4 0 0 = true)
  · exact (rfl : block g93 5 0 0 = true)
  · exact (rfl : block g93 6 0 0 = true)
  · exact g93B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g93G : graphValid g93 (boundsBefore K91) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low93 : Lower true (varsX 93) (graphGoal 93) 8 := lower_forest (g:=g93) (i:=0) (hints:=24578) (before_sound K91 V91) g93G g93T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K93 := extendKnown K91 8 [(93,[]),(110,[16,50,84])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V93 : Known true K93 := extend_ok (m:=93) V91 low93 (by decide +kernel)
def g115Y : Array (Bits × Bits) := #[((bitLimbs [0x1fe1fe01fe1fc3ffc,0x7ffe3ff1ecd460071c7]),(bitLimbs [0x141441414144088028,0x50a04802424506249249])),((bitLimbs [0xfe001fffe001ffc3ff,0xf80ffc7fe17493038e38]),(bitLimbs [0x181881818188100830,0x60c08104095412249249])),(0x0,0x0),(0x0,0x0),((bitLimbs [0x1ffffffe0003ff,0xfff0007ffcc2f51c003f]),(bitLimbs [0xa0a10a0a0a00a11140,0x810512280082e1492492])),((bitLimbs [0xffffe00000000003ff,0xffffff80003b4be00fc0]),(bitLimbs [0xc0c00c0c0c10c22181,0x2060030902a49492492])),((bitLimbs [0xfffffffffffffffc00,0x30628fff000]),(bitLimbs [0x10010101001000202,0x4080040000000924924])),(0x0,0x0),(0x0,0x0)]
def g115C : List ColumnInfo := [(1,0,114,0,5)]
def g115A : List (List Nat) := [[],[84],[16],[16,84],[64,81],[64,81,16],[80,65,16],[80,65]]
def g115D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g115L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g115D5)
  | _ => emptyPacking
def g115I (_ _ : Nat) : Option (Nat × Nat) := none
def g115 : Forest := ⟨115,5,fun i => g115Y[i]?.getD (0,0),g115C,g115A,g115L,g115I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g115P5_0 : block g115 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g115B5 : block g115 5 0 1=true := g115P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g115T : checkedTables g115 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g115 0 0 0 = true)
  · exact (rfl : block g115 1 0 0 = true)
  · exact (rfl : block g115 2 0 0 = true)
  · exact (rfl : block g115 3 0 0 = true)
  · exact (rfl : block g115 4 0 0 = true)
  · exact g115B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g115G : graphValid g115 (boundsBefore K93) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low115 : Lower true (varsX 115) (graphGoal 115) 6 := lower_forest (g:=g115) (i:=0) (hints:=68) (before_sound K93 V93) g115G g115T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K115 := extendKnown K93 6 [(115,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V115 : Known true K115 := extend_ok (m:=115) V93 low115 (by decide +kernel)
def g63Y : Array (Bits × Bits) := #[((bitLimbs [0x3fffffc1ffff72ac9,0x182ea80003f8001fc07f]),(bitLimbs [0x280280084044032080,0x180ca80a142850a14285])),((bitLimbs [0xfc003ffffffe03d528,0x15d8c201fc000fe03f80]),(bitLimbs [0x300b00500008235028,0x150840060c183060c183])),((bitLimbs [0xffffc0001ffffad8ce,0x83211e000007f000007f]),(bitLimbs [0x410c1160889000d84e,0x81201654a952a54a952a])),((bitLimbs [0xffffffffe0000804f6,0x691ab3fe000000003f80]),(bitLimbs [0x8050058002e04804c4,0x2812b33870e1c3870e1c])),((bitLimbs [595729,0xa28774000007ffffc000]),(bitLimbs [0x26026011300880711,0x228300a142850a142850])),((bitLimbs [321815,0x7e4005fffff800000000]),(bitLimbs [0x38038021c01048913,0x424004c183060c183060])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g63C : List ColumnInfo := [(1,0,62,0,7),(2,0,61,0,7),(16,0,47,0,7),(32,0,31,0,7),(0,4,42,17,6),(4,0,59,0,6)]
def g63A : List (List Nat) := [[],[16,50,84],[64,81],[80,65,50]]
def g63D8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x2c6881bf
def g63L : Nat → Packing
  | 8 => (1,0,3,0,0,0,0,g63D8)
  | _ => emptyPacking
def g63I (_ _ : Nat) : Option (Nat × Nat) := none
def g63 : Forest := ⟨63,8,fun i => g63Y[i]?.getD (0,0),g63C,g63A,g63L,g63I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_0 : block g63 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B8 : block g63 8 0 1=true := g63P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63T : checkedTables g63 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g63 0 0 0 = true)
  · exact (rfl : block g63 1 0 0 = true)
  · exact (rfl : block g63 2 0 0 = true)
  · exact (rfl : block g63 3 0 0 = true)
  · exact (rfl : block g63 4 0 0 = true)
  · exact (rfl : block g63 5 0 0 = true)
  · exact (rfl : block g63 6 0 0 = true)
  · exact (rfl : block g63 7 0 0 = true)
  · exact g63B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63G : graphValid g63 (boundsBefore K115) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low63 : Lower true (varsX 63) (graphGoal 63) 9 := lower_forest (g:=g63) (i:=0) (hints:=4146) (before_sound K115 V115) g63G g63T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K63 := extendKnown K115 9 [(63,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V63 : Known true K63 := extend_ok (m:=63) V115 low63 (by decide +kernel)
def g95Y : Array (Bits × Bits) := #[((bitLimbs [0xff801ffffe1fff9ae2,0x181cf000000fc003f03f]),(bitLimbs [0x450940500441101ac2,0x800f145145145145145])),((bitLimbs [0xffffe007fffff8390b,0xb483500003f000fc0fc0]),(bitLimbs [0x160181602800213803,0xb40140c30c30c30c30c3])),((bitLimbs [0xfffffff8001fffd03d,0x39712000fc003f00003f]),(bitLimbs [0x98020180b082400039,0x3171028a28a28a28a28a])),((bitLimbs [0xffffffffffe000462a,0x8bc7903f000000000fc0]),(bitLimbs [0xe02c0a02c00b824628,0xbc6971c71c71c71c71c])),((bitLimbs [18820,0x67ac8fc000003ffff000]),(bitLimbs [0x300c03010c044104,0x428c0410410410410410])),(0x0,0x0),((bitLimbs [9809,0x42404fffffffc0000000]),(bitLimbs [0x4010040010000000,0x820820820820820])),(0x0,0x0),(0x0,0x0)]
def g95C : List ColumnInfo := [(2,0,93,0,8),(8,0,87,0,8),(16,0,79,0,8),(1,0,94,0,7),(4,0,91,0,7),(64,0,31,0,7),(5,0,90,0,5),(65,0,30,0,4),(68,0,27,0,4)]
def g95A : List (List Nat) := [[],[32]]
def g95D6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [5,0xe3c1243e437695254120])
def g95D7 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x81c60d4c70c871,0x481c5c705328c82071b1,0xc32187c70572186ae8a5,0x42a00ff58950bfd8950d,0xf54950bf59520fe54120])
def g95H7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3
def g95D8 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x1e851c6121c,0xa38c2461a403faa1fd20])
def g95H8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x5871007000920094f300
def g95D9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x5431021bf
def g95H9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3c000a4000f000000
def g95L : Nat → Packing
  | 6 => (1,3,4,0,0,0,0,g95D6)
  | 7 => (5,2,4,0,0,8,0,g95D7)
  | 8 => (2,1,4,0,0,6,0,g95D8)
  | 9 => (1,0,4,0,0,0,0,g95D9)
  | _ => emptyPacking
def g95I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupWord 1 2 0 4 0 0 g95H7
  | 8 => lookupWord 1 11 0 8 3 1 g95H8
  | 9 => lookupWord 1 11 0 6 1 1 g95H9
  | _ => fun _ => none
def g95 : Forest := ⟨95,9,fun i => g95Y[i]?.getD (0,0),g95C,g95A,g95L,g95I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P6_0 : block g95 6 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B6 : block g95 6 0 1=true := g95P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P7_0 : block g95 7 0 4=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P7_4 : block g95 7 4 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B7 : block g95 7 0 5=true := (@block_merge g95 7 0 4 1 g95P7_0 g95P7_4)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P8_0 : block g95 8 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B8 : block g95 8 0 2=true := g95P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P9_0 : block g95 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B9 : block g95 9 0 1=true := g95P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95T : checkedTables g95 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g95 0 0 0 = true)
  · exact (rfl : block g95 1 0 0 = true)
  · exact (rfl : block g95 2 0 0 = true)
  · exact (rfl : block g95 3 0 0 = true)
  · exact (rfl : block g95 4 0 0 = true)
  · exact (rfl : block g95 5 0 0 = true)
  · exact g95B6
  · exact g95B7
  · exact g95B8
  · exact g95B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95G : graphValid g95 (boundsBefore K63) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low95 : Lower true (varsX 95) (graphGoal 95) 10 := lower_forest (g:=g95) (i:=0) (hints:=4146) (before_sound K63 V63) g95G g95T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K95 := extendKnown K63 10 [(95,[]),(111,[16,50,84]),(125,[32,81,64]),(126,[48,65,82,32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V95 : Known true K95 := extend_ok (m:=95) V63 low95 (by decide +kernel)
def g119Y : Array (Bits × Bits) := #[((bitLimbs [0xff003ff87fe1fffffa,0x261b1000007c1f003ff]),(bitLimbs [0xa02805100440020da,0x2011004210842108421])),((bitLimbs [0xffffc0007ffe1ff05d,0x3ccb008000f83e007c00]),(bitLimbs [0x2c0301620280404259,0x3c43000c6318c6318c63])),((bitLimbs [0xffffffff80001fff20,0xf4791e001f00000f801f]),(bitLimbs [0x302409801308848020,0xf4780218c6318c6318c6])),(0x0,0x0),((bitLimbs [0xffffffffffffe00010,0xab842f83e000000fffe0]),(bitLimbs [0x404812002400090400,0x1842da1084210842108])),((bitLimbs [14,0x11bac77c00003ff00000]),(bitLimbs [0x80701c0438110e0804,0x1b8c7318c6318c6318c])),((bitLimbs [193,0x4514407fffffc0000000]),(bitLimbs [0x8020004000100000,0x42108421084210])),(0x0,0x0),(0x0,0x0)]
def g119C : List ColumnInfo := [(2,0,117,0,8),(32,0,87,0,8),(34,0,85,0,7),(1,0,118,0,7),(16,0,103,0,7),(4,0,115,0,6),(64,0,55,0,6),(3,0,116,0,5),(5,0,114,0,5),(6,0,113,0,5),(17,0,102,0,5),(18,0,101,0,5),(20,0,99,0,5),(33,0,86,0,5),(48,0,71,0,5),(66,0,53,0,5),(96,0,23,0,5),(21,0,98,0,4),(35,0,84,0,4),(50,0,69,0,4),(65,0,54,0,4),(80,0,39,0,4)]
def g119A : List (List Nat) := [[],[64,81]]
def g119D4 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x5282000014a094a,0x81c6564cb0c056464e8,0x750d50442b2726c3a86a,0x822171193a154354110b,0x89caac6a1aa088760e49,0x7550d30442b232f32a86,0x9822139398595434c110])
def g119D5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x94100000000000006,0x82000000400000001302,0x295001003043840a440,0x40b4385830401340c212,0x822504000000480a1c48,0x10b8100000000220f3b9,0x1b9d9eb74fa1cde571f8,0x9bd5d2dd5facd4e9b47a,0xcca5914873d9bcc65ba,0xc5328a3d9d4de6931950,0x782d138843615078026d,0x60f74595109b7845db53,0x4427c6037654d109b784,0x5d95344279e097654d10,0x9f3805d953442dc60265,0x54d10e556558d53442e5,0x60e6550d10bb18099543,0x4426de1d6550d10bb385,0x5c1434436c5d57050d10,0x9b7845db524427c60376,0x549109b7845d95244275,0xe0d76549109f3805d952,0x442f8e097354110b7385,0x58d50443d458d5354110,0xdb28750d504436c61d43,0x54110f328550d50443cc,0x6154354110f917350d50,0x443e458d4354110f9153,0x50d50442dce156254110,0xf61625495044378e0975,0x4c1109f18799530442f4,0x60e654c110bb38459530,0x442f4e0d654c110f5265,0x54d30443d4595534c110,0xf926550d30443e459543,0x4c1109f18799720442f8,0x60a65c8110bb38459720,0x442f8e0965c8110f1153,0x50d50443645d5434c110])
def g119H5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0xc4001400019800032c40,0xccb748100132b8000012])
def g119D6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [6160,0x414106042010504181,0x3040c18f21083c0c843,0xf03082c0c224043c842,0xf04025210800f24082c,0x982142c0a0c4e0848347,0x24093cb8209030b0d849,0x830f21080242108249a0,0xc325430850282030b072,0x60e0c50208041c982432,0x625081c9020f07612410,0x1c9420725610f13130c2,0x6e1e01113801b844442,0x507e114123f030c326e1,0x1110b8351e0844526e,0x1001110038444307e114,0x11101f84984441407e11,0x111861c44307e1261110,0x501f844441400e111101,0xf8444307e12c0c501f84,0xb04422e8711131a626c3,0x182afe5eebc174ae25b6,0xb4160ab6556a914ca925,0x1ea1140a764d697126a4,0x246e8b10ea1241e810fa,0x9ea3b6730e09ba356680,0xca9822ee590ac9462664,0x80888fe1ce350628b213,0xe2303e86a0ae1101a826,0x260017bdc963543bdb8,0x2a4a85fb7054950ddee4,0xb2a61f654d504c37db82,0xca907eb7054920fd2a4a,0x82417d5ce65442fab94c,0xa887b77459510beee6b2,0xa217ddc965442fbbaac6,0x886f56558d10beaeda9a,0x21dd59753442fbbb2a68,0x85f57654d10eeccaa9a2,0x1dd59553443eab1aa688,0x7f17054d10f6aeca1a21,0xed99543443dab2a86885,0xf77558910deacab12217,0xd5db52442fbbb2a4885f,0x57654910fcac4a9221fc,0xdc152443f8b9aa0887f1,0x6354110fe2a6a8221fc5,0xc950443f8b12a0887f15,0x254110fe4ca98221fc59,0x530443f932e40887f165,0xc81109dee4b2a61d654d,0x504c3b4a92a0905f1709,0x9510b6ee8b2a217c5c35,0x3443d8b8286885f170d4,0x910be6e0a92217cdcd50,0x443b9a9aa08877153541,0x10f6286a8221dcd49504,0x43b8a92a0885f1754c11,0xfa2a6982217c5d72044,0x3f0a964088791434c110])
def g119H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x160dd678e5560024a,0x51a11e447574c0d3a,0xc34800000844882272bc,0x9ac7da7f518800060404,0x60002a00033a0010b60b,0xa27aa9cc48c00187ca98,0x9e00098641781924228a,0xb1a5e0a0001218900087,0x10c800000003a979a020,0xa1ce352962f06e6a800a,0x440401c00c010211400d])
def g119D7 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [3093,0x1865040454a08142432a,0x503282020c1619410361,0xc04440d8700c102e1c04,0x430d8701110361c0444c,0x1b091130e028444c380,0x31110a940d870111b0e0,0x28444c18431110a06c18,0x488a54a61c0445298309,0x1130e08630429830c318,0x294c1848898036122260,0x2984888952610e985809,0x520fc21c616983e12228,0x78185311160074d8488a,0x25307c24450f030a6222,0xc00e9b0911700618204c,0x21860813006182044301,0x747222c0281c8e1143e1,0x22187c2b03adb5669bd1,0xca1139a6249b90117a1e,0x41a7f0f59d33846c4ce5,0x882ee598a8d40a5f47a8,0x50f21bb3245a4a01171d,0xc330550880be0d80d800,0xffd8152ff58152ff58d5,0xff54d50ff58950ff549,0x50bf58352bf59652bfd8,0x152bf58f50bf58b50df5,0x4b50bfd8d50dfd4d50df,0x54d50bfd8950dfd4950d,0xf54950bf59530fe54130,0xbf59720fb54b20bf5952,0xfb54920fe54120fd995,0x10fd59510fd58d10fdd4,0xd10fd54d10fd58910fdd,0x4910fd54910dbd4a52bd,0x58452be58052ed50d10f,0xc54110fc4c110fcc8110])
def g119H7 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x14e641337d2536,0x423e6b2232204f24c868,0xab60011cf8100ca4b5,0x8d0facc0017281741200,0x8e7c3b14920004986d0,0x683557e980012e0,0x1bef10e10000b,0x230a001de00000191c40,0xc2b6e287000b46000,0x5ad276c334fc9e000a,0x6f550003320029bb8225,0x96ea50d3513ae960b13d,0x91721c57800468000ca3,0x293506cd485303022cb0,0x400020891aa8c7840583])
def g119D8 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x218111841a180c,0x2051a18111040c632084,0x81c38214461540c68214,0x461a18111060e180c146,0x8214440070e1445a2482,0x4d257210cc4212003fe,0xa5fe52fea97f14bfea1f,0xd50fe987fc83fa41f510])
def g119H8 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x6380000000151400,0,0x1018000000000,0x26200091600110ccafb,0xe00000401000000006c7,0x224000000000000,0x53200000000c490440,0x135800257d4f74,0x83160200000000000000,0,0x340075000152c0000,0x54100000000,0x1a0c00000000001,0xad0006c200000000001e,0x4800000001b500000000,0x1a240000a00000000000,0x1d9e4ee1e000000000,0x2a000068c0,0,0x1d300000000202800000,0x61b000000000000,0,0,0x14c000000000,0,0x480000009440000000,0x59500000000000,4,0x9600085c000000440000,0,0x14000000000000000000,0,51072,1199104,5232,0,0xf3000f1,0x103103f9a64a00000000,0x808a5000000000773cf8,0,0,0x400000800f])
def g119D9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x20c2013f
def g119H9 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [62996992,0x59000009ab950e00a4,0x8022800e1718006011e4,0x40048000000000590021])
def g119L : Nat → Packing
  | 4 => (7,5,5,0,0,6,0,g119D4)
  | 5 => (45,4,5,0,0,9,0,g119D5)
  | 6 => (63,3,5,0,0,11,0,g119D6)
  | 7 => (40,2,5,0,0,11,0,g119D7)
  | 8 => (10,1,5,0,0,9,0,g119D8)
  | 9 => (1,0,5,0,0,0,0,g119D9)
  | _ => emptyPacking
def g119I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 2 19 5 8 3 1 g119H5
  | 6 => lookupWord 14 71 6 11 6 1 g119H6
  | 7 => lookupWord 18 97 6 11 6 1 g119H7
  | 8 => lookupWord 15 307 3 11 6 1 g119H8
  | 9 => lookupWord 3 29 2 9 4 1 g119H9
  | _ => fun _ => none
def g119 : Forest := ⟨119,9,fun i => g119Y[i]?.getD (0,0),g119C,g119A,g119L,g119I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P4_0 : block g119 4 0 7=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g119B4 : block g119 4 0 7=true := g119P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P5_0 : block g119 5 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P5_2 : block g119 5 2 43=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g119B5 : block g119 5 0 45=true := (@block_merge g119 5 0 2 43 g119P5_0 g119P5_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P6_0 : block g119 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P6_1 : block g119 6 1 19=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P6_20 : block g119 6 20 43=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g119B6 : block g119 6 0 63=true := (@block_merge g119 6 0 1 62 g119P6_0 (@block_merge g119 6 1 19 43 g119P6_1 g119P6_20))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P7_0 : block g119 7 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P7_7 : block g119 7 7 27=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P7_34 : block g119 7 34 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g119B7 : block g119 7 0 40=true := (@block_merge g119 7 0 7 33 g119P7_0 (@block_merge g119 7 7 27 6 g119P7_7 g119P7_34))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P8_0 : block g119 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P8_1 : block g119 8 1 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g119B8 : block g119 8 0 10=true := (@block_merge g119 8 0 1 9 g119P8_0 g119P8_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P9_0 : block g119 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g119B9 : block g119 9 0 1=true := g119P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119T : checkedTables g119 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g119 0 0 0 = true)
  · exact (rfl : block g119 1 0 0 = true)
  · exact (rfl : block g119 2 0 0 = true)
  · exact (rfl : block g119 3 0 0 = true)
  · exact g119B4
  · exact g119B5
  · exact g119B6
  · exact g119B7
  · exact g119B8
  · exact g119B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119G : graphValid g119 (boundsBefore K95) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low119 : Lower true (varsX 119) (graphGoal 119) 10 := lower_forest (g:=g119) (i:=0) (hints:=66) (before_sound K95 V95) g119G g119T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K119 := extendKnown K95 10 [(119,[]),(123,[16,50,84])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V119 : Known true K119 := extend_ok (m:=119) V95 low119 (by decide +kernel)
def g127Y : Array (Bits × Bits) := #[((bitLimbs [0x1fc0003fc0003,0xfc03fc0208c0c9a387b9]),(bitLimbs [0x42850a141414141414,0x14141402080048818388])),((bitLimbs [0xfe0003fc0003fc,0x3fc00004f0106c4f9fc]),(bitLimbs [0xc183060c0c0c0c0c0c,0xc0c0c004a0002c0a8e8])),((bitLimbs [0x7f0000000003fc00,0x3fd04700e37181e3b]),(bitLimbs [0x952a54a8a8a8a8a8a8,0xa8a8a904400637081c31])),((bitLimbs [0x3f800003fc00000000,0x3fc00278030381f1fc6]),(bitLimbs [0xe1c38707070707070,0x707070260010181f1704])),((bitLimbs [0xc0000000000003ffff,0xfc000238003fc01fe003]),(bitLimbs [0x2850a1414141414141,0x41414220003980164002])),((bitLimbs [0x3fffffc0000,0x3c0003fffe00004]),(bitLimbs [0x3060c1818181818181,0x81818300002da5000000])),((bitLimbs [0xfffffffc0000000000,0x3ffffc000000000]),(bitLimbs [0x20202020202,0x2020091248000000000])),(0x0,0x0),(0x0,0x0)]
def g127C : List ColumnInfo := [(1,0,126,0,10),(2,0,125,0,10),(4,0,123,0,10),(8,0,119,0,10),(16,0,111,0,10),(32,0,95,0,10),(64,0,63,0,9),(3,0,124,0,8),(5,0,122,0,8),(10,0,117,0,8),(17,0,110,0,8),(34,0,93,0,8),(40,0,87,0,8),(48,0,79,0,8),(21,0,106,0,7),(42,0,85,0,7),(6,0,121,0,7),(9,0,118,0,7),(18,0,109,0,7),(24,0,103,0,7),(33,0,94,0,7),(36,0,91,0,7),(65,0,62,0,7),(66,0,61,0,7),(80,0,47,0,7),(96,0,31,0,7),(0,4,42,81,7),(0,8,21,98,7),(1,4,42,80,6),(2,8,21,96,6),(12,0,115,0,6),(16,4,42,65,6),(32,8,21,66,6),(64,4,42,17,6),(64,8,21,34,6),(68,0,59,0,6),(72,0,55,0,6),(7,0,120,0,5),(11,0,116,0,5),(13,0,114,0,5),(14,0,113,0,5),(17,4,42,64,5),(19,0,108,0,5),(25,0,102,0,5),(26,0,101,0,5),(28,0,99,0,5),(34,8,21,64,5),(35,0,92,0,5),(37,0,90,0,5),(38,0,89,0,5),(41,0,86,0,5),(44,0,83,0,5),(49,0,78,0,5),(50,0,77,0,5),(65,4,42,16,5),(66,8,21,32,5),(69,0,58,0,5),(74,0,53,0,5),(80,4,42,1,5),(84,0,43,0,5),(96,8,21,2,5),(104,0,23,0,5),(23,0,104,0,4),(29,0,98,0,4),(30,0,97,0,4),(45,0,82,0,4),(81,4,42,0,4),(98,8,21,0,4),(70,0,57,0,4),(73,0,54,0,4),(82,0,45,0,4),(88,0,39,0,4),(97,0,30,0,4),(100,0,27,0,4),(0,6,0,121,4)]
def g127A : List (List Nat) := [[],[16,50,84],[64,81],[80,65,50]]
def g127D6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [3,0x181b000200000000000,0x6e0810000,0x3020000000000000001,0xc1033080800000000001,0xc10000000001a0800000,0xe820400e0901c1d,0x4202d83b41046820401a,0x70800e08000da03859,0xf006e83a80e2691a167,0x99b661956498f6318961,0x9836017d5e9775d1715b,0x96b5a1655895f57152d2,0x54650d404f53a4dd344c,0x52e4ad284952247d1c44,0xb0fc3303400fd3e8f73d,0xf13b8eb3a0deb6ed233,0xccc324c630cc02dab3ac,0x2adaaaa7a789b2609524,0x88f230891fe761b26314,0xc498e6300b41d001473e,0xc984e4d815d950d4d2cb,0xd1308c1ac0a85c5bb368,0x565dc960543534b2f44c,0x2302b02a1b1a597a2613,0x7158150d8e2cad0ee8b0,0xac0a85279b8e5d655056,0x542a3cdcd2eb2a82b02,0xa171c6c6975954158150,0xa8f36fcb2caa0ac0a854,0xb9b9a5d6450560542e58,0xd8d2eb2282b02a1473ec,0x987e4d8558540a39f66d,0x4724bb2a2a051cfb361b,0x925d9515028e7d9b31c9,0x2eca8a819a6653a36456,0x558140ad3766cc2c8a8a,0xc0a0569bb36596454560,0x502a5adcd0eb22c2a0a6,0x172c6c6975914158130a,0x33f68c3f26c2ac290519,0xfb469f93619514828cfd,0xa32fc9b0ca8a4170ded1,0x975956154520d8b2ebd1,0xb22b2ac09066cba36499,0x159560482f25d9b42b2a,0xa4b02415b2ecd9858951,0x58120ad9766cb2c4a8ac,0x90566bb5661624c5604,0x828e7d9b0bc9308bb221,0x467ecd85e51825d910c2,0x7f4bca306c12ec8851cf,0xb36579261d644428b7da,0xb27c930eb222103fee99,0x62598755110c39f47d13,0x30bb2a88874697559792,0x61160443658ba742c9ac,0x8b022153a6c8a665d545,0x8110ace76ad0b2caa2c0,0x885b33b1615845516044,0x2f19dab42b22a8b02217,0x2ced5745916158110d96,0x34eb22a8b0ac0885c6bb,0x26917659550442e1dda3,0x44bb2caa822171cedda4,0x5956154110b56369c32c,0x8b0aa0885ab3b4619645,0x8550443639dbb4caa2c2,0xa8221e8ce19645516154,0x110f4630cb22a8b0aa08,0x85ab1b6aa16450550443,0xe19daaecb2282a8221f0,0xc5d9a55914154110f862,0xecb2ac8a0aa088733396,0xe195450550442b98dcd0,0xcaa282a82216cc6e2865,0x514154110ba636f432a8,0xa0aa0887333966195450,0x550443998cb30caa282a,0x8221b4cee97655141541,0x10da634cbb2a8a0aa088,0x5c9bb36957659140442e,0x59d8b4abb2c8a022170e,0xed5a35d96450110b9676,0x2d1aecb2280887839766,0x156559140443658bb742,0xc9ac8a022174cec5a55d,0x95450110e962ecb2722b,0x1a80885cb3b769564585,0x40442f49d9b2ab22c2a0,0x221e8c61565591615011,0xd9676ed32a8b0a80887,0xa31865955458540443e1,0x9daaecb22a2a0221f0c5,0xd9a55915150110f862ec,0xb2ac8a8a808873319661,0x95454540443d91d930ca,0xa2a2a0221b4cee976551,0x5150110da634cbb2a8a8,0xa80885ab1b6aa1645053,0x443618d32ecaa282a82,0x21b0c699765515150110])
def g127D7 (j : Nat) : Nat := if 10 ≤ j then 0 else (if j<5 then (if j<2 then (if j<1 then (natLimbs [281996945,0x98595404433eba266165,0x50110cfce85985954044,0x3c7ba55d96550110f2ee,0x91765954044397976615,0x6550110f2e5d99459540,0x4433f1986456550110ed,0xc61591595404437b1946,0x456550110f2ee9576591,0x40443cb9a55d96450110,0xf2ee8d7659140443cb9a,0x35d96450110b6ee9d955,0x9140443cb97665564501,0x10e6e5d98559140443cb,0x9765956450110ece6156,0x559140443cb97664d645,0x110bece859359140442,0xfb3a56456450110dec65,0x59159140443bb1856456,0x450110dec64d91591404,0x43baba26195450110d6e,0xea576551404435b9965d,0x95450110f4e695765514,0x4435bba465f6350110f,0x2e5d96458d404433f186,0xe456350110d7c5db9158,0xd404437b164e45635011,0xbf4e8d9558540442bf3,0xa66156150110ebc6a165,0x58540443eb1a45956150,0x110afc6a16558540443a,0xf1865956150110edc615,0x6558540443eb1a559161,0x50110fac655645854044,0x3eb1a35916150110eec6,0x156458540443eb165591,0x6150110bec6995458540,0x443bb1865516150110fc,0xc6555458540443f31655,0x516150110fac59193585,0x40443af18658d6150110,0xfac59163585404433f19,0x66195150110ef8e89865,0x4540443db3a45d951501,0x10dec6a564545404437b,0x1965915150110f6c5d96,0x454540443f31a5591515,0x110fcc5956454540442,0xdeba2651764c110b6ee9,0x1925d930442af9a6a616,0x44c110f2ee9176591304,0x433f298645644c110ebc,0xaa16458530443db3a45d,0x9414c110eecaa1645053,0x44366965e498458150d,0x2e65164dcd6054347965,0x6477258150a9ee9165e0,0x560542c7ba4597715815,0xd1e59594dc560542c79,0xa5d937158150d2e65164,0xdc560542c79a5d8b7158,0x150d1765565dd1634c38,0x5d8559563dc930b35687,0x7458d614c34d56364772,0x58530d1e65565dd1604c,0x369b945916358130d1e6,0x5565dc9604c2c7ba15d5,0x6558120b3ae857558960,0x482c7ba45d56558110d1,0xe5d79459560442cb9a4d,0x957458110d1e65575d91,0x60442cbba55d16458110,0xd2ee5574591604434799,0x75955458110d2e65d645,0x51604436b164e4543581,0x10d1e65575d8960442ce,0xba55c96258110d3ae557,0x2589604436e162e45325,0x8110f2c5d16458560443,0x47976e516554110e1e5d,0x965e1150443479766576,0x454110d1e65976551504,0x42e73a45956154110e9c,0x5978458550442e71a5d9,0x16154110b9c699545855,0x443e31645516154110f,0x2c5d96450550443b3386,0x5514154110ecc6195450,0x550443d3176551415411,0xd2e5d994d9540443879,0x766156550110d2e5db95,0x591404438b9766156450,0x110d2e6597655140442e,0xb1a4d956150110e9c615,0x6558540442eb3a559161,0x50110eac615645854044,0x2eb1a65516150110f8c5,0x955458540442eb1a4d8d,0x6150110f2c5d96454540,0x443b31865515150110f4,0xc5d95454540442ed3a45,0x8d614c110eb4e1163585,0x30443cb176591414c110]) else (natLimbs [0x4110afae,0x899461950442bf3a1651,0x8654110afce859261950,0x442bf1a4e458654110cf,0xc65391619504427f1a4e,0x458654110b5e693955d9,0x50442d7ba56517654110,0xb7ae89945d950442d7ba,0x56497654110b6ee91925,0xd950443c7ba45d965541,0x10f1e6917659550443c7,0xba25d96554110f1e6897,0x659550442d7ba7651655,0x4110f1e5d99459550443,0xc79766496554110ddc65,0x19159550443771926456,0x554110e5e5d965e11504,0x43b71a15978454110a7e,0x69e8661150442b79a5a1,0x98454110afc686866115,0x442bf3a16198454110f,0x1e5d9656115044357ba5,0x65f6454110f1ee9576d9,0x1504425f9a7e61645411,0x9de69798591504427f1,0xa1e616454110abe69a98,0x591504425fba76616454,0x1109fae8998591504427,0xf3a16616454110aee693,0x8659150442bbba461964,0x54110f1ee95765915044,0x3cbba45d96454110f1e5,0xd99559150443c7976595,0x6454110f2e5d98459150,0x4433f2986456454110cf,0xc6619159150443771956,0x456454110ade6a286551,0x50442d79a7a195454110,0xbdc6868655150443b73a,0x16195454110bdce85865,0x515044357ba95d954541,0x10d5e6597655150443d3,0x9a45d95454110f1e5d96,0x56095044357ba565f625,0x411097e69f9858950442,0x7f1a1e6162541109fce8,0x59858950443c79765956,0x254110edce8586549504,0x42f73a16195254110d5e,0x2a57654950442f73a566,0x16154110afc693865855,0x442bf3a46196154110f,0x9c6916558550443e71a2,0x5956154110f9c5959458,0x550442bf1a6e11615411,0xedc5978458550443e71,0x656116154110ebcaa164,0x58550443af1a85916154,0x110f9c6956458550443e,0xb1845916154110ebce19,0x6458550443af18659161,0x54110f9c595645855044,0x2f71a65516154110edce,0x195458550443b7186551,0x6154110fcc6515458550,0x443f31645516154110f9,0xc5959258550443e71656,0x96154110ebc61962585,0x50443e71655896154110,0xcfce5b86505504427f1a,0x9a194154110afc6a2865,0x550442df1a7a1941541,0x10bdc6968650550442fb,0x1a4a194154110cfce598,0x6505504433f196619415,0x4110f6ce917650550443,0xbb2a85914154110eec6a,0x16450550443bb3865914,0x154110eec61964505504,0x43db1765914154110fcc,0x6956450550443f316559,0x14154110fcca19545055,0x443f31865514154110a,0x7ee9d9561940442bbba4,0x6558650110afce859561,0x940442bbba464d865011,0xafce8593619404433e9,0x95e498650110cfa64f92,0x61940442dbba46557650,0x110b76e8d955d940442d,0xf3a16557650110b6e697,0x945d940442d7ba564d76,0x50110b6ee91935d94044,0x2df3a164d76501108fe6,0xa696615404429f9a7a59,0x8550110ade6969661540,0x442bb9a4a598550110af,0xc68696615404429fba76,0x598550110aeee9196615,0x40442beba26598550110,0xafce8596615404435bba,0x465f6550110f2ee9176d,0x95404431fba766165501])) else (if j<3 then (natLimbs [0x659110b1,0xfe95935d964442cbfa46,0x4d7659110b3de85935d9,0x644425bda5e517659110,0x93f69b985d56444297da,0x5a617559110a7d686985,0xd5644429f9a0a6175591,0x1093fe99985d56444297,0xfa56617559110a7be899,0x85d5644429f7a1661755,0x9110a7ee81985d564442,0x5bda4e597559110a5fe9,0x58759564442cbfa66557,0x459110b2fe99935d1644,0x431f587e458359110d3d,0x5db9160d644435b574e4,0x58359110afce85836016,0x4442bf3a560580591108,0x7f6a69661d544430ff96,0xa598755110a7e6829661,0xd544429efa2659875511,0xa7ee819661d544430fd,0x962598755110a7b68896,0x61d544431bda4e617655,0x11087fe99985d9544430,0xffa66617655110c7be89,0x985d9544431fba066176,0x55110a3fe99985d95444,0x29fba06617655110d4f6,0x55945d954442dbba0651,0x7655110a3f69a9859572,0x44317fa566175d8910a5,0xfe95985d76244297da5a,0x617558910a7d686985d5,0x624429f9a0a617558910,0xa5fe95985d5624429bfa,0x46617558910a7de85985,0xd5624429fba066175589,0x10e3e5d965e0162442bf,0x3a158f8058910a3f69a9,0x85d9524429f9a0a61765,0x4910e1f2a17659552443,0x771916416554910edc68,0x565e01524428fda6a617,0x64c9109fc69391615604,0x42cfba66517558110b3e,0xe99925d560443c79a45d,0x56558110f1e689755956,0x442cfba76516558110f,0x1e5d59459560443c7975,0x6496558110dbc6519159,0x5604436f192645655811,0xb5ee917559560442bf3,0xa16158458110f1e5d565,0x611604433e985e498458,0x110d7a5d792611604436,0xe965e498458110b6ee91,0x965d160442cfba665574,0x58110f1e655655d16044,0x3cb9a45957458110b3ee,0x99935d160442cfba7655,0x6458110baee918559160,0x442ef3a16156458110f1,0xe6557559160443cb9a45,0xd56458110f2e69574591,0x60443cb9955d16458110,0xf2e6157459160443cb9a,0x35d16458110f2e5d1935,0x9160442ef3a164d64581,0x10bbce9591591604436f,0x1956456458110dbc64d9,0x159160443c7975595645,0x8110b6ee957459160443,0xcb9655d164581109fce8,0x598551604434fba665d5,0x458110d3e29997551604,0x434fba76595458110dbc,0x68596551604425fba765,0x95458110bdce85855516,0x443579975955458110e,0xce6158455160443e3965,0x6115458110fac6856455,0x1604435b997591545811,0xafae898460d604436bb,0x945918358110f2e5d164,0x60d604433f184e458358,0x110dbc5939160d60442d,0xeba26117358110f2e5d1,0x6458d604436f164e4563,0x581109be69b9850d6044,0x27f1a1e614358110fac6,0x856450d60443c7975595,0x8258110bbce858558960,0x443ce9a25d56258110bb,0xce858358960443c79755,0x956258110bbce8563589,0x60443e71a15955258110,0xb7ce957458560443cf17,0x55916158110b7c69d545,0x8560442ef1a655161581,0x10fac5915458560443cf,0x17558961581108fee919,0x8a19504429fba7651865]) else (if j<4 then (natLimbs [924156208,0x9be69b98505604c2df1a,0x1a5d4158130f2ea5d645,0x5604c3eb16460541581,0x30afae8994619504c3c7,0x97659584541309de6979,0x8591504c27eba2661645,0x4130f965958458d504c3,0x1dd87e4d8159520d575d,0x793605654833cf936098,0x159520bd3e8d91595524,0x829bfa461d8558520c77,0x61f93615614824fda6e6,0x17558520b3de85975956,0x1482c7fa561d6558520b,0x2fe9187595614829bfa4,0x61d8358520b2fe918758,0xd614828ffa665d865452,0xa5fe9597619514829bf,0xa465d8654520a7de8597,0x619514831dda7e4d8654,0x520c7765f93619514829,0xdfa36197654520b5de85,0x9759551482bcfa361962,0x54520b5de95975855148,0x2db7a465d6154520f1d6,0x9d6558551483c7597595,0x6154520f996896558551,0x483c75765956154520f9,0x95956258551483c79756,0x4d6558120dba64d92595,0x60483c79756456558120,0xbb6e8d91595604836e99,0x26456558120d9ee55656,0xd6048367b9559563581,0x20f965958354d60482ee,0xba36156258120bbae858,0x558960482eeba560d625,0x8120eba6158358960482,0xeeba160d6258120bba6a,0x15358960483ec98354d6,0x258120bbae9563589604,0x82eeba158d6258120bba,0x6995358960483e696554,0xd6258120fb258d535896,0x483e69a35955258120f,0x9a685655496048367b95,0x5958158120dbae556260,0x560483ae985589815812,0xdbae4d6260560483ae9,0x8358981581209f6e8d98,0x545604827dba36595158,0x120f9a68965545604836,0xe9985895158120dba659,0x6254560483e696558951,0x58120f9c595815456048,0x3ee1626055158120f9c5,0x956154560483ee162585,0x51581209dee95984c560,0x4836e9985893158120db,0xa659624c560483ec9635,0x893158120fb8589614c5,0x604831dfa3657845d910,0xa77e8d95e117644297fa,0x564f845d910a6f69385e,0x11764431ef85e49845d9,0x10c7b61792611764425f,0x9a5e41845d910d6ee539,0x611764435eb92e41845,0xd910c5f65785e0976442,0x9dfa3617825d910a77e8,0xd85609764431bf85e518,0x25d910c6f61794609764,0x431bf94e0d825d910c6f,0xe5183609764421ffa566,0x2865d11096f697946197,0x44435af94e49865d110d,0x6ee5390619744435eb92,0xe41865d110c3fe5a8661,0x5744429bda4a19855d11,0xa7d68686615744429f9,0xa0a19855d110a7be8986,0x615744429efa2619835d,0x110a3fea1955db644438,0x7fa55d985d9110c5fe95,0x985d76444297fa566175,0xd9110a3fe999561d6444,0x29bfa46558759110a77e,0x8d9561d644429f7a1655,0x8759110a7ee819561d64,0x4429bda5e518759110a3,0xfe999361d6444297fa56,0x4d8759110a6fe919361d,0x644429f7a164d8759110,0xa7ee819361d644431ef9,0x5e498759110c7b657926,0x1d644439af94e4987591,0x10c7be4f9261d644431e,0xd93e498759110e6ee539,0x61d644439eb92e41875,0x9110b2fe91955d964442,0xcdfa36557659110b3de8,0x5955d964442cbda5e517]) else (natLimbs [0x61371581,0x50f1e69564dc5605435b,0x9945937158150f1e5958,0x2dc560543c796558b715,0x8150b9ee91655c560542,0xe7ba25957158150f1e59,0x5745c560542e79a5d917,0x158150f2e5d1645c5605,0x43c79655c97158150b9e,0x697625c560543ce97258,0x97158150f1e597745856,0x542df1a1dd16158150f,0x9c59571585605426f9a6,0xe6141581509de6979850,0x56054277ba5661415815,0x8fe6a397505605426f9,0xa6e5d41581509de69797,0x505605425f9a9a5d4158,0x150b6e6929750560542d,0xf1a1a5d41581509bee99,0x97505605425f9a7e5941,0x58150d9ee61655056054,0x3679985954158150d9ee,0x5d6550560543c7a97595,0x4158150d9e65d6550560,0x543c79975954158150d9,0xee596550560543679965,0x954158150f2ea5d64505,0x60543cb9975914158150,0xf9c5958150560543eb16,0x46054158150fac591615,0x5605425f9a1e41835d9,0x40d6ee539060d765029e,0xfa164f825d940a7be959,0x1e09765031ed95647825,0xd940a7be8d91e0976503,0x1ed93647825d940a7be8,0x583e09765039eba060f8,0x25d94096f69794605765,0x31ef95e09815d940e6b,0xe5382605765031ef93e0,0x9815d940d6ee53906057,0x65039eb82e41815d940a,0x7be8976e05635031bfa4,0x65f8558540c7be8997e1,0x5615033bba4643855854,0xa7be8987615615031dd,0x87e4d8558540b1fe9587,0x59561502cefa261d6558,0x540b3be8976595615031,0xbfa465f8358540c7be89,0x97e0d615033bba464383,0x58540a7be898760d6150,0x2cefa261d6358540b3be,0x897658d61502bdba3615,0x8058540a3fe99985d951,0x5029dfa36617654540a7,0xee81985d9515031eda8e,0x497654540c7b61b925d9,0x515031ed98e497654540,0xdae65193595605036b99,0x46456558140bb6e8d915,0x9560502ebba564564581,0x40baee8d915916050367,0xb9559583581409ee6979,0x460d605036b965e51835,0x8140daee556460d60503,0xab9855918358140dae59,0x39160d6050367b955956,0x358140dae5939158d605,0x3ab9a45978158140aee,0xe91856056050367b9559,0x581581409ee697946056,0x5036b965e518158140d,0xaee556460560503ab985,0x5918158140dae5939360,0x560502bbba460d815814,0xeae59183605605027bb,0xa466151581409f6e8d98,0x545605027dba36595158,0x140dae66164545605036,0xb9965915158140f9c595,0x8154560503eb16460551,0x58140fac591615456050,0x24ffa165a8759130a3f6,0x9a87615644c28fda8a5d,0x6458530b3d6869759161,0x4c29f5a1a5d8650530a3,0xf69a87619414c29f5a1a,0x1d865053097d687985d9,0x414c2cbda6a5d6450530,0xb6d68697591414c2cbda,0x6a1d6450530b6d686875,0x91414c2dd5a1a1d63505,0x3097d6a687585414c2cf,0x5a6a1d6150530f2da9d6,0x4585414c3cb687591615,0x530f35a1d63585414c3,0x3e985e498458130d7add,0x792611604c36e965e498,0x458130baee9185591604,0xc2beba26118158130dae,0xe5164605604c2deba261])))) else (if j<7 then (if j<6 then (natLimbs [738350916,0xa70945128424e4498092,0x11230242448008eb11d0,0x236446808cd1194231c4,0x6208af11402244441087,0x910d4216c423083d105c,0x209440e080d0ffc1fbc3,0xea07c50f6c1eb43d2078,0xf0f0c1df43b707650eb8,0x1d4c3a807410e701cbc3,0x90071d0df81b9c36306a,0xb0d2019d432d06450c54,0x183c2fa05df0b88168c2,0xc405670a9814c428b04f,0xb09c012fc24f048308ac,0x10a420703ed07a40edc1,0xce037b06c00cfc18f02f,0x705b80b04150028b04f8,0x96c123022b042c07d40,0xe701ad031805940a2012,0x9021c03cc06c00c90150,0x21c0390057007800840,0x29efa264185dc5628f,0xee8194e0d755823fba06,0x53815d560a5fe9591617,0x745829dfa364585dd160,0xa77e8d956077458297fa,0x564d81dd160a7be8d75e,0x9745829efa15d7825d1,0x609be69790605645831e,0xf85e49745cd60d3b5979,0x25d173582abda5e11645,0xcd60aaf6878459173582,0x9efa25d3815cd60b7ae8,0x974e017358297fa56458,0x5dc960a77e8d91617725,0x829dfa365581dc960a5f,0xe959360772582a7da4e1,0x5655c560c7be17925d17,0x15834ed65e49745c560b,0x2fe917559171582abda5,0xe11645c560a7be8974e0,0xd715834bf94591735c56,0x87f6939161e7654257f,0xa5647825d950a7ee8192,0xe05765425fba0653815d,0x950a7ee8182e05765425,0x7da4e55815d950c77e13,0x93605765431dd84e4d81,0x5d950d57e57936057654,0x31df93e09815d950c77e,0x4d826057654237fa5647,0x825d9508fee8194e0576,0x54297fa564587d8950c7,0xbe8997e05625429fba06,0x4986dc5508dfe9598d89,0x715425fba065d625c550,0xa7ee819461f615423fba,0x66174d855093fe9196a,0x1d6154237da4e5587585,0x50cd7e579361d6154357,0x795e45875855097d6939,0x15d96154317fa565f845,0x85508dfe9597e1161543,0x37ba56438458550a5f69,0x7875d1615429f9a0e1d7,0x458550a77e8d875d1615,0x424fda9a1d6458550b2f,0x6928759161542cbfa461,0xd6458550b3d687765916,0x1542cf7a15d96458550a,0x77e8d875c961542e75a5,0xd917158550f2d5d1645c,0x5615428ffa661e765055,0xc7e61d909d9415425f5,0xa1e617650550a7e68298,0x5d9415429fba06617650,0x5508fee81985d9415428,0xfda6e1d7650550a7e683,0x875d9415428ffa661d76,0x50550f8e655745916054,0x36799564d6458150d9e6,0x55915916054367965e51,0x8358150e9e5958460d60,0x542beba26118358150d5,0xee577460d6054367b955,0x918358150daee516460d,0x60542deba26137358150,0xf2e5d1645cd60543a796,0x560d8258150f1e68d65d,0xc960543c79a159772581,0x50b9ee958358960543ab,0x97459381581509de6939,0x560560542e7ba4595815,0x8150d9e5979460560543,0xa79656118158150afae8,0x9846056054367b955918,0x158150daee5164605605,0x43a79656098158150d9e,0xe556260560543c79a459,0x77158150f1e68965dc56,0x543579656537158150f,0x1e59584dc560542deba2]) else (natLimbs [0x6e20cd4,0x17c82d50532097411081,0xe5035205b408c80dd011,0x200d40087fbcff61fe93,0xfc07f5cfea1fd13f907f,0x14fe11fb93f607e9cfc3,0x1f7d3ef47dacfae1f533,0xe947d1cf9c1f293e407c,0x2cf841ef93dec7bccf72,0x1ee13db07b54f631ebd3,0xd747aacf541e993d207a,0x34f421e7b3cf079bcf33,0x1e5d3ca8792cf211e393,0xc6c78b4f121e1b3c2478,0x24f001df73bdc7794eeb,0x1dc73b7076d4ed01d973,0xb1c7614ebe1d673aa474,0xf4e9a1d2b3a44747ce8b,0x1d0d3a08738ce671cb93,0x96c7284e4c1c8f390c71,0xace2e1c53388870bce16,0x1c2338347044e041bff3,0x7e06f9cdf21be137bc6f,0x6cde91bc937806ec4dcb,0x1b8d37086e04dbf1b753,0x6d86d8cdad1b57369c6c,0xfcd9b1b2d363c6c6cd89,0x1b0336006bdcd771aeb3,0x5c46b64d681ac7357c6a,0xd4d561aa335346a44d44,0x1a7f34ec699cd321a5b3,0x4a46924d201a2b342068,0x4cfc19e933a86714cdb,0x19b3333c6654cc6197d3,0x2dc657cca51935324064,0x44c8118f931e0639cc66,0x18bd315c6264c48187b3,0xcc6144c1e1833305460,0x6cc0317f72fb85f34bdf,0x17af2f405e5cbbe17732,0xec85d54ba617492e8c5c,0xdcb9a172b2e505c94b8e,0x17132e205c1cb8216fb2,0xdf05bbcb7616e92dc05b,0x5cb6716cb2d845ae4b58,0x16ad2d545a9cb4c168f2,0xd0c59f4b3a166b2cc459,0x64b2816472c7c58bcb13,0x161d2c34582cafb15f32,0xbc8573cae315b72b5c56,0x94acb158d2afc55bcab3,0x155d2aa8552caa115392,0xa6054b4a92151b2a2454,0x24a7d14eb29c45364a68,0x14c7297c528ca5014972,0x928522ca44148528f851,0xe4a38146128b0513ca23,0x142b2850507ca0b140d2,0x8084fec9f913e927cc4f,0x749ea13c527784ecc9d5,0x139526f44dac9b1135f2,0x6ac4d34996130b26044b,0xcc97212cf25684a9494e,0x128d250849ec93c126f2,0x4cc49449211239246048,0x9c90f120f23f447648e5,0x11c12334462c8c111792,0x2d445848a6113d225044,0x9488b110721f0438c86d,0x10d7218442cc85210952,0x10041dc837106520b841,0x348221035204c408c810,0x101120103fe47f20fd51,0xf8c3edc7ce0f931f143e,0x47b60f511e843cfc79b,0xf2d1e543c8478c0f0f1,0xe183bf477a0eeb1dc43b,0x6475f0e9d1d1c39b4732,0xe551c7438947080e0d1,0xbfc37d46f90def1bd837,0x746ed0dd11b9037146e1,0xdbf1b6c36b46d50da71,0xb48366c6c60d831ae835,0xac6b40d591aac354c6a8,0xd4d1a8834ec6990d2f1,0xa2834146810cf919ec33,0xcc6720cd5198c32dc657,0xcab195032646420c7b1,0x8f031d46330c6318a831,0x2c6210c3f186c309c612,0xc21183c30546060c031,0x7e82f945ee0bd917ac2f,0x4c5e80bcd17942f1c5e2,0xbbb17702e8c5d00b9d1,0x7282e2c5c10b7316c82d,0x545a90b4916802cdc594,0xb1916202c1c5820afb1,0x5e42ba45730ad7159c2b,0x2c5640ac515782ae4558,0xaad15542a845490a8f1,0x50029dc5340a5f14a029,0x45160a1d141c279c4e6,0x9b1132c26344bf096f1])) else (if j<8 then (natLimbs [28332420,0x839b0410cd6000429406,0xc10038200080e1321024,0x851a038608c080010a01,0xa0403412008413209050,0x20200821337081000002,0x240e80820880dc101804,0x6c50410518200000000,0xe080068d048021,0x8007428211a0cc202428,0x224110a0240581c00210,0x181c084d8381c084ab80,0x8413ce02101783d08080,0x5e0f420204c08010400,0x21000820000000820780,0x8200005e0d0700084004,0x17808541c080b80b0400,0xe0806f420413040e15c1,0xb41100862177061103dc,0x18402e02c81590900ef0,0xa3021817bc1e420802e8,0x15908f06201c8133c2e4,0x20801a084c0068401b70,0xa104c642040580809841,0x2608040e0c090340040e,0x11410201a00e10038205,0xef0691a18183ba021341,0x2000000084d04802184,0xc2038450400213410210,0x5d080a0384c04f060861,0x23849e0386f0a084c54,0x20400e0b4102216f0615,0x568085706272114db41,0x480a008903b30612c1d4,0x10450408038206ab0680,0x1ac183b0a0846a03855,0x80f4183d0608002cc3a,0x1541821440a0e8038402,0xc205382ec220b0a41c0,0x2da1e180b00a00c987e0,0x70a43302cf09b02210cc,0xa6c0b0708028a1e02f4,0x1c220a00ba87d0709a1e,0x2c41c1a0a00ba87d070,0x842841e031a1c20100cc,0x887f070961c03081e180,0xe8036871078842802202,0xd81c61e280c01e01b907,0x853223402c61f81c298,0xd00b8c7d070823501c02,0xe71e2487b0700c017880,0x5413282941c2003d8794,0x32070842800e61e90d81,0xc280c00b387c070150a0,0x54130e1f01c201a01781,0xa815487e070030e06805,0x406a05f01da1e00c380b,0x2074878c98842800e61e,0x90d81c288d40700cb878,0x8828e1e23501c208d00b,0x487a070802400e04441c,0x130281504ca0b5070808,0xc42d02981d41e281500b,0x80b507e070a13242d81e,0x1b81d40e304cc07bc26,0x38802e81f708428200c,0x80be03dc22078a13301f,0x80e1c079070402e02c00,0xf01d81e280940710a060,0x9042802501c2407203c4,0x68605e02e02d41da1e28,0xba0b40a507487c468c0,0x5e13082d81d61e280ba0,0xb407446d878a13042c01,0xb81d40fa1e300c00bc87,0xe03b070a06802e42821e,0x204c507287e038806802,0xea1e41c204c487d07603,0x8821f41c100c00bb0760,0x3c878a02e02c00f41da1,0xe28214879070721e80f4,0x1d11a208914d803c0788,0x2ef0842301e200b0038,0x1bc076078b24b248d490,0x891ed23c247548e491bd,0x236246348c0915d22724,0x45488490cd2152427484,0x89085209240f480c8ff5,0x1fa23f147d08f951ee23,0xd947a08f351e223c1477,0x8ebd1d623a947408e5d,0x1c7238547048de51b823,0x6746bc8d6d1a92349468,0xc8d0d19d2331465c8c95,0x18e231946208c3518223,0x145f08bd517622e345c,0x8b5d16722c545788acd,0x15522a145308a2514022,0x7744ac88d51162223443,0x4884510721f343bc8725,0xdd21b1435086650c521,0x6942a8852d0a12139426,0x849d08920fd41dc837d]) else (if j<9 then (natLimbs [0x900ef0a2,0xc821822c08602e015706,0x180a08609302181783e0,0x80f020208605eb076082,0x2c18218442c0b8200b05,0x30ac09c0018000a08008,0x20440f81820000803681,0x84000080000004902008,0x80e82044802100eb0d8,0x830490803a0b81820006,0x360e8182a360ec082078,0x182a36324110b03e060e,0xc2006840781837080681,0xc0c0d800206c182e08,0x80002070081c039020c,0x5c839020e478291e0e47,0x820000b820204ee08100,0x600e800204a0f428207,0x60802181c012b82102,0x89902e00101c03435600,0x118d1042030623540015,0xc180b84008d5c1b0006a,0x340a8d0230be04100c80,0x404032010108d0044088,0x6707204a04188d004600,0x623420416001c284234,0x88d022340c8d1c1e016,0x923470a128d20404a,0x34810f061a8d0202e011,0xe1c811812c08602e01,0x14001c811812c087e040,0xf0103b02c0012c188d08,0x106234b06148d5012c0d,0x830be0414c2b0005c,0x4042128d4c285e040ac,0x2d0008d081081720c8d2,0xc084a353061001820000,0x84704100f06080058002,0x34081b08080f0608170,0xa0800215020540c15020,0x28200a080282000000,0xb80b04a1e0800020000b,0x703c1c080002c1c0d07,0x3c1c0f0702036c1c100,0xd8203608002af0610215,0xc121506000f3c2840840,0x5441c1c1502090086174,0x202090082402185d0808,0x2281c8408a06e108d820,0x80002000080002000,0x8000200000200008000,0x2000081a81a040580561,0xd82148084983b040ec,0x10203603400600420000,0x8000008003c1020000,0x3c1e004130702000080,0x250a508f0770420000,0xa87820000800020000,0x80002000080000080002,0x6c14612080200008000,0x2495d0406c190e3c1d41,0x18088416f06100002001,0x50204a081a81a0152430,0x178a060634f0406204a2,0x80c02132030104a81184,0x40f70608618cd5c1d001,0x38800de0216c103b040,0x30138082c0c08000e081,0x78206805e054184c00c8,0x404c080c820900824021,0x32030101a0150178606a,0x6805e90c054280c84c0,0x4032081601581318dbc1,0xa430c04840e10520202e,0x903d000440e084cec20,0xc0600de02100ccc204c,0x600178150405e054100,0xc80c04086f06c0e18008,0x206c2780803060857041,0x5c10210402e13016c2f8,0x80307a020822820480b,0xc10208a06e160302048a,0x36101b85204000130b06,0x10118233580010180128,0x1786335800128d011843,0x35800144ab03bc1a0e08,0xc080c0200c0803e00e,0x602e02d803800218d,0x1184000083e02081704,0x82402f0408006c05410,0x1503d0a081283d0a080b,0x80b003a468808c084054,0xf0590a2bc101b0408807,0x4af0890a2806821320,0x1a101b05180a90388086,0x40f70618cd5c19038601,0x5bc18401a0800010280,0x1a100054080082000000,0x83e0208000000e080b8,0xb041320ec204c850140,0x80d04402100000002402,0x9008038200210153c12,0x4689b0402a1000020800]) else (natLimbs [0x608008200008000,0x86080d0a081e820,0x7208102d822100d02000,0x2310e0403428209008,0x21820022820001020000,0x82008e0203c102e00080,0x200208000200208,0x800820000800020,0x4d02e00080030782000,0x8000808020200008200,0x24020024020205839020,0x8000c080002000080002,0x8000200c08000310,0xcc0010238208c0812008,0xb82886dc20b136a0a60b,0x7053062e828282208228,0x208a081822064a378182,0x44da82cc18607ab04a34,0x1bc18218433409050205,0x4038101540b0402e21ae,0xa80f7082a82dc102107,0xa0a08038202e081c0233,0x4082330010c8608842ac,0x18035c205704084100,0x43203017828030407008,0x11c8d0502805416c0812,0x8406805e120a00384068,0x5e124348d0180682800,0xe101801788d0602e82dc,0x180302c0a02810c180,0x150200a08000030200,0x5408028220a082301b,0x152c15828a10c080054,0x6a101a0178402808230,0x2001a10304e0a02c110b,0x3c0a309c0018003641c,0x10001c29c08401c08200,0x211158541c08008407c1,0x8441c141502018702,0x4081b060b81020840e,0x40839020987020040811,0x720e40839020e8202000,0xe8702a1c0b4182d0608,0x18b418407b1181021dc1,0x84000b8055c086636082,0x28206408228204802221,0xa1c821822c1860480153,0x2181202048090c02000,0xb8205e08038202e01560])))))
def g127H7 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [3675408,0xd9df312c540c39204800,0x119fe26d1a000000168b,0x81778f2d34811e969482,0x34b90fc26cc554894c6c,0x98bcaf447005008405ac,0x480002186c3805e3c81d,0xfc1328a600012af80481,0x921fe16e03fb5e000512,0xfaa480400011d8902d1a,0x6ac0004a8589c530d1ba,0x15387b9111040001c4e0,0x5846242a9000040200,0x1111e4a897741c001e5,0x72058003c3dc0d0007a2,0x80000000000084001636,0x2841c3238,0xa2c6942cac21a8,0x14d1200019a7c44e4424,0xd6bc5e9000000000002,0x390d442a045685d23d94,0xa449a0708ad65f042516,0x6a1955792155b0c4001,0xa0391f310c464000c111,0x11bb4c4bb200601fc412,0x330006aa38a461d20a78,0x480011d38eb5ec80001d,0x6de800102723aba6b94,0x671800000000022a4218,0x9896072b370ba20db0fe,0x82e000463f904001a190,0x647e85584f191093e9,0xe2806359800e9c0025e,0x81042e0c2a316021801,0xe400033a6c5800000004])
def g127D8 (j : Nat) : Nat := if 17 ≤ j then 0 else (if j<8 then (if j<4 then (if j<2 then (if j<1 then (natLimbs [0x57258110,0xb7ccaec4b0221cf975d8,0x960442df72ab12c08873,0xe5d56258110e7cb9ac4b,0x2216f99654960443cf2,0xcaa92c0887ba58952581,0x10f74b1264b02217f391,0x4c960443be2e8b0ac088,0x7bc5916158110f78b12c,0x2b02213f994e19504427,0xf331432a08857e65e865,0x4110bbccad0ca82217f1,0x91a19504427f728c32a0,0x886fce458654110bf9c8,0xb0ca8221d7b955d95044,0x3af2ecb2aa0885dee516,0x554110bbdc92caa8221f,0x7191595504427f32dc22,0xa08867e5db8454110dbc,0xb2f08a82213f998d9150,0x442bf32fb22a08873e5d,0xb6454110bbccaec8a822,0x17f191d91504439f2ecb,0x22a0886dee195454110d,0xbcc32a8a8221d7976551,0x504427f331b12a08857e,0x65f6254110bbccaec4a8,0x2217f191d89504427f73,0xb12a0885dee59525411,0xbbccb2a4a8221b7b865,0x49504436f30ca92a0887,0x5e5d95254110fb4b12a4,0xa8221bf386585504437e,0x30cb0aa0887dc5956154,0x110bf9ca2c2a8221bf38,0x458550443de6c8b0aa08,0x87bc5916154110fb8aa2,0xc2a82217f39258550443,0xee2a4b0aa0886fce1941,0x54110df8c3282a8221df,0x17650550443f62c8a0aa,0x884fee558650110df5c,0x930ca0221dbb945d9404,0x427f72cc2a808867e5d9,0x85501109fccc6caa0221,0x5f997d95404439f2edb2,0xa80885ee6536550110bf,0x8c8ecaa02213f9985954,0x4439f2ecb2a80886de6,0x156550110edcbb2c8a02,0x217bb95591404437730a,0xb2280887ec6456450110,0xddcc32a8a0221db97655,0x1404427f331b1a808857,0xe65f6350110bdcca6c6a,0x2217f191d8d40442fe7,0x22b1a80886fc61961501,0x10bf9caac2a0221bf185,0x58540443de6cab0a8088,0x7bc5956150110fd8b22c,0x2a0221fb15458540443d,0xe6c6b0a80887bc58d615,0x110df8c32a2a0221df1,0x7654540443f62c8a8a80,0x884fee51864c1109fccb,0x708982219f976e113044,0x39f2ecb2260885f6e516,0x34c110dedc22c6982217,0xdb9258d304437e708b0a,0x60887bc591614c110bf9,0xcb282982217f19650530,0x4437e70ca0a60886fc61,0x9414c110ef8bb2829822,0x1fb16450530443fa2c6a,0xa60886fce19214c110d,0xf8c324298221df176485,0x30443fc2c490a608843f,0xe61761d932b74c80ecb1,0x2651ef9261375582cf32,0xbb22c0a869e597835815,0xe3cb2ee4b02a167995d,0x89605434f2cbc0ac0a87,0x1e59771581508f7c930f,0xb1a811ef9261f61502d7,0x329b2ac0a06ae5938158,0x1408f7c930eb2261cb97,0x4591604c3d32c8a1ac09,0x87b25893258130e3cbb2,0xcaa8261e596558d504c3,0xe92a4992a0985ba64b65,0x58120e3cbaacab02416e,0xb95589604839d2eab12c,0x9073a5cd6258120b74c,0xb2a4b0241e6965549604,0x823df24c3ac88846fe51,0x8758910e3cbaacab0221,0xcb974591604439d2e4b1,0x2c08871e5d96554110f3,0x8b2ac2a8221f31545055,0x443972ecb2280887ac5,0x916150110f98aa2a2a02,0x21ed16358530443f2286,0xa0a60887f04c9214c110]) else (natLimbs [0x9873edd,0x56458130f6cc9ac8b026,0x17db9458d604c3bb6e8b,0x1ac0987b65916358130a,0xfccaee4b0261cf965dc9,0x604c2bf323b92c0985be,0xe556258130e7dbaac4b0,0x261ed963589604c2df32,0xca92c09879e595525813,0xf74b12a4b02619fb74e,0x5604c35f2c9c0ac0987,0x3e5937158130e7cb16e2,0xb0261eb964505604c3dd,0x2c490ac0985f6e516354,0x130bedc92c6a8261b798,0x6549504c3af2eca92a09,0x87da58952541308fec8f,0xabb2411fd95e0576482,0x3fb2dc0aea9047fe4587,0x59520abfc8aeab2a41af,0x965603634838faeab2ac,0x69057be457558920af7c,0x8aeca9241e6d6558d524,0x835f2cac06c29056fe51,0x8758520e3ebaacab0a41,0xe6d65549614827bf26c3,0x2a29079d5956154520af,0xdc8aeab0241ee9925956,0x483cf2caa9ac0907ba6,0x156258120f74c1ac4b02,0x41ee95358960483dd2ca,0xb12c0907ba58d6258120,0xf74b1302b0241ee96258,0x560483cf2caa8ac0907b,0xa5895158120f74b1262b,0x2411fd95e1176442bdf,0x24c22ec8857ee41845d9,0x108fecaf04bb2215bf94,0x60976442bf720c12ec88,0x47f657865d1108fecc50,0xcba2215bd94a1974442b,0xeb23432e88857e642865,0xd110adfca30cba2215ef,0x9261974442bf720c32e8,0x8847f65b855d1108ffca,0xb0fb22218fd766176444,0x23fb30baec88865f6157,0x5d91109fbc8b07b22219,0xf575607644433f2eac06,0xc88847fe558759110cdf,0xca30eb22219ef9261d64,0x4433f720c3ac88872fe5,0x17659110adfca2ecb222,0x11fd97e15644431faedc,0x2ac8884fd64785591109,0xfcc870ab22215bf955d1,0x6444337f0aba2c88847f,0x65f83591109fac8f06b2,0x2213f990e0d644437e30,0x2c02c88847fe59875511,0x8ffcc2ecaa2211fd985,0xd9544431fb0cbb2a8884,0x7f65b855c9108ffcab0f,0xb12211fd985d7624432f,0xb0abaec4884fde4583d8,0x910cfabab03b12219f97,0x5603624423fb2bc3ac48,0x847fe5587589108fecbf,0xab12213f591e1562442,0x3fb2fc1ac4884fd64783,0x58910af7caae4b12219e,0xf855c9624433f2edc02c,0x4884fe65780589108ffc,0xbb0ca92213fb90619524,0x438faecb2aa48857be5d,0x6254910bf5c82c4a9221,0x3f996e01524436f2cbc0,0x2a4886fa58b80549108f,0xecb70e992211ff976193,0x24427f720c32648867be,0x1d624c9109fccb700992,0x21bd963e01324437d2c5,0xc0264884fe6538558110,0xbf9c8b0ab02215fb945d,0x560442df329b2ac0885b,0xe64b6558110b7dca2cab,0x2216fb9259560443de3,0x22b2ac08875e5d565581,0x109fccaf08b02217eb92,0x61160442bf72aba2c088,0x73ed957458110e7cb2ae,0x8b02216f995d91604439,0xf2ebb22c0885bee55645,0x8110e7cbaac8b0221ef1,0x9159160443b72e8b22c0,0x8857e65d5458110b7ccb,0x2a8b0221e79655516044,0x3d72c8aa2c0884fe6538,0x358110bf9c8b06b02215,0xfb945cd604439f2c8b9a,0xc0885fce456358110f5c,0xb2286b02217f39150d60,0x442bf72ab92c08873e59])) else (if j<3 then (natLimbs [0xfb2fc1ac,0x4a84df65783589508fec,0xbf02b12a137d95e05625,0x423fb2dc3a64a847fe5d,0x864c950cf7c3ac4992a1,0x1ff9461b715423fb31b1,0x6e2a855f65762dc550af,0xcc86c5b8aa157d959d97,0x1542bf3213b2e2a847fe,0x5187d85508fecc6e9b0a,0xa197d85dd3615433f6e8,0xc06c2a84df6578758550,0x9fcc870eb0aa14fd96a1,0xd615426ff2ac3ac2a84f,0x7e4d8758550afac8eecb,0xaa15f7915d9615423fb,0x2fc22c2a84fe64384585,0x508fecc6e8b0aa15f591,0xdd161542cfb2bb22c2a8,0x47f65f82585509fcc870,0x4b0aa11fd98dc961542b,0xeb23b92c2a847f662875,0x550afac8d0ea0aa11fd,0x98dd9415423ff30bb282,0xa879e5958458150bf5c9,0x308b02a15f991dd16054,0x3cf32ab22c0a87ae5d16,0x458150bbdcab06b02a1e,0x796560d60542bf329b9a,0xc0a873e5937358150f3c,0xb2b04b02a15f991dc960,0x543cf2cab92c0a873edc,0xd6258150f74b92c4b02a,0x1e796558960543cf2ca9,0x92c0a87ba5893258150c,0xfdba702b02a1af964e05,0x60542ef72ac0ac0a879e,0x5958158150ebcb2ee2b0,0x2a15f994dc5605439f6c,0x9b8ac0a873e593715815,0xe7db16e2b02a1cf962d,0xc560543cf2cab8ac0a87,0x9e5956158150f3cb2a82,0xb02a1eb96450560542bf,0x720c1aeca067b64f825d,0x940cf6c8f04bb2819ed8,0x3e09765023fb2bc0aeca,0x56fe51815d940cf7c13,0x2bb2815fb9060576502,0xbdf24bb2c6a057be4987,0x58540af7c92ecb0a811f,0xd97e15615027f321c2ac,0x2a05af65365585408fec,0xbf06b0a813f990e0d615,0x2d7b29b1ac2a057be49,0x7654540bddca30ab0281,0xeb99459560503d7322b2,0x2c0a05eee518358140f5,0xcb2306b0281eb96458d6,0x5035f2cbc0ac0a05eee,0x518158140f5cb2302b02,0x81eb96458560503cf2ca,0xa8ac0a07ae5915158140,0x8ffca30f3b2613df9460,0xe764c23fb2bc22ec9847,0xf647845d9308fecaf04b,0xb2611fd91e09764c23ff,0x28c36ea9847fe5187d95,0x309efca307b2a611ff95,0x61b744c23ff22c36e898,0x47f66365dd130c7ec36c,0xbba2615dd93d97744c2b,0xf321b2ee89847f66165d,0xd130c7ec32cbba26197d,0x85597744c29fb2d43ac8,0x9856fe5176591309eeca,0xf08b1a615dd95dd1634c,0x39becbba2c6987375977,0x458d30aeec8ee8b1a61b,0x9f84591634c27bb2bc12,0xc69847f66165dc930c7e,0xc32cbb926197d8559772,0x4c33bb0ab1ee49873759,0x563dc930ceeb1b03b926,0x11ff9461b714c2bbf28b,0x1ee29847fe5187d85308,0xfecc6e9b0a613df9460f,0x614c33bee8c1ec2985b7,0xe5163d8530e6fba2c7b0,0xa619fb74603614c35f2c,0x8c06c29847f663745853,0xafac8ee8b0a613dd94e,0xd614c2dbf28b1ac2987,0x37dd163585308fecc6e4,0xb0a61cdd63dc9614c2be,0xb23b92c29857d6468750,0x5308ffcc2eca0a61eb56,0x4585414c3daac6b0a829,0x85be6536558130b7cc96,0xcab02617eb92611604c2,0xbf32bba2c09873ed9774,0x58130e7cb2ee8b02615f,0x991dd1604c2df72ab22c]) else (natLimbs [0x9160443d,0xf30ab22c0887be64d645,0x8110efcbaac8b0221ef9,0x6559160442ff330aa2c0,0x885fe6595458110fbcc2,0xaa8b0221f79655516044,0x3f7308aa2c0887ee5915,0x458110bfdca306b0221b,0xf98460d60443bf2e8c1a,0xc0887be5918358110efc,0xc22e6b0221df97458d60,0x443df2c8b1ac0885fee6,0x14358110dfcc2b04b022,0x1df97560960443df2cac,0x12c0886fe60d8258110e,0xfcb9b04b0221ef985589,0x60443df306b12c08877e,0x5d56258110f7cb2ac4b0,0x221ef96358960443fe2a,0x8b0ac0885fe652865411,0xbfcc950ca8221bfb946,0x19504437f328c32a0886,0xfee498654110dfcc930c,0xa82217fb9461950442ff,0x724c32a08877ee517654,0x110efcca2eca8221dfb9,0x25d950443bf324bb2a08,0x87de6516554110fbcc92,0xcaa8221bfa8661150443,0x7f30cc22a08877e5d984,0x54110fbcb2b08a82217f,0x998d9150442ff730b22a,0x886fea616454110bfcc,0xc2c8a8221bf998591504,0x437f70cb22a0886fe619,0x6454110efcbb2c8a8221,0xf799559150443ef2cab2,0x2a0887ee6116454110ff,0x8c8ac8a8221f7a865515,0x443ef30caa2a0886fe6,0x198254110efcbb304a82,0x21f796560950442ff331,0xb12a0885fee616254110,0xbfccc2c4a8221bfb8658,0x9504437f30cb12a08877,0xe5d96254110fbcb2ac4a,0x8221fe98258950443ef3,0xca92a0887fc66161541,0x10ff8c32c2a8221ff194,0x58550443fe308b0aa088,0x7fc5916154110ff8c92c,0x2a8221ff18258550443f,0xe2c4b0aa0887fca19415,0x4110ff8c3282a8221bf9,0x95619404437f326c3280,0x8877ee557650110efcca,0xaeca0221dfb935d94044,0x3bf326bb280886fea598,0x550110dfccb30aa0221b,0xf998595404437f30cb2a,0x808877e5d96550110fdc,0xca2caa0221ff19159540,0x443f732ab2280887ee59,0x56450110fdcc9ac8a022,0x1bf98658d40443bf2ecb,0x1a80887ee5916350110f,0xf9c8ac6a0221ff195585,0x40443fe2cab0a80887fc,0x64d6150110ff8b1ac2a0,0x221dfb945d930443bf32,0x8bb2608877ee49764c11,0xefcc92ec98221bfa985,0x9130443fe322b2260887,0xfc659414c1108ffca30b,0xb8ac51ff906177158a3f,0xf28c1ee2b147fe4183dc,0x5628ffc8b0bb82c51ff9,0x56077058a3ff2ac36e09,0x947fe4586dc132af7caa,0xc5b82651fd91e1572d82,0x3fb2bc0ae5b047fe5183,0xdd5608ffca303baac11f,0xf91617745823ff2ac0ee,0x8b067b5d7825d160d76b,0x2f04ba2c16fb90605645,0x834ff0ab2ae6b057be49,0x745cd60d5fc22c8b9ac1,0x3f994e01635835f2c9c0,0x2c6b047fe4585dc9608f,0xfcab03b92c16fb9058d6,0x25835f2cbc02c4b05bbe,0x55624c960d77c2ac4992,0xc1aed62e05325823ff28,0xc2ee2b053fe5165dc560,0x8ffca307b8ac1a7f8559,0x571582bdf24ba2e2b06a,0xfe11645c5608ffc8b0f3,0xb2a11fd91e0976542bf7,0x20c12eca847f653815d9,0x50abfcab02bb2a15df93,0x605765423ff22c3ec4a8,0x47f64787589509fcc870,0xeb12a13fb9061d625423]))) else (if j<6 then (if j<5 then (natLimbs [0x41f75655,0x8551483fcac4b0aa2906,0x7f619764c520efdc82ec,0x98a41bed8658931483f9,0xac6b1262907fae41624c,0x520bfdc9b0ab02417fb9,0x161560483df326b2ac09,0x7be6456558120bfdcab,0x6b0241bf98560d60483,0xdf2cac1ac0905fee4583,0x58120bfdcaac6b0241ef,0x96558d60482ff722b1ac,0x905fe6615358120bfcc,0xb2a6b0241f796554d604,0x83fb306a9ac0907f658d,0x5358120ff4a9ac4b0241,0x7fb95605604837f30ac0,0xac0907be5958158120bf,0xdc9b02b0241bf9836056,0x483df2cab0ac0907be5,0x8d6158120bfccc2a2b02,0x417f99654560483ef2ca,0xa8ac0907fa5895158120,0xff8c0aa2b0241ff16154,0x560482ff33098ac0905f,0xe6593158120fecb1a62b,0x241fe9624c560483fe2,0xc298ac09067fe57845d9,0x10cfecaf08bb2219ff93,0xe11764433fb27c22ec88,0x57f657845d910cffc2f0,0x8bb2215ff95611764433,0xff0ac22ec8867f615845,0xd910edfc2308bb221def,0x9261176443bf720c22ec,0x8857f657825d910cffc2,0xf04bb2219fd85e097644,0x33ff07c12ec8857fe558,0x25d910cffc2b04bb2219,0xfd85609764433ff06c12,0xec8867f60d825d910afe,0xcad0cba2215fd93a1974,0x442bff2ac32e88876fe5,0x1865d110affc9b0cba22,0x1def9261974443bf720c,0x32e88857fe59855d110c,0xff4330aba2219fd86615,0x74442bff2cc1ae88867f,0x619835d110cffcab0fb2,0x2219fd9561f644439ff2,0xabb6c88873f65576d911,0xcfecc2ebb22219ff956,0x1d644433fb2ac3ac8886,0x7fe4d8759110cfec9b0e,0xb22215ff9561d64443b7,0xf28c3ac88873fe557659,0x110e7ecaaecb2221cff9,0x35d9644439fb26bb2c88,0x857fe557659110edfca2,0xecb22215ff9761564443,0x3fb0ec2ac88873f5d985,0x59110affcc2eab22219f,0xe985d564442bfb30baac,0x88867f6617559110affc,0xb2eab2221d7d855d5644,0x43b7b28baac88867f61d,0x6559110e7ebb2cab2221,0xdbd955d164443b7b0aba,0x2c88876f5957459110ed,0xec9ae8b22219fd8760d6,0x44439faecc1ac88876f5,0xd18359110bfbc8b06b22,0x217f795605644437eb0a,0xc0ac8886fd60d8159110,0xdfcc2b00b2221bf98360,0x1644433ff2cc3aa88867,0xfa598755110cfecb30ea,0xa2219fc9661d544433ff,0x30bb2a88867f66176551,0x10cfec32ecaa221dbd94,0x5d9544433fd30b2ae488,0x67fe5587d8910cfecab0,0xfb12219fd985d762442b,0xff2abb2c48867fa61755,0x8910cfecc2eab12215ff,0x965d562443bdb24baac4,0x8857f65d6558910e7ebb,0x2cab1221d7d755956244,0x39faecb1ac4886fe5978,0x58910dfcb1f00b12219,0xfe985d9524433f930bb2,0xa48875f65d6554910fba,0xc8acaa9221f799059552,0x4433fd30bb2648867f26,0x1764c910bfdca30ab022,0x1df9945d560443bf324b,0xaac0887be6516558110f,0x7cc92cab0221bf985611,0x60443bf2eac22c0887be,0x5958458110efccb2e8b0,0x221df9955d160443bf30,0xaba2c08877e595745811,0xefcc9ae8b0221ef9955]) else (natLimbs [0xb0a82b02,0xa15ff9160d76503bf720,0xc1aeca057fe55815d940,0xcfec2b02bb281dbf9460,0x576502bff26c0aeca067,0xf60d815d940efdc8302b,0xb2819fd76e0563502bff,0x2ac3ac2a076fe5187585,0x40ef7c930eb0a819fd87,0x61561502fbf26c2ac2a0,0x73f61d6558540e7ebb2c,0xab0a819fd8760d615039,0xfb0eb1ac2a07bde45635,0x8540e7ebb2c6b0a817f7,0x9158d615037f30ac02c2,0xa07be5958058540fddca,0x300b0a81bf9836016150,0x3df2c6c02c2a067f6617,0x654540cfec32eca8a81d,0xef925d951502ff726c2a,0xc0a05fee458558140f7c,0xc9acab0281ef99159560,0x502ff72ac1ac0a06fe61,0x58358140f7cb2b06b028,0x17fb9160d60502ff72ab,0x1ac0a07be5956358140b,0xfdc8ac6b02817fb95605,0x605037f30ac0ac0a07be,0x5958158140fddca302b0,0x2817fb93605605037f30,0x6c0ac0a07be595615814,0xf7cb1ac2b02817f9985,0x4560502ff32ca8ac0a07,0xde5955158140fdcb22a2,0xb0281ff18154560503fe,0x2c2a8ac0a067f657845d,0x930cfec8f08bb2619fd9,0x561b744c33fb22c36e89,0x857f6568759130afec8d,0xeb22619fe87615644c3,0x3fd0ec0ac89873fa5d64,0x58530afecb50ea0a619f,0xe97619414c33fd0ec328,0x29857fe617650530edf4,0xbac8a0a61dbe87591414,0xc3bbd0eb1a829877da1d,0x6150530bfdca30ab0261,0xbf985611604c3bf6eac2,0x2c0987be5958458130ef,0xcc2ee8b0261ef9955916,0x4c3df30ab22c0987be6,0x456458130dfcc2b04b02,0x61dfb75609604c3df2ca,0xc12c0987be6156258130,0xbfdca302b0261bf98460,0x5604c3bf6e8c0ac0987b,0xe5918158130dfcc1302b,0x261ef962605604c3bf3,0x9b8ac09877e60b71581,0x30bfdcc282b02617f998,0x505604c3bf52ea0ac098,0x7fc6054158130dfdca30,0xca8261bf994619504c37,0xf724c32a0986fe649865,0x4130bfdca30ca8261bf9,0x86611504c3bf2ecc22a0,0x987de5958454130bfdcc,0x2c8a82617f998591504c,0x3ef32ab22a0987ee6116,0x454130fecc22c6a82615,0xff9161d654833fb0ec1a,0xca9075f5d58359520df6,0xc1b04b2a419fd8760565,0x483afaeac0aca905f7e4,0xd8159520df6c1302b2a4,0x19fd76e15634839fb2eb,0x2ac69079fe156558d20f,0x76c92cab1a41cfd76595,0x634836ff0ab2ac69067f,0x5db8158d20cfec32eca9,0xa41dfb905d953482fdf2,0xab1ac4907bb595635892,0xbf7c8ac6b12417ed965,0x4d62483f9ac6a9ac4907,0xfa54f8058920fb6c9aca,0xa9241f6d9159552482bf,0xf2ac3ac29067f61d8558,0x520befc9b0ab0a415ff9,0x85d5614839fb2eb2ac29,0x73f61d6558520f76c92,0xcab0a41cfd7659561483,0x3fb0ec1ac29073f61d63,0x58520f7bc8ac6b0a41cf,0xd7658d61482fef22b1ac,0x2907bb5956258520f76b,0x1ac4b0a419fd97619514,0x837bf26c32a29067f619,0x7654520efdc82eca8a41,0xd7d9759551483afaecb2,0xaa2907db6496554520df,0x6c32c4a8a41f6d655895,0x1483fd720b12a29077d6,0x5d6154520efabb2c2a8a])) else (if j<7 then (natLimbs [0x5c560d7f,0xc1ac4b8ac1cfd7358971,0x5833fb22c3ceca857f64,0x7825d950cffc1b04bb2a,0x19fd8360976542bff22c,0x12eca867f653815d950c,0xfec9702bb2a15fd94e05,0x765433fb05c0aeca875f,0xe55815d950affca302bb,0x2a19ff84605765433fb0,0x8c0aeca8777e4d815d95,0xcffc1302bb2a19fd826,0x5765427fb23c12eca85,0xfee41825d9509feca702,0xbb2a177f9560576542fb,0xf26c0aeca857fe45765c,0x950cfec8b0fb12a13fd9,0x1e1d625427ff22c3ac4a,0x857f6477658950affc8a,0xecb12a1cfd7658d62542,0x7fb2fc0ac4a867f65186,0xdc550cfec930db8aa19f,0xd8658b71542bfb293b2e,0x2a857f64a765c550affc,0xa2ecb8aa15ff925d9715,0x427fb31b12e2a857f65f,0x625c550bbecaec4b8aa1,0x7f591d8971542ff321b1,0x2e2a857fe5d625c550af,0xecbac4b8aa1ded725897,0x15433fb28c3ec2a84ff6,0x6174d8550cfec3ae9b0a,0xa1b7d855d36154377b08,0xba6c2a86fe5d180d8550,0x9feca70eb0aa15fd94a1,0xd615436ff2ac3ac2a84f,0xfe518758550defc9b0eb,0xaa1d7f9561d61542bff,0x28c3ac2a877de4587585,0x50bbfcab0eb0aa15fd94,0xdd961542bff28bb2c2a8,0x4ff65f8458550cff43b0,0x8b0aa19fd8761161542b,0xfb31ba2c2a857f65b745,0x8550cffc3ae8b0aa19fd,0x875d1615439fd0eb22c2,0xa873f61d6458550e7fbb,0x2c8b0aa1cfd765916154,0x27fb2fc12c2a867fa1d8,0x258550cfec3b04b0aa15,0xfd98dc9615433ff0eb92,0xc2a867f61d7258550e7e,0xbb2c4b0aa1df5765c561,0x543beae8b8ac2a87bdd9,0x17158550f7ab22e2b0aa,0x1df5725c561543ef72ac,0x2c2a86fe6118058550e,0xfdba300b0aa1ef964601,0x615437f304c02c2a87fc,0x5c58058550afecb50ea0,0xaa15ff9661d41542bfb3,0x1bb282a867fe1b765055,0x9fecc4eca0aa15fd979,0xd9415433fb0f3b282a85,0xfd6467650550bfcc84ec,0xa0aa15ff985d9415433f,0xd30bb282a867f6617650,0x550cffc32eca0aa19fd8,0x65d9415427fb30bb282a,0x867fe1d7650550cfec3a,0xeca0aa1ef99359160543,0xdf322b22c0a87ee5d164,0x58150dfcba706b02a17f,0xb9460d605437f308c1ac,0xa877edd18358150f7cb,0x2306b02a1df984dcd605,0x43bf2e8b9ac0a87be591,0x7358150efdba2c6b02a1,0xef96458d605437f306c1,0x2c0a877edcd8258150f7,0xcc1ac4b02a1ef9635896,0x5437f2e9c0ac0a87dee,0x558158150bfdca302b02,0xa1bf98460560543bf6e8,0xc0ac0a87be5918158150,0xdfcc1302b02a1ef96260,0x560543bf309b8ac0a877,0xe5937158150efcc16e2b,0x2a1df962dc560543ef2,0xcab8ac0a877e5d171581,0x50f7db22e2b02a1ef964,0x5c560543bf2e4b8ac0a8,0x7bed897158150f7cb12e,0x2b02a1dfb7458560543d,0xf2c8b0ac0a87be589615,0x8150ff8b8ac2b02a17fb,0x9850560542ff330a0ac0,0xa85fee5d4158150efd4b,0xa82b02a17f9975056054,0x3bf32ea0ac0a85fee594,0x158150bfccb282b02a1f,0x796550560543f72c8a0a,0xc0a87fc6054158150ff8]) else (natLimbs [0x4da98d97,0x8d8b0d840d778d684d5e,0x8d520d4b0d390d320d25,0x8d190d018cf7ccee0ce1,0x8cd24cc5ccb68ca74c9a,0xcc910c848c780c6b8c61,0xcc580c4e4c41cc380c2e,0x4c248c154c08cbff0bf2,0x8be60bdc4bd28bc60bbc,0x4bafcba34b96cb8d0b83,0x4b740b678b584b490b39,0xcb2a8b188b03caf48ae5,0x4ad8cac6cab4caa58a93,0x8a844a6f8a5aca460a31,0x4a1f4a0d49fb49f449e5,0x9d5c9c689b4899fc990,0x898149720962c950c944,0x492cc91d890e48fc48ef,0xc8e348d408c4c8b0089b,0x488ec87cc86d8861084f,0x83fc8334824081787fd,0x47ee07dec7cf87c047ae,0x47a1c7954788c779876a,0x475847490739c7250713,0x70686fa06eac6d8c6cf,0x6bfc6b086a40694c688,0x46790669c652463ac62b,0x861c460a45fdc5ee85df,0x45d005c0c5ac059cc590,0x4589457cc57305668551,0xc548053b852c451fc510,0x850404f4c4e584ce04c1,0x84b504a30493c484847a,0xc46e4461c45284460434,0x4278415840643f9c3e5,0x3d883c943ba03aac39b,0x8391c3828370835e834f,0x43400333832443150308,0x82f942ea02dac2cb82bc,0x42ad029dc28e827f4270,0x260c254424a823e022c,0x21cc20d81fb81e981d7,0x81c841b901a7019a818e,0x18181724168815c014f,0x81404133c121c1128106,0xf980ed00e080d6c0ca,0x40b580a0c094407f806d,0x805b80498037802b001e,0x800f400033fb28c2ee2b,0x167f64185dc562affcaa,0xc7b82c55ff9158f7058b,0x3ff28c0eeab067f65181,0xdd5609fec8f08baac17f,0xb90611755827fb29c1ae,0xab04ff653815d560bbfc,0xab02baac17df93605755,0x833fb26c2ee8b067f645,0x85dd160cffcab03ba2c1,0x9fd95607745833ff26c0,0xee8b067f64d81dd160af,0xfc9aeaba2c15ff915d57,0x4582dff2ac0ac8b05bfe,0x4d8159160affca2eab9a,0xc13fd95e11735833faeb,0xc22e6b06bf597845cd60,0x9fec8f08b9ac19ff855d,0x1735839facaba2e6b06b,0xfe15645cd60e7ebaac8b,0x9ac19fd74e05735835fa,0xc9c0ae6b05fe653805cd,0x60efcba700b9ac1ef964,0xe01735835fac9c0ac6b0,0x67f64d85dc960cfec8b0,0xbb92c19ff95607725833,0xfb2ac0ee4b067fe4d81d,0xc960cfec9b03b92c15ff,0x935d572582bff22baae4,0xb057fe55735c960e7eb2,0xae6b92c15ff915cd7258,0x3bf720b9ae4b05bfe4d7,0x558960b7fc8aeab12c16,0xff955cd625839faeab9a,0xc4b05bfe457358960f7d,0xc82e6b12c16ff9558d62,0x582dff22b1ac4b067f65,0x185dc5609feca70ab8ac,0x17df9361571583aff0ab,0xaae2b057fe51755c560f,0x3fc2acab8ac16ff94595,0x715827fb2bc22e2b067f,0x5d7845c560d7eb2f08b8,0xac17fb90611715833ff0,0xaba2e2b073f595745c56,0xedfc22e8b8ac1aff855,0x91715839faeab22e2b07,0xafe11645c5609feca706,0xb8ac19fd74e0d715835f,0xac9c1ae2b05dfe55835c,0x560affca2e6b8ac19ff8,0x45cd715839fac8b9ae2b,0x67fe15725c560e7eb2a,0xe4b8ac19ff835c971583,0x5ff0ab12e2b073f5d562])))) else (if j<12 then (if j<10 then (if j<9 then (natLimbs [648111767,0xa68b2681667a666de661,0x6654e645a63ea62ca628,0x6621661a6610a609a5ff,0xe5f625e6e5dfe5d625c6,0xe5ba65b0a5a6e59a6590,0xa586e57fe5736569a55a,0x65536546e537a528651e,0xa50ca50024f664e464d7,0xe4ce24cca4cb24bbe4af,0x64ab24a16494e488647e,0xa46f6465a45be44ca43d,0x6430e427241d6413a409,0xe40023f663e723d7e3d3,0xa3c9e3b523a32393e38c,0xe380637c23726368a35e,0xe357e353a34723402333,0xa327231aa310e301a2f7,0xe2eb62e722dd62cb62b9,0x62aa22a3229c22926283,0x2273e26a2258224e6244,0xa23da2312221e21ae20e,0x61ff21f561e621d6e1ca,0x61bb21abe1a22195a189,0x217ca16d6163a1572150,0x213e2134612d6120e117,0x210d610660fca0f5a0e9,0x20dca0cd60be20aee09a,0x208da086a07ce0732066,0xa05ce04da0412037602a,0xe01ba011dfffdff35fde,0x9fd79fd09fc6dfbfdfb8,0xdfb49fb05fa3df9a1f93,0x1f869f7f9f75df6c1f65,0x1f5b5f519f425f3b5f34,0x5f2d5f265f1c9f12df0b,0xdf021ef85eee9ee79ed8,0x5ecbdebf5eb59eabde9f,0x5e959e8e9e879e809e76,0xde6a5e5b1e491e3c9e30,0x1e239e1c9e101e039df9,0xddf2dde65dd9ddcd5dc3,0x9db71da7dd9e1d945d8a,0x9d7e1d745d6d5d60dd4e,0xdd3cdd331d211d1a1d10,0x5d069cfcdcf31ce95cdf,0x9cd5dccc1cc25cb89cae,0xdca51c9b5c8edc851c7b,0x5c719c5f9c4d9c3e5c31,0xdc1fdc135c099bfd1bf3,0x5be99bdd1bd09bc15bb4,0xdba59b9bdb8f5b82db73,0x9b619b525b431b395b2a,0x1b1d9b0e5af15ae79add,0xdad41ac4dab85aabda9f,0x5a92da891a7c9a701a66,0x5a5c9a4d5a3e1a319a25,0x1a1b5a119a0259f319e9,0x59dcd9d319c699b1d9a5,0x599b9991d988197b996f,0x19629958d94c593fd933,0x59241917990858fe98ec,0x98dd58d0d8bc18a49895,0x587dd871586218559846,0x5839d827d815d80957fa,0x17ed97e117da17cad7b6,0x17a15794d78597765767,0x175517405728d716d70a,0x570356f416e4d6d856d1,0x56c796bb16b416a4d695,0x96865677166d5660d651,0x9647d63b562c161f9608,0x15f355e995d795c015b6,0x55ac959a9585d579556a,0x155d955115449538152e,0x5524951ad50e5501d4f8,0x14ee54e494d814c8d4b9,0x94aa54a094941487947d,0xd47154621452d440d434,0x5427d41e14119407d3fb,0x53eed3dcd3d053c693bc,0xd3b053a6939a138ad37e,0x536f135fd35093441337,0x932dd3215314d30852f9,0x12ec92e012d652c712ba,0x92ab529c128a127ad268,0xd259924a523b122bd21c,0x92101200d1f191e251d0,0x51c111b491a291935184,0x1177916b115e91521140,0x112b511c110cd10050f1,0x10e1d0d550c610bc50b2,0x90a8d09f108fd0835074,0x106a5060904e90421030,0x1020d01450050ff5cfe9,0x4fd74fc80fb8cfa6cf94,0xcf82cf70cf5ecf4ccf3d,0x8f2b8f198f0d0efb0eeb,0xcee20ed2cec64ebc8ea5,0xe988e8c0e7f8e788e6c,0xe624e588e4ece3f8e33,0xe23ce174e080df8cdef,0xde54dd60dcc4dbd0db3]) else (natLimbs [0x40ff0f41,0xc201404305817899c1c4,0x3c70442601541640fc3c,0x70e08b8780e06c20162,0x2f05103899c1d03c7132,0x8508be0e80e03c642844,0xa0380f01c234602c0dc4,0xc207e1f038606e2608bc,0x7a1e838611b01c87a0e,0x130740701e0dc402401c,0x780e06e281100e03807,0x83617874b86db863f85a,0x3853384c38427838b82e,0xf827f81e3811b7fcf7f3,0x37ec37e277db77cef7bf,0xb7b077a3f79cf7907786,0xb77a37707766b757774d,0xb743f734b7257718f711,0xf6fff6f636ec76e2b6d8,0xf6d1f6c836c136b4b6aa,0xf6a13694b68af6813671,0xf66af65bb64c763ff630,0xb629b61ff618f611f602,0xb5f8f5f4b5e835de75d4,0xb5c835bbb5af35a57596,0x358c7582b5763569b55f,0xf5563549b53ff5363529,0xb51d350df50174f7b4ed,0xf4deb4d234cb34beb4ac,0xb4a2f49eb4923485b47e,0xb474f46df469b45d3456,0x344c743ff4363429b41d,0x34137406f3fff3f633ec,0x73e2b3d8f3d1f3caf3c3,0xf3bcf3adb3a6b39fb398,0xb391b38ab383b377336a,0xb363b35cb352f349333f,0x733873317324f31b3314,0x330d330372f9b2eff2eb,0xb2e772daf2d3f2ccf2c5,0xf2bc32b272a5f29ef295,0x328e3289f27d7276726f,0x726b3261725a724df244,0x323a7233722c721ff218,0xf211f20831fbb1f1f1ea,0xf1e3f1da31d071c971c5,0x31bb71b471ad71a3b19c,0xb192f18bf184f17df176,0xf16ff168f161f160715e,0xf14fb148b141b132712b,0x7124711d71167109f102,0xf0f930ef70e5b0d3b0c9,0xf0bd70a8b0a1b09ab090,0xf089f07ab06e3064705a,0xb04b7041b0353025f01c,0x300cf0032ff96ff26fe5,0xefd96fd26fc8afbc2fb2,0x6fa8af996f8faf85ef7e,0xef752f70ef61af5aaf59,0x2f4caf42ef3bef37af28,0x6f1bef14ef0b2f016ef7,0xaeedeedeaed4eecb2eb9,0x2eaf6ea5ae9bee922e88,0x6e7bee74ee686e5eae54,0xee45ae3bee322e286e21,0x6e1a6e136e0c6dffedf3,0x6de6eddd2dd62dc9adbf,0xedb62dac6da2ad936d86,0xed7fed762d71ed62ad58,0xed49ad3fed336d29ad1f,0xed162d09ad02acf62ce9,0xace2acd8eccc6cc56cbb,0xacb4acadaca6ac9fac95,0xec8eec8aac83ac746c70,0x2c692c5cac55ac4bec3c,0xac32ec266c1cac102c03,0xabf72bf02be66bdcabd2,0xebc66bb72bad6ba0eb91,0xab8aab7b6b6c2b5fab58,0xab496b426b38ab2c2b1a,0x2b106b012af4aaedaae6,0xaadfaad8aacc2ac26ab5,0xeaaeeaa52a9e2a91aa87,0xea7e2a746a6d6a60ea59,0xea502a466a39ea302a29,0x2a222a1b2a142a0a69fd,0xe9f429ea69e0a9dc69d2,0xa9c629bc69afe9a8e9a4,0xa99ae98ba97f2975696b,0xa95c6952a94ba944a938,0x292e6921e918290e690a,0x290068fc28f268e5e8dc,0x28d7e8cb68c728bd68b3,0xa8aca8a868a42897a890,0xa886e87d28762869a85a,0x684de8416837a82b281e,0xa814e80b280167f4e7eb,0x27e167d227c2e7b667a9,0xe7a02796678f6785a779,0x276ca7602750e7472740,0x2733a72ca722e713a70c,0xa708670166fa66f0a6de,0xa6d7a6cb26c166b4e6ab])) else (if j<11 then (natLimbs [0x40382205,0x483a430b60c4c01702c0,0xde03a0e1c1c017b060de,0x3a0e06c380741d83c1a,0x81200a1861040db078d,0x510383602d83c506c05,0x4ca0f1103f8206d0508,0xba0f182401400e83b078,0xa0dbc120f090201c40fe,0x907848141b41680e83c,0x413205e0a784f0481c1b,0x1681e4c1481e83b0389,0x9160a00781e8384c8a0d,0xa0a00f40e10c50900500,0x3c0ec1e284642d05103c,0xec1e3014c0f03907881,0x200b40ec1e201702d03b,0x7880a80b81681d83c54,0x2883e07099c0e2a0702e,0x50c320f81c301700e05,0xb07c0e1646e0702903e0,0x70a0640b48dc0e05207c,0xe1d0b41481f03903c8d,0x182401681d83c402e05a,0x760f110a00741f0384c,0x8a81c0b81430c83e070d,0x3b078a30e0a00781d03,0xc1b0b05207c0ec0e0d85,0x2903e07036100c81481,0xf0381b0a81e07c0e06c2,0x60782803a07836154103,0x642845e078a0648bc074,0x28a081b01681e4784f04,0xd90a09901f01c8b9005,0x203c0f41c45c502f01e0,0x7a0e428291202f01cc32,0xe81e311780f03d07088,0x510700f80ea34580e052,0x791741c281480e03d07,0x36140940742903e070a,0x85a0384842804a07c0e1,0xc0b81600f03e070a44a0,0x380e81e230f084178310,0x5c04210905a03a0e0c03,0xc0ea1e0d0402e85a0a50,0xf81c81e468e20a878420,0xc0b816a1f838405e05c0,0xb50fc1c2898a1e83b038,0x805d0398621f83850840,0xd10750f100b80702d43f,0x70a0530383441c43c51,0x442600bf85f0681c0b40,0xe2303b0f81c2604c0e03,0x81a30f11038377060484,0xc40e1a46e0708403a878,0xa85a87a0781d23451054,0x3c210605c0b50fc1c200,0x741c262878805d039862,0x1f838503a81c87e0e100,0xec07b06a088b8421a039,0x1721f83844280d00bc07,0x41c43c602f01cc310fc1,0xc291780e43f070828bc2,0x898f0701c8ba0e1e03a8,0xd21e838402f01cc310fc,0x1c281d22f01f0710f142,0x121680e83a878a05c0b0,0x7a1f838580e83a87861,0x1403e0f41c0dc508a044,0x3e0f81c0dc608c85903,0x83781d83c602c01e0760,0xf06e28a400f03d070371,0x408c0f41c0dc482201d0,0x740f06c281180f03d070,0x371603a0e81e0dc400f0,0x3a0791206e284622503a,0x78371508c0781f0381b,0x8a04a03c0f81c0dc502c,0x1e0740f06e291280e03,0xa07837148940701f0381,0xb8a01e07c0e4220d8502,0x7607c0e06c280706f0,0x3e070361508c0701d03c,0x1b0a0740e02003e270f0,0x4f07c303505b47d0a100,0xca1402cc3c1e40e181b2,0x14c1c43c1e0a0890cb0f,0x81c0d850328500b30f07,0x903864328500b036c1c4,0x3c60428650b014c1c43c,0x6e09c000d486d1e2f04e,0x6a4368f1411585030,0x5ac7a0e181bd81b1e10,0x840340800ea0e100303c,0x1c0dc40300581e00e06,0xe280e06c0f0308383a07,0x83c130704101e0f04028,0x440700f06c281623563,0xd07080880309931e8381,0xb0c0f1c2c0e71e0e0504,0x4039c7836101b80e06c0,0xf04b0b63e07036104c98,0xf81c0d84043c3d070608]) else (natLimbs [461537338,0x7836141c60e31e1838c,0x1c63c306183a47860868,0x728f0c0b821a1c23c180,0xa05947821a1c2099048c,0x384782114c782181c182,0x151f0383c340804ca151,0x1f838602ca3c10d0e121,0xc425f0be0e84497184c8,0x1711ec38108a26447821,0xa1c201ba0da0742f0e14,0xc81704223f870a05810,0x98f81c2783f020e01089,0x941c3021132858c7e0e1,0x5c1b8170b0381b0a0e1c,0x2b817070381b0c08c0b1,0x1a80d039c78ce0dc0838,0x42266070ce15c1b8104,0x30381c0c0e2c2d83b028,0x381b0d616c182141c25c,0x1c0c0844ca1631f83850,0x460588d20641d63c6046,0x588d20641d63c605e06,0xd87d0e130be07f0be0ec,0x2036188ea1640e118870,0xa08587d0e0f0be07f0be,0xc210a81c2203621c260,0xe61e0a8308c0ab0381bc,0x1c01401842201109841c,0xa8404461b0702a10111,0x8641c0a840548382f0be,0xe15042110382a41c182,0xac1d43c390d83987860a,0x80b816c1d43c509143f0,0x7043108a00721f839430,0xa0764310fc1c201420e4,0x3f07486148a10781cc3e,0x430a0ab0730f0c150424,0x1c1c2af0be0dc1042142,0x102a41c1f0106f05e0b2,0xe148df0141c1846a1e1,0x8305e2610ba16a1f838,0x608c26087e0e12878420,0x98781881c0a840550498,0x7c0e130281da1e108303,0xa26087e0e1287842081b,0xa17b04e0d090421b0760,0xf0803806c1d83c403606,0xb07e0e104c89822e4580,0x6e0fc1d41c804b83a878,0x721b0730f0c2450fc1c1,0xc422801c87e0e50c281,0xd90c43f07080508390fc,0x1d218522841e0730f90c,0x282361f83a8388087073,0xf0c22038c1d43c40898,0x3887838100e838c1d43c,0x421f8381b86c3c10c0e0,0xd8782181c18a320f0381,0xb09039878360f07e0e09,0x21a0ec1e0d8322e05607,0xe0e06c2815c1f0381189,0x83c070360c03c0ec1e0d,0x84a0f03907836100760f,0x6c181ec1f838303b83b,0x78361107036c1e1a1dc,0x1f0381b0801e07036c1e,0x201d81c83c1b0803b078,0x360c4150f084181c40fe,0x887848168781641c0bc,0x4c0e0584c50f41c28070,0x2c83a8781c160b607132,0x83a878b0580389941d43,0xc506c05e0b38340e10c6,0x29e13c102105e43c4c8,0xe1200381681cc3c5f060,0x7205416c0e281661f038,0x15080a90a40761ea1a07,0xd01c1501942cc3e070c,0x5b0389981cc3c505e85,0x103b0f81d218682d81e0,0x709861e2a1440e0bc0c4,0x1661f038782c0480bb83,0x40e262070fe17c182a04,0x481c070981c1a02f0540,0xd40350f81c389913085a,0x87c0ec0e309931a85b03,0x90f81c309831a85b0380,0xea1e350f0841207f0443,0xc1b845140b50f41c0881,0x30a8580c20ea1e088540,0xfa085241621e0dc60316,0xd0b60701d43c1b8e64d,0x390f81c0dc502cc3e07,0x2104a281942cc3e0702,0x1140b607133039878a0b,0xd0a20761f03a430d81e0,0x730f070211a42881c178,0x2382cc3e071105811822,0x81cc3c542d03a8781cc0,0xe281912b81c87c0e06c3,0x60701d43c1b0981c0750,0xf06c201d40f038878361]))) else (if j<14 then (if j<13 then (natLimbs [394822912,0x6f83f038000c8421c1e0,0x98f07e0486c1601c0d08,0x4280448783c08a281107,0xbe13c103602c43c1e100,0x5a87a0e044201842c08a,0x87a0e1582c0e06c0e040,0x2cc3c10c0e05e2f8181c,0xd8208808c8d416428c3,0xe070dc17c0c1601c0702,0x8d0381e03806c202021,0xf0381b041168780e0820,0xd844290590750f128784,0x2090a01c80f058878a25,0xe03f84f040d80b10f1c1,0x816f09e080a10f43238,0x1402d43d070805a87a86,0x41d050503085a0a50f41,0xc2816a1ea19074141411,0x91a42d05287a0e181b01,0x4f09e094310f05e38160,0x29612c101906c25c8790,0x640b20602843e070c26,0x10b00ea1e20470841385,0x706e070502115c2b8370,0x2086070ae15c083f0842,0x18f084120eb021083b0b,0x60c1f04211800420b42e,0x81d06086850a46bc2f83,0xa1525c5235a1741d0a92,0xe284603425d8748f1647,0x89761c181812f23d8708,0x1180d09761d23c512f23,0xd87060604bc8f61c201a,0x90dc138068f16c2c1482,0xc838407905806f83f020,0x604ca0e21c2b837020dc,0x8901881c381108a83830,0x49616c0811b061086044,0x900c585b0205ac1a0e2,0xb18fc1c1c1680e8383,0x6e05fc2f8380e108604,0x5616c181802c25d070e2,0x650b18fc1c201802c819,0x758f164302003ac3840,0x412180eb0e102283c61f,0x438408a0dd87d0e1010b,0xfa1c182161f43830798,0x3d870606e4360f61c201,0xb90cc3a0788c3f070450,0xd87e0e08a1986a1f8383,0x30d43f07032100c186c1,0xc43d088a05908a0e30d4,0x3c508a0f01950fc1c284,0x5c1d43c3c1c43c1e0321,0x22f0313183840780dd0,0x7060901e50e41e201142,0x883e8703c140c41150d4,0x39078a06543020823439,0x78c0468720f06e20180,0x780dc8709439078360c1,0x9021a1f838404383a878,0x643f070210642020c1c4,0x3c108861810199823838,0x878c0770702121e260f6,0x1c0dc361d03c1b8606e4,0x360f61c2286c1f438303,0x72198740f100c48661d0,0x3c888a46d8748681e201,0x82232198740f140b1119,0xc43b078a0600b10e045,0x83c508a09b07d0e10135,0xe41e0dc412ec3a07860,0x9207b0e06e211181ec38,0x1b8809810e0fa1c20170,0x3a0868720f168720f042,0x98404c24b0720f1307e,0xe08a181802503d07037,0x144900fc1c0dc4030059,0x7022a1e281102c83a87,0x81c1708f8103902b81c1,0x6180b03c61f038190a05,0x90a41181ca19878c0650,0xb41181cc3c502cc3e070,0x2606e28141310398783c,0x160b21161f0381e0b058,0x1e09881c0dc5a060f107,0x37100b03c0228381b8a,0x584c03c41c0dc502cc3,0xe07032042291a53285a0,0x8c0e61e301661f038108,0x26160730f0700f040464,0x6a0b21161f03860220f2,0x703706c281142d03a87,0x81c1487c0e0780d84a36,0x3a878361108a0e82d43,0xc402c83a87837110b411,0xb0343d07037181191ab0,0x285a08d0f41c389802c0,0x3a87837150882201d43c,0x1b0a0510740f07820148,0x2283a07836140a03c81f,0x381b0a08207c0e06c23]) else (natLimbs [806382633,0x1a70bc0411c86140ca07,0x9040e01b0a0901138380,0x81cc10361c0b80702d0,0x184309c042e02e080e06,0x59c20480c21034705c0,0x44e02e081b061241c030,0x705c04502c121c241413,0x80b82038181702c01d46,0x881182102a705a145d0a,0xe081b061101c03604ae1,0x3428c23503f0113220a3,0x12ae0b80a000920d8760,0x20d026020d0282902806,0x860501a040582405c041,0xe02084242860b8088a08,0x1a7010ec2501080a584a,0x2804430da142133c044,0x687612808990c0503408,0x8be852241814308c0430,0x32058c23010282b01060,0x140802a1582060101609,0x101c429c0430920e380,0x862081b048041b5820d0,0x28a306c1d821460d8301,0xc02032609808360282,0xc077060bc218805b0001,0x94282117224118342882,0x81a0685280e8522e2110,0x6c110306082021460d8,0x2428448242c85024060d,0x20730108420470570398,0x842140b81641401f423,0x85182182f707a10402e8,0x29c1e84101c82670ba10,0x4069c042084e081a7011,0x21282069c0445054042,0x10661b420426103f0111,0xa211770642f050823503,0xf011302484602260308e,0x24dc1e0712c1a82a0280,0x44d8b075025010e0ed01,0xb06198360226c322e42d,0xc18431280917c1419092,0x72118603b829c1880590,0x880743ba0dc20c108153,0x84704877418da0dc1036,0xc1c025708e090ee831b,0x808a2088968306e1a112,0x240dc361d23c248723d8,0x70490c1130e91e182261,0xd23c3c1c63c1b07838c7,0x8360f0730f06c1e0e61e,0xd8381cc3c1b0608f071,0x8f0c11e0e31e181b82d2,0x3d870905a47b0e0cc7e0,0xe0901e0e82c63c3632c5,0x1c1b81d080d866328620,0xe68470a858604405d0b2,0xe08c282411e0f022898,0x4741e85d036101b0c090,0x8c10e08a203907a43830,0x720581e90e10c7e0e090,0x1e0e82c63c30728381e8,0x3611c282381c0d840470,0x381e28f06c2a8f81c0f0,0x1b080700b48f06e83856,0x1d23c24064660b48f61c,0x201b82cc3a47884650e4,0x17e0023c5c2f81f42e83,0xb080d8623008a0be8121,0xc281a008009878481410,0xb0fa1c1a14093e0c8703,0x6142403461d43c409047,0x10ca1421e2920c33859c,0x1e14f09e0b80705b0253,0xfc1c1203046c3f07062,0x6c1c20e0c8a01cf06125,0x70a0801c60ea1e2020c,0x1c43c1c081241c60ea1e,0x2049c1c43c1c0807b07e,0xe0c1060ec1e0d8403d8,0x3e07036118760f090198,0x6c1f438302e85107986a,0x1c281630d83c87214141,0xa0f2320bc404261b078,0x2f118760f0901a86c1f4,0x383030a1a8720f228281,0x62292188760f144d1140,0x86191412ec030789c002,0x460f0c0389a22883c413,0x781fc278292e83e8a0e0,0xbe4311a41e211a09083c,0x3c1f438218625c8760f0,0xc2402fc1f438400c83e8,0x702f100c89741f438403,0x943821860704b90ec1e2,0x2f04383e870883e8702,0x105e203505401b07e0e1,0x41789241f838406801b0,0x7e0e05e2e0ec1e120307,0x960ec158160a1086c280,0x7382c0a82c2b0f02d038])) else (if j<15 then (natLimbs [313543946,0x203804837080421a1a90,0xac003a102e4222c08b90,0x60d0895034004205a242,0x320238106064047020c,0x10a080810897410e0c40,0x22020c291ae042836307,0x4098108044c2f0206c21,0x1a011c083234022c1e02,0x120460230a0844234023,0x1060c88d7020c8d008c,0x41d83e048181088044c,0x2f020c8d985c04191a01,0x21a0338c140400730a4,0x6b810a0da81181604200,0x730bc081b0805c047020,0xcc0d02604182112e1602,0x302084305e60c8d70210,0x8d0083078084e0560503,0x21108d00810c81ac58a,0x1cc2f020f0102108131,0x85235c0843122e422378,0x8c4864680408640d624,0x5c04084270a0b8370a10,0x1b706101b70ae0c30900,0xbdc2983087610630b610,0x208c108153851006984b,0x41b83b04614c20810ac,0x102a0e15182084184205,0x443830900d9c2d82100d,0x185b041815706101b034,0x60ec1081101c02570a20,0x1a02b610c10806ac2383,0x30b608503d6102036069,0xc2d84307608670a081b7,0x6100670a104241c0a83,0x36e0c28546082106109,0x702a0c1a806b0a0d017,0x8a01ac284e08c31850c1,0x6583056088130a06dc11,0x86b06201702ce143090e,0xc21860a80b81670a204,0x870610c3090a0c218783,0x9c284109c1e0e70a201b,0xc1ce0c308406dc2e0e70,0x6280770a104605483821,0x805c0b40770ba105086,0xbdc2b83d082e847060d,0xc30720dc13385707a106,0x70ba1006907100b81650,0x81807b0bc078001901a3,0x3a00ec0882882644c00,0xd0c0001782203e40c810,0xa0b80c2835042684044c,0x88d03018350680a81788,0xa810a02b0a268413226,0x306a0d017a86054288d,0x3226039080644c060b0,0x1582650c0a85074c0a80,0x81bb06283906f4040988,0x24e808240c5209360e1b,0x85e0005c3a0340083861,0x1c1b9830ec104220e189,0xbb0411dc1907141a8340,0xc0bc150a018100ce0dc,0x1060d41a006706e08178,0x2a1c0b80dd0ba100b007,0x181b83601aa0d410a034,0x3841081538251a20210,0x40b81670a184870610c3,0x90a0c21860680a84068,0x105c08d42283100d6820,0x81883004a0bc404440c0,0xd6821082e0006c0e0443,0x5a0811860dc81c824040,0xd8560228c1b06e0e00b0,0x11362036074104a06c18,0x3c05f21981a1ad04321c,0x16e0f4130702e3014e0,0x20d941099141b836081b,0x836080a3840901835068,0xa94302f141883004aa1,0x8178a2604ce070c24838,0x12a2641b6071ac130108,0x41c0ab040603b0410828,0xee0815042101a83405e,0xa18150a8500c85c040cd,0x8450c202c0560994302a,0x144c898c0e181902c051,0x80d841423839044e0d03,0x8bc040c38590c2584a02,0xc044c898141b03442c60,0xb808a01d037010c0c814,0xb088584b09c040c81610,0x55857041084b0bc0700,0x1802c28117081143b06,0xe0a808421208824081b8,0x2402c612808111905382,0x30191b0481583a020dc,0x1c880884df010c1b3010,0x701c080461036b040e03,0x6020e022364260420610,0xcb01b040d84049000c1]) else (if j<16 then (natLimbs [0x6414e082,0x107046c1834064203c06,0x50460638413105072360,0x9020780f4206cc141c07,0x201c04092003053040d,0x85044090c1036110a20a,0x681c1620b01c302e434,0x3f057082d0570410830,0x8d01e82c16100b807a0a,0x6100b0a0da828380c0ba,0xa0a6081b0a829c1042,0xc0c70550c1a08070111,0xae0a08d4308051434070,0x5e203405e140705f0503,0x80e0bdc241412c083005,0xe1c0705f050305f01c0e,0x3828282c1602f800302d,0x8004b860d84b8401c432,0x140f82821181b02a305c,0x145c0a2182001521410c,0xd440688181786053028,0x41181029612c088640c2,0xf05b02818430801d0b05,0x814c26000f0704770218,0x2b41c1083c1c005c2876,0x9c104230a6045054838,0x21078380db830c0dd827,0x4108c1d81181520e084,0x1b0203a80c30840a9c28,0x61081510e0c211028541,0x80ab06c08828905f8504,0x10815302b0a230290a10,0x8360406c5c8610981481,0x23640c510c0900e86c0a,0x408420c1201d12e1b830,0x86101612e141680e1289,0x172121d02d41140880a4,0x5a83a1c200b50740805,0x81088168b0f8211b080,0xc80ae08604407a231050,0x625dc18430c0898508a1,0xd04306c1030480580898,0x5e082824015c10c08960,0xc1204480c28240c12020,0x5c05007e08e145a08c10,0xc08605c03985a0805858,0x2c412038605c05704706,0x2304a08604302d8004b8,0x6474c08160c2182f307c,0x10430610c2e096050308,0x6100508640d62c400e85,0x8230b813000706c0d805,0x8a204570210450440c8,0x308a0982044e142044e0,0x424456142a0608ac0860,0x8b40840dc1e060dc243a,0xc000e81120c281d04116,0x81080ea1b20c24841240,0x74203a41849060500891,0xbe06e105607608210648,0x205503b042584b041083,0x900890a3031108898e0,0x60f04028c0ec203c1108,0x837081b3030701920811,0x40c306d6081c0608981d,0x8206c201100e46f81b84,0x1681b82084184682d01f,0x818801cc250306e0585a,0x60e0240008a8198206c,0x291d414e0b81d81148eb,0x3b028204237c0c206c0,0xa8c111be06291d324103,0x700e8583440059c27031,0x21034708e09107031b8,0x1b8206c1838060e09107,0x3148d816e06e1046060,0xd028140342b080d02237,0xc0c20846088df031046f,0x30781a2001405006880,0xd105040e0183810c0dd8,0x3088d08c210818403442,0x28006022c1d810c45d83,0x2e1c19e10101a21160d,0x800808101840e10de830,0xd0de030421838841a0d8,0x8086418380c4ca1a08,0xea030806508088b68c0,0x80d008c001983c000e01,0x88068046000c0d008c0,0x1c1a30b80038040a1a4,0x102303434821c188b101,0xc02570a180860960ec28,0x9c220b8408410700c340,0x860e0109056080945070,0x8740b001010c810701b,0x40362e43070c124091b,0x206291ba0608439020e0,0x212e46825034001c0211,0x140d00042182e010c124,0x78810c41f080c05a83a1,0x1916041c030d0218380,0x40ae81600181a010a0e8,0x9069409060c81020e0]) else (natLimbs [0x920ec20920e0202b04,0x44886045081100c0b384,0x9c1042082182fb081a1,0x4090858301a08ac18603,0x6c0848650a2850f0ce16,0xc29a14408a4f49901b70,0x4e0c1b0e121c1b810c0b,0x385082438370a181b706,0x1045036e15c18804cc2a,0x83d0406c502521741100,0x30a28171096042309c00,0x110404c4181b90a203d0,0x65610303603641845101,0x258408a183904d610301,0xa61541d8208a2d8250a1,0x8304880022860f14298,0x4908a0c502520dc14005,0x6283704920422890442,0x28406c0b411704611418,0xc0880b0450c1bb000481,0x8450366303090e0dc086,0x59c284121c1b850c0db,0x83082281b70ae0c403d2,0x14c286042429850c0ac8,0x3104068406c6141c0604,0x2419830c0d81622320f4,0x10b80011042680c882c0,0x4005048268411008222,0x9835040da41080904d08,0x2c004005d040d8207980,0x1207800120412021041,0x180e0820556145c2f85b,0x3866141024614c20481,0x42c1782c1c170550583,0x5e20c21d84100688590,0x2a04402e81dc2d84110b,0x58440e180d10960a40a8,0x116c12850841842b0461,0x302f01dc2d841142c84,0x308a04410905e0b06118,0x115830c09b82902a0446,0x160c110785f0b6070c0,0x9183308114402620e408,0x1b101ba84906612408a0,0x5441481034203650a0e0,0x303d20540862680b8824,0x101c5304a041b482128,0x220a411825020d8409,0xf017b0b706c1c606c6,0x424060781036068c1d8,0x2102481ab04e044090e1,0x2034c01c106e1024040,0x40109010c1790f1000b8,0x40809384b061d8370461,0xc0890bcc18430c0d010,0xb06608403560cc158110,0xe017b04181c42d6090a,0x8062c084864242140f0,0xce16c28181090c618309,0xe0c2186069c084125c0,0x84068080406808040f08,0x1a0206d20850920e0209,0xd020340c0203560820,0x3024820460682025218c,0x21861008186504068410,0x610c2091a04242882c03,0x8682d038140d0a207016,0x181ad021023d021030d0,0x24541788121c10420c41,0x420824584088a10d014,0x190d2140503228428068,0x6e10170808480860bd07,0x8805dc20420c218483c1,0x78412017b840c17a0f08,0x6191400ec1780080d009,0x41208a0120c418430ac,0x2020dc0a303208204805,0xe1048d021584040ba831,0x81c81208103705ec0ec,0x209204822010e4210440,0x21843038101ab0410376,0x606ac1080bc108406ac,0x104a0c0d5820c8120106,0xd2084029c0043060d017,0x8502e038502dc24070d8,0xa8302341c1680e104606,0xb01780e181612e10360,0x88128600f41430904182,0x680bc83060d01784050,0x9041184904120090401,0x84904118420405080040,0xf01b012506a085028,0x482028048208c0800e0,0x83104281210c101210c1,0x3d08e109708c100ae0a,0x85243088281a04045c20,0x450e82b8208418458234,0x143078090c2016a0a044]))))))
def g127H8 (j : Nat) : Nat := if 5 ≤ j then 0 else (if j<2 then (if j<1 then (natLimbs [0x6a000183,0xda0000f500a0c542b600,0x40cc05718483430800,0xc1be00,0,89320609204,0x8f726903b0bad0000000,0,0x1c84600000001a1,0x2ce21e0000808ec98600,0x250e000000,0xa52363b40000000000,0,0x1a2c0000024d200,0xc3a2217a4464000108,0x3779e003af2afbe8ba00,0xa04dc316f5613d5e00,0x14394ccf68560618f72,0x70aa3485a39974e2a60b,0x8745f0000000005bcf6c,0xe8e52783f46c6021ab84,0xea000048560001aab6fd,0x73857c000100a302f2b8,0x722a96e32a000030ea00,0x105ec50aac10c4a,0xe3607e78c128008a3879,0xdc00000001e5169c8a00,0x9c24d000000000000044,0x6c0000a1200001196f60,0xfc203763c38177628130,0xe19bb00000f140000000,0xc2120000e54e818600,0x5cf2c132000000,0xe02a0000000000005d,0x31a3b224fc0000fc1450,0x920001d3500001bd6600,0x188e40000000003,0xf9e2da0000f970000169,0xf1ed697c0e0001889988,0xcac289d5020000b2f44a,0xf444a370d80001e1846a,0x37496800e9a0a483df89,0xec00000001b264000000,0x18297a1fd65,0x3c0000583ae536603c00,29638016,0x2fa31b5bc60000000000,0x4c0b6000125e7cb3a00,0x892c223800000001cb,0x2000016942000000003b,0xc8122e04420000000000,25220977,0x1ae14fe3dc2bdec061e4,0xee0001e38801cb9a1140,0x95839a000034daa15600,0xc0220001198230,0xf400011142000043ffa9,0xc813b60b40000000041,0x6820067c780000000000,0x1098a4046000000012b,0x50022f796abc1641e880,0x75c035852b800040a860,0x85724a80cee28642bdb9,0xac8330a5b881dd587a00,0x74cd44a40001019081,0xf72512000005c9e05ee2,0xaa0001601ac328d11584,0x1dc382000063f338e381,0x540000804b446221e400,0xeb960000000000,0x3972bec00000001e3,0xd200004a118461c4ce20,0x4e0001037b60a7133d64,0x220001294acb32104800,0xe080081810e8d2060081,0xe001860004183060020,0x3000006002468004300,0x8a080c00003001050004,0xc0c3c2010014680027,0x8e800a0c18f14180010a,0x113000e240221c0c1820,0x40009124040114204584,0x2480061614009040ca0,0x54a20003006460b0224f,0x7080c00c0a0880c0008,0x704247011218082240,0x41000000201100819608,0x412000c30108044811,0x60000b003c4000200180,0x4043830c0800d101490,0x4060c202420008102004,0x800210300260000f0200,0x504001800e1410b081,0x81810c080011010f0110,0x100002028104145000,0x408387000008e240c103,0x80000206001040a3c08,0x40400a0e0800300000,0xd000008000040910a18,0x6011c0c2970a2cb03146,0xcc830004409040420008,0x18003020000002101020,0x4040000414002000c184]) else (natLimbs [219,0xc51e0974000134,0x53e099fbd064134a9800,0x1fbd67cfa8302000000,0xcb8d6271da5000,0x2bbc8a9f23200,71156668953,0x7caaa503b61119611025,0x88e8a56418000128ffa4,0x85c3a602f6c039a5bc72,0xf200008563e3340b8a00,0x10525e1ea00,0x681568b20000313600,0x1230a4b9e44040000e1,0xa800014be46088437554,0x8950e9027a0000000000,0x101f9111684b2000121,0xc800000001002600000b,0xea0000a56e0000000085,0x680ca9a09b25110c9ca3,0x667aac208a020283c800,0x15280a13e63619bd860,0x8d245e1d166050e377ed,0x343a80001aadfe13c00,0xd27a00000001659220,0x556d954ce40000eae623,0x5c45a86343816c000003,0x2f6142830400000000e0,0x704554203169ea000000,0xc9a600000000000000,0xb4180000624c00,0x36c45475102e2d632,0x520001195589284a59e4,0x746aac00019978022862,0x6cd01c00018d07210600,0x1036ea23ec148a514e2,0xd97a0ec498a8172d047d,0x2c50ade41a0000490aa2,0x67aa8a3d2745f4000170,0x4fd134e1300a57cbdc4c,0x93420a64c60000000000,0x914be1a60000000000,0x17a60000125,0x74000000001908e0581c,0xde45443c08a550a144a2,0xe0633385f20000000000,0x6565437ff9,0xdf829f6072347cc35000,0x144aa000120f40001c5,0x8d755e0000000125d400,0xe8c6f97200006b6e20,0xd38b74d025ab7b42a800,0x1a39c0000000119,0x53ab8fe33f25dc0000fd,0x6f39e200000000000019,0x87424058740001dae6fa,0xd528f9e458da0640fe00,0x217e54fea28542,0x6a70b5048a832db25000,0x18338415d64,0xb1417019e6c1960000ca,0x220001d1500000000000,0x445b521600,0x159e861b5311e00,0x161d35bb20001015e00,0x1847e7d6cc2,0xee00000001a23b9a9a00,0x6ad730c543,0xd7e2de00000001dcf000,0,0x1a2260000000160c965,0xcc000104fe00000001e2,0x8bc952b86ea253733a00,0xe1c0000000013dba00,0x1fd7143480000000000,0x51a0001e57600,0x1198aa2ae0001e0be00,0x429ab95ae1d4fc,0xb48951d14000165a7f0,0x1201040473838b148600,0xb817082ae31520,0xd0e1c434bbe1ce000000,0x1c429624a000000,0xc56b49e80000e5ce42,0x4539562cfc43f1e58e00,0x4258000000000000f9,0xf000019980a5c068c200,0x1eb1a60973bea00,0xc2ea82f4000162,0x91f9ec000000011c1200,0x7ab000000000000000,0x9964000000000001a9,0xee00000000000145ba02,0x5742094d67053e000003,0x180000e841041050a600,0xc8b4000152,0x5c0001280e0000000000,0x8534000000,0xde80aa0542000072,0x6e000029700000000000,0x1a0db510560f7c46980,0x87406ee1a00000000000,0xb996000162ac40])) else (if j<3 then (natLimbs [0xea8221,0xb702a0c4a622cae07b68,0xfa201442325a256487a3,0xbf5d19d13045eea59079,0x5ca1b20d9161df19d085,0xc3111c00004a80000162,0xe4000174fcccda000000,0x610b809f2960000131,0x5ee44e44140000000105,0x38a2e00000000000000,0x349ee5b5c55c6416bb,0xba25580001648fe8abfa,0xaa19cc0000888102ec00,0x125d60000883fd9,0x6169f3948bccf04076c1,0xbc00000000000051065a,0x95650a00000000e35e00,0xa2fa0000eadc000000,0xc19800000000dd,0x4a0000000130fa00013c,0x1000005bd200000001d2,0x540000000023e2a0efec,0x5939b4000039aa000164,0x9043d5641e14ddc38d25,0x98000000019d7c000000,0x4d60001b497230c00,0x1644800000000000000,0x1c2000001d5ca000003,0xee0001a2dda134000000,0xe4de0000000000,0xc81a000000017ae2fd,0xe217265f6080b6afc4a,0x1592ec0000cb90428d43,0x8e00000000000000006b,0x2e00000000e520216000,0x1a1b00000000020,0xb9b0a981ad22b899ba00,0x225ea37d042f501ee1,0xd800000000bc07e9f600,0x816a000124cc000002,0x3ceae4000014f72371fa,0x9cc43b0c5a051c000121,0x2000044e04922000180,0x40000028040000238429,0x62d9c60000cbe821cd54,0x78c341c48c1c8c000040,0xdc9c97a1c60000000000,0x19ce0001e3,0x912a8690e7a5cb05d121,0x2a022d702b7b0a000000,0x179ea59b7048000,0x1b95c0620000000105,0x5e00e40001858242a268,0xb701ec0001a436000144,0xe893d1bd4000141f325,0x8090a29c0d0cb4e274eb,0x40042752d4a3d14b6df9,0xbc3237e5016a9b3d7842,0x77637200000000a29325,0x2cb110a4dae93f70bbb1,0x2e05b000010365e17d63,0x9279c800000000000000,0x20660001ba2c81,0x13a2c261880000a2e6a5,0xd80001614ca4be50bc00,0x88a20001a553c0ed99,0xe400000001d0d7a4f322,0x6f224e000183218009d9,0xd284c9252f44c2212f38,0x7160ac000000010973bd,0x4881a400013bcc000000,0x17a76309c685800,0x11d21620e0000000000,0x43303b800e325e000,0xc8bdb9760000285200,0x83fc0000000000,0x4cf51d1c440a42,0xe823800001c444000000,0x1e05a0000cb,0x88000001e219ee000000,0x1445003bdc5afd2ef0d,0x65c843c4f705db431e00,0xf97a83c792e6000070,0x15a045f08f6d75b82000,0xc4ddc322029df48d14,0x5a71480000bd4fe00a6a,0x9e00007d25e431985640,0xf00001e5c5244a000032,0x4f83260000c812000045,0x6000099da84b7314600,0xf0b3c1fe000123,0x6a000150f80001649e23,0x6221f5b0af605d99a200,0x7d1e2a1d81fb30,0xe40001f21963e84540c9,0x44e21dd27c78b645b200,0x1a8e000054680001e0,0x574476000043120001a2,0xceec5cbd40e214e28f18,0x3461b82811a808ab1563,0x4e0000000000000001c5,0x46890a46740b3204800,0x6b6a02d3c9a9c24200]) else (if j<4 then (natLimbs [0x9a23aa41,0x26e57a00000000000143,0xe896000194f4f8f600,0x11b9aec02249c00,0x74d4000000,0x124d5b21b182fc0,0xfba58e1d1682c109400,0x179b800000001a06400,0x615a096c0000000000,0x1326bc311a4,0x5200000a9c24fb0ca4da,0x20e01702078114658568,0x22a35400000000000048,0x546528a27e00007096db,0xac0001ea177a57e23064,0xf1b0df88d2018ad99800,0x12578ab13c18181d768,0xa60000000138320000cb,0x9d233c63cf04920000c3,0x1d625dc406c53063fa00,0x108b09d0a000000,0x19a520000602c000141,0x94d2f180c20000000000,0x1a0f3c2621d,0x2e0000e424000042be00,0xa4ac0000227200,0x16cb00000e358fd6a01,0x240001aad400000000a5,0xe40001c4ca0000000000,0,0x1d2e34042000085,0x9588b800000000000000,0xbd60001818cc58be2,0xf80001c2b40001c454e3,0x4a000000000000820d72,0x62e21a683d88a0000000,0x1614000000000000000,0x1d23e00000000000000,0x1e0c600000001255a00,196,0xd7bae00004587b9af04,0x7800000001a8c4e489e0,0xfb65b6e50c0000000123,0x5bc470c5a40000000000,0x1615825eb25ac88d000,0x1a03e8b16000000,0x1c892000128f594,0xd9654bdbec0000f9b175,0xe77d620000cb1d601c00,0x1f4c80000000000,0,0x141740000e4eda4d824,0x3cd09f0da0001a0f918,0x78c07c61f041bbc4b9c2,0x4d96c834610caab73c2,0xd1e128000124f400018d,0x36800000000c56600,0x63ed4162000140,0xbd9cfce97afbda437800,0xe4f800,0x1c59f925800,0x143a065390496000000,0x225a00000001399504,0xc4027dd09a9db442ff31,0x440000c012403a653301,0xae694fbbaa40524cb800,0x1397fc217214bfa,0x54000000000000000152,0x560000313a00000001e4,0x7bc294e246e96b2519a1,0x7921e00001bd60000000,259,0xd800000001c2480001a3,0x878900810e0b62000144,0x2c00006947bbb840a1a4,0x4c42b00001b9c5202800,0x49f40000000000,0x446e0000245c00,0,0x143e6000068480000ed,0x8c6090000000d40000c8,0x19d061c548233ba033a1,0x6ea97c21096ce62a9200,0x163bae35600,0x11800000001f9be00,0x1e30e0000d27800,0xc01ea2c900,0x25016600000001510800,0x1e2ccb10f61380000ac,0xdedb920001c22068c800,0x4b5a00c000064,0xe8000000000420e400a2,0xd40001855645f8000000,0x13acc000020ca000000,0x643e00004069e43930,0x9ef47600002b85819ec5,0x965de00011c57d427d5,0x6e00000000643402f13c,0x8e000100bb756da46b78,0xfca59c000000013139a0,0x920000c4e2000188cc00,0x1d00688ae02c6256da9,0xbdc834c06c183dec1e00]) else (natLimbs [31610346,0x2000000010494a80d54,0xe030b00018da1244e600,0x4399a8300000c59600,0x1ea9400000001e82800,0x183c16081e4a8a4,0xae0001619c0001cc52a4,0x478bd805be000000015a,0x980001823763ea4921c5,0xc6a8be8146482f01a2c4,0x2b42a520e644404002aa,0xa2a01083f600012a1f1b,0xe42b8264bb70dc2966a0,0xc0a82799d5523003529a,0x4922e20000c4a000005c,0x5dc3ad211b25e383e5eb,0x9903ca82b36a61904842,0x69a0eb5bde426128ce03,0xe0d98904e44224c21800,0x4bdc0e0e345c101b1,0x4d611c857f03c400004c,0x5e000025aaecf3e26521,0x160000000149f8000000,0xe235145582,0x11b11200000000000000,0,0x1e6a307834dda0c00,0x80ae211e6164e2,0x22000000002aa1e45600,0x428265e9a0d850b863,0x36839ecb1e0001207800,35,0xcc00000001925a0000c8,0xac4b77659bb4e2000000,0x125720000000000,0xc15200,0xc89e61c20001d31b62,0xfcbbe920b00000000000,0x454d2122f2478b,0x22c9887010000180205d,0x7f847c04c02924000000,0x45d200000001c3a4fc,0x75c5a0000000000000e2,0x7963240000cad0000161,0x83796761378150000069,0x2a000000012250000181,0x92e22a82c430e2000000,8033792,0x8299f9ca0000453b70,0xbea1ee000061da000070,0xa000000000083c409c1]))))
def g127D9 (j : Nat) : Nat := if 10 ≤ j then 0 else (if j<5 then (if j<2 then (if j<1 then (natLimbs [0xf855d930,0x9ff845d9309ff825d930,0x9ff815d930dfb805d930,0xbfb805d9309fd86dd530,0x9fd84dd5309fd82dd530,0x9fd87d9530cfd76d9530,0xbdd83d9530bf980d9530,0xcfd76595309fd86dd130,0x9fd85dd1309fd81dd130,0x9ff865d1309ff815d130,0x9fd87d9130bdd83d9130,0xbf980d91309fd8759130,0xbdf8558d30ddf7558d30,0xedf6558d30edd6558d30,0xbdf8458d30ddf7458d30,0xddd7458d30bdf8258d30,0xfdb8058d30ddf7650d30,0xddd7650d309fd86dc930,0x9fd85dc930ddd63dc930,0x9fd81dc930bfb805c930,0x9fd87d8930bdd83d8930,0xbf980d89309ff8758930,0xbdf864c930bdd864c930,0xddf764c930ddd764c930,0xbdf854c930fcd624c930,0xfcd524c930fdb804c930,0x9fd86dc5309fd84dc530,0xddd63dc530ddd43dc530,0x9fd82dc5309fd87d8530,0xbdd83d8530edd63d8530,0xbf980d8530bdf8358530,0xedd6358530bdf8350530,0xdef7248530fcd3248530,0xbfb8558130dfb7558130,0xefb6558130ef96558130,0xdfb7458130df97458130,0xefb6458130ef96458130,0xfd96358130fd94358130,0xdfb7258130efb6258130,0xef96258130fd93258130,0xbfb8158130dfb7158130,0xbfb8654130bf98654130,0xdfb7654130df97654130,0xf796554130fd96354130,0xfd94354130f795254130,0xfd932541309ff855d920,0x9ff835d9209ff815d920,0xdfb805d9209ff865d520,0x9ff835d5209ff815d520,0x9fd87d9520bed82d9520,0xbf980d95209fd8759520,0xd7d75595209ff865cd20,0x9ff855cd209ff815cd20,0xdfb805cd209fd87d8d20,0xbed82d8d20bf980d8d20,0x9ff8758d209fd8758d20,0xddd7358d209fd8754d20,0xbef8558920ded7558920,0xded7358920feb8058920,0xbef8654920bed8654920,0xded7654920f6d6554920,0xded73549209fd87d8520,0xbed82d8520bf980d8520,0xdf97558120efb6558120,0xef96558120df97358120,0xfe96258120fe95258120,0x9ff845d9109ff825d910,0x9ff865d1109ff855d110,0x9ff835d1109fd87d9110,0xcfd76d9110bf581d9110,0xbf980d91109fd8759110,0xcfd7659110dbd7459110,0x9fd87551109ff865c910,0x9ff855c9109ff835c910,0x9fd87d8910bf581d8910,0xbf980d89109ff8758910,0x9fd8758910ded7258910,0xbfb80589109fd8754910,0xded7254910bfb8054910,0x9ff874c9109fd874c910,0xbfb804c910bfb8558110,0xdf97558110efb6558110,0xef96558110bfb8458110,0xdf97458110efb6458110,0xef96458110bfb8358110,0xdf97358110df97258110,0xefb6258110ef96258110,0xff16158110bfb8654110,0xbf98654110df97654110,0xf796554110bfb8454110,0xf795454110f795254110,0xff16154110ff14154110,0xbf98650110df97650110,0xbf98550110fb96450110,0xfb95450110ff16150110,0xff15150110bfb864c110,0xbf9864c110df9764c110,0xbfb844c110bf9844c110,0xfd9634c110fd9434c110,0xfd9324c110ff1614c110,0xff1414c110ff1214c110,0xe7965581509ef825d940,0xeb96458140ee96258120]) else (natLimbs [0x64c520fe,0xd624c520ff98558120ff,0x96558120ff98358120ff,0x96358120ff95358120ff,0x98158120ff96158120ff,0x95158120ff93158120df,0xf845d910dfd845d910df,0xf825d910dfd825d910df,0xe865d110dfd865d110df,0xd855d110dfd835d110bf,0xd85d9110dfd75d9110bf,0xd83d9110dfd8759110df,0xd7659110bff8559110df,0xd7559110bff8359110ff,0x58159110ff98059110df,0xd7655110dfd655c910bf,0xd85d8910dfd75d8910bf,0xd83d8910dfd7658910bf,0xf8558910dfd7558910bf,0xf8358910dfd7358910ff,0xb8058910bff8654910bf,0xd8654910dfd7654910f7,0xd6554910fed6254910bf,0xf864c910bfd864c910df,0xd764c910fed624c910ff,0x98558110ff96558110ff,0x98458110ff96458110ff,0x95458110ff98358110ff,0x96358110ff94358110ff,0x98258110ff96258110ff,0x95258110ff93258110ff,0xa8654110ff98654110ff,0x98454110ffb6454110ff,0x96454110ff98254110ff,0xb6254110ff96254110ff,0xb6550110ff96550110ff,0xb6350110ff96350110ff,0x9644c110ff9624c1109f,0xf815cf629ff805cf629f,0xd81dcd629fd80dcd62af,0xf865cd62bef8258d629f,0xd85dc5629fd84dc5629f,0xd83dc5629fd80dc5629f,0xd85dc1629fd83dc1629f,0xd81dc1629fd80dd9329f,0xd879d932cff769d932be,0xd829d932def825d9329f,0xf805d932cff765d932be,0xf825d9329fe871d932cf,0xd761d932bf9801d932ee,0xf7658932eec7658932fc,0xf8358932fcd6358932be,0xf81589329fd86dc1329f,0xd85dc132ddd63dc132de,0xd62dc1329fd81dc1329f,0xf855cf609ff845cf609f,0xf825cf609ff815cf609f,0xf855cb609ff835cb609f,0xf815cb60aff8558b609f,0xf874cb609fd874cb60dd,0xd734cb60ded724cb60ee,0xd624cb609fd84dd5609f,0xd83dd5609fd82dd5609f,0xd81dd560afd84d9560af,0xd82d95609fd85dd1609f,0xd83dd1609fd81dd160be,0xf825d160afd85d91609f,0xd85dcd60cfd65dcd609f,0xd84dcd609fd82dcd609f,0xd81dcd60bfb8058d609f,0xd85dc9609fd83dc9609f,0xd81dc960afd85d8960af,0xf8558960efb8058960bf,0xb80589609ff874c960ee,0xd624c9609fd85dc560cf,0xd65dc5609fd84dc560cf,0xd64dc5609fd83dc5609f,0xd82dc5609fd82dd9509f,0xd81dd9509fd879d950bf,0x9809d9509ff825d9509f,0xf815d9509fd86dc9509f,0xd83dc9509fd81dc9509f,0xd87d8950b7d85d8950bf,0x980d89509ff87589509f,0xf874c9509fd86dc5509f,0xd84dc5509fd82dc5509f,0xd87d8550b7d85d8550bf,0x980d8550f796558150df,0xb7458150efb6458150ef,0x96458150bfb8358150df,0xb7358150dfb7258150ef,0xb6258150ef96258150bf,0xb8158150dfb71581509f,0xf835d940def825d9409f,0xf815d9409fd87d8d40bf,0x980d8d409ff8758d409f,0xd87d8540bbd84d8540bf,0x980d8540efb6558140ef,0x96558140fb96458140bf,0xb81581409fd85dd9309f,0xd84dd9309fd82dd9309f,0xd81dd9309fd879d930bd,0xd839d930bf9809d9309f])) else (if j<3 then (natLimbs [0xc560bff8,0x45c560dfd745c560efd6,0x45c560bff835c560dfd7,0x35c560dfd725c560efd6,0x25c560efd6458560efd6,0x258560bfd829d950bfd8,0x19d950dff825d950dfd8,0x25d950dff815d950dfd8,0x15d950bff825d950bff8,0x15d950dfd765c950bfd8,0x7d8950bfd83d8950bfd8,0x1d8950bff8758950bfd8,0x758950dff7658950dfd7,0x658950bff8358950dff7,0x358950fed7258950bff8,0x158950bfd864c950dfd7,0x64c950fed624c950dff6,0x2dc550dfd62dc550dfe7,0x65c550dfd765c550dfd7,0x45c550dfd725c550bfd8,0x7d8550bfd84d8550dff7,0x4d8550bfd82d8550bff8,0x758550dfe8758550bfd8,0x758550dfd8758550dff7,0x658550dfd7658550bff8,0x458550dff7458550eff6,0x458550efd6458550bff8,0x258550dff7258550ff57,0x158550ff98058550dfe8,0x750550dfd8750550dff7,0x650550dfd7650550ff98,0x458150ff97458150ff96,0x458150ff98358150ff97,0x358150ff96358150ff98,0x258150ff97258150ff96,0x258150ff93258150ff98,0x158150ff97158150ff96,0x158150ff94158150dfd8,0x35d940dfd815d940bfd8,0x1d8d40dfd7658d40bff8,0x158d40bfd85d8540bfd8,0x3d8540efd63d8540dfd8,0x758540dfd7658540bff8,0x558540eff6558540efd6,0x558540bff8358540eff6,0x358540efd6358540ff98,0x58540dfd7654540ff98,0x558140ff96558140ff98,0x358140ff96358140ff98,0x158140ff96158140ff95,0x158140bfd849d930bfd8,0x29d930dff845d930dff8,0x25d930bff845d930bff8,0x25d930bfd84d9530bfd8,0x2d9530dff65dd130dfd6,0x5dd130dfe8759130dfd8,0x759130dff7659130dfd7,0x659130bff8559130dff7,0x559130fdd8359130bff8,0x159130fdf8458d30fdd6,0x458d30fdf8258d30dfd6,0x5dc930dff7658930dfd7,0x658930bff8558930dff7,0x558930fdd6358930bff8,0x158930dfd7654930fed6,0x254930dfd64dc530dfd6,0x2dc530bfd84d8530dff7,0x4d8530efd64d8530bfd8,0x2d8530dff7458530efd6,0x458530dff7258530dfe8,0x750530dfd8750530bff8,0x650530bfd8650530dff7,0x650530dfd7650530fbd6,0x450530fdd6350530ff56,0x150530dff7648530dfd7,0x648530fed6248530ff98,0x558130ff98458130ff96,0x458130ff98258130ff96,0x258130ff95258130ff98,0x158130ff94158130ff92,0x158130ff98654130ff98,0x454130ff96454130ff96,0x254130bfd83d9520bfd8,0x1d9520dfd8759520dfd7,0x659520bff8359520fed8,0x259520bff8159520bfd8,0x5d8d20efd65d8d20bfd8,0x1d8d20dfd7658d20bff8,0x558d20dfd7558d20eff6,0x558d20efd6558d20bff8,0x158d20dfd7654d20fed6,0x558920fed6358920fed5,0x358920fed6354920bfd8,0x5d8520efd65d8520bfd8,0x3d8520efd63d8520dfd8,0x758520dfd7658520bff8,0x558520dfd7558520eff6,0x558520efd6558520bff8,0x358520eff6358520efd6,0x358520fed6258520fed5,0x258520bfd8654520dfd7,0x654520f7d6554520fed6,0x254520ff56154520dfd7]) else (if j<4 then (natLimbs [406317623,0xb2377a374c370036b436,0x863658362035e835ba35,0x96355e3530350234ca34,0x7e343c340e33cc339e33,0x7a334c331432dc32a432,0x6c323e320631d831b431,0x72313a310230ac307430,0x322ff02fb82f802f482f,0x62eba2e822e4a2e1c2d,0xe42dc02d922d642d402d,0x82cd02c982c602c1e2b,0xd22b9a2b6c2b482b1a2a,0xec2aaa2a682a3029f829,0xb62992295a292228f428,0xbc2898286a2832280427,0xc2278a275c271a26ec26,0xbe269a26762648261a25,0xec25be25902562252a24,0xfc24ba2478244a241223,0xe423c02392236e234022,0xfe22d02298226a223c22,0xe21e021bc218e216a21,0x3c211820ea20bc208420,0x4c20281ffa1fd61fa81f,0x701f2e1ef61ebe1e7c1e,0x4e1e2a1e061dd81daa1d,0x721d3a1d0c1cca1c9c1c,0x6e1c181be01bb21b8e1b,0x601b001ad21aa41a621a,0x3e1a0619e219b4198619,0x58192a190618d818a018,0x72183a17ee17c0179c17,0x6e1740171216e416ac16,0x6a163c161815f415b215,0x8415561528150414d614,0x9e147a1442140a13d213,0x901362133412fc12ce12,0xaa127c124e122011de11,0xa61164112c10e010a810,0x701042100a0fdc0fb80f,0x800f3e0f060eba0e820e,0x400df40da80d7a0d4c0d,0x280cf00cb80c6c0c340b,0xfc0bc40b780b540b300b,0x20ad40ab00a820a4a09,0xfe09c6098e094c090008,0xbe087c0844080207ca07,0x88073c06f006b8067606,0x3405fc05ce0596055405,0x1c04da048e0456041e03,0xdc03ae03760352031a02,0xec02b402860262023402,0x601d801aa0168011200,0xd0008e004c0000ffd845,0xd560ffd835d560ffd815,0xd560fff855c560ffd855,0xc560fff845c560ffd845,0xc560fff835c560ffd835,0xc560ffd825d950ffd815,0xd950ffd7658950ffd635,0x8950fff625c550ffd625,0xc550ffd74d8550ffd875,0x8550ffd7658550ffd845,0x8550ffd7458550ffd645,0x8550ffd8258550ffd725,0x8550ffd6258550ffd875,0x550ffe7650550ffd765,0x550fff8158d40ffd815,0x8d40ffd8558540ffd655,0x8540ffd8358540ffd635,0x8540ffd8559130ffd815,0x9130ffd8650530ffd835,0x9520ffd8159520fff855,0x8d20ffd8558d20ffd655,0x8d20fff8158d20ffd815,0x8d20ffd8558520ffd655,0x8520ffd8358520ffd635,0x8520ffd8559110ffd655,0x9110ffd8359110ffd655,0x8910ffd6358910bfd81d,0xcd62bff815cd62dfd85d,0xc562dfd83dc562dfd63d,0xc562bfd85dc562bfd83d,0xc562dfd73dc562bff855,0xc562dff755c562bff835,0xc562dff735c562dfd63d,0xc162fef8158932bff845,0xd560bff835d560bff815,0xd560dfd755d160efd655,0xd160efd8159160bff855,0xcd60dfd755cd60efd655,0xcd60bff845cd60dfd745,0xcd60efd645cd60bff815,0xcd60ffb805cd60bff855,0x8d60bff8458d60efd645,0x8d60bff8158d60dfd755,0xc960efd655c960dfd735,0xc960efd7558960efd735,0x8960efd6558960efd635,0x8960bff854c960efd654,0xc960bff814c960bff855,0xc560dfd755c560efd655]) else (natLimbs [0x7c3e0e1,0x4140d2070390f1437e0c,0x98c3e070386236070390,0xf103745c0743e0e14074,0x3e0e0c1181e0e83c3716,0x783a0f0dc40580783a0,0xf0dc581c1103a0f120f0,0x38370e0e81c0f0dc401c,0xf03837100703c0e0dc4,0x8380703c371211448070,0xdc0e03c60401d0721144,0x703c0e201905200059,0xf838606a86e1783e060,0xa181805b85e0f8103860,0x191ae1783e043803879e,0xfc9ea69e649e369df49d,0xc69d989d6a9d1e9cf09c,0xb89c809c3e9c069bc49b,0x8c9b4a9afe9abc9a7a9a,0x2e99f699be9990994e99,0x2098e898b09882984098,0x1297da97989760972896,0xfa96cc968a9652961095,0xe295aa957c953a950294,0xca949c946e943693f493,0xb2935c932e930092dc92,0xb8928a925c922491f691,0xc8919a916c913e90fc90,0xce908290408ffe8f8a8f,0x348ed48e888e288dd28d,0x908d308cee8cac8c568c,0x148bf08ba48b628b168a,0xde8a928a508a0e89c289,0x76893e891088d8888c88,0xe87b8876c870c86ca86,0x88863285e6859a853a84,0xee84a28460841e83c883,0x86833082ee82ac827482,0x32820481d6819e816681,0x1a80ce80a08068803080,0x27fca7f927f5a7f2c7e,0xea7e947e207dde7d927d,0x507d227cf47cc67c847c,0x427bec7ba07b4a7ad67a,0xa87a707a4c7a1e79f079,0xc27976792a78e8789c78,0x64781877cc7776772076,0xc0767e7646760e75e075,0x80754874f2749c745074,0x1873e0739e737a732e73,0x72dc72a4726c721671,0xc0719c7178714a712671,0x270c07074703c6fe66f,0xa46f4e6f026ec06e7e6e,0x5a6e2c6dfe6dd06da26d,0x746d326cfa6cb86c8a6c,0x5c6c1a6be26bbe6b906b,0x586b2a6af26aba6a8c6a,0x546a2669f869d469a669,0x6e6940690868d0689868,0x56681e67e667ae678067,0x52671066e266aa667c66,0x44660c65d46588655a65,0x2c64f464bc648e645664,0x1e63e6639a6358631662,0xd46292625a620e61d661,0x9e6166612e610060c860,0xa46080602a5fe85fba5f,0x6e5f405f1c5ef85ed45e,0x925e645e2c5e085dc65d,0x985d605d1e5cdc5ca45c,0x805c5c5c385c145bf05b,0x9a5b585b2a5af25ace5a,0xa05a725a4e5a0c59ca59,0xa65964592c58fe58c658,0x985860582857f057ae57,0x6c572a56fc56c4568256,0x54562655da5584553854,0xd854965454540853b253,0x84534252f652a0524a52,0x1c51d051a2514c510050,0xb4507c504e500c4fc04f,0x744f3c4ee64eb84e804e,0x484e1a4de24da04d4a4d,0x124cd04c984c564c1e4b,0xbe4b724b264ada4a984a,0x3849e249a04968491248,0xd0488e484247ec47aa47,0x68472646ee46ac465646,0x2845fa45cc458a455245,0x644d844b44490446244,0x2a43f243a6436e434043,0x842d042a2426a423c42,0x441d6419e415c412e40,0xf640be40904058402a3f,0xfc3fce3f963f5e3f1c3e,0xee3eca3e923e643e403e,0x123dee3dca3d923d5a3d,0x2c3cf43cbc3c8e3c603c,0x323bfa3bcc3b943b5c3b,0x2e3b003ac83a903a583a,0x2a39f239ba3982394a39,0x1238ee38c03888385038])))) else (if j<7 then (if j<6 then (natLimbs [0x801d438,0x22101b8460f43836150e,0x802407440f0370ac308,0x81d0820e130f0860e0c0,0x643e0e0c8408c200750f,0x860e180643e0e098404,0x4220801d07852181d082,0xe10202181d83840f016,0x383710220801d83840f,0x3709c3088200760e103,0xc0dc270c220742083840,0x3e0e0f03070370383c10,0x110380f0d84078200381,0xd070506b0083f0e0dc58,0x3d0e0dc30440fc383710,0xf438370e0f0841d4384,0x681606f0e83c50841c2,0x1b0e06c0f18212180fc3,0x81d14210590e08a0f141,0xc0001bc380f25c6c030e,0x3c37100f08a0e0c0e08,0x60f0c110380f0d848381,0x643c3c12160460e43c3c,0x1421838160890f141683,0x90f0f040f03785b0f044,0xe18060dc0e0f04c0c3c,0x38371381c0c98844160,0x8b0f03880da0e0f0160d,0xc50583c03837130f0383,0x60c370580e0f0405b03e,0x41c844220e30f038905,0x8370383c120e0590f0dc,0x4858116060e43c371a0f,0xf0410c160520e83c3c1,0x60f0f0410c4183a0f0f0,0x48384103c3c10418380f,0xf040500f0383c100f03,0x8410c1403c0e0f0406d8,0x58398f0e0560c1d0820e,0x101b6060e63c38141606,0xb85e0f81038381e8f838,0x210c0423c22838301a0e,0x23c30101a43a8f0e0421,0x81aa3d0e1021a3c16438,0x406e85a3c21438508806,0x2648f0850e1a8f838210,0x9c423e0e0f0323c3709c,0x30441e0800e0741c181a,0x43a8f0e040690ea3c381,0x21a3c1643840f50e0e4,0x30841d0810e10060801d,0x43821150e23c210c3c61,0x60e63c3814220198f038,0x2114370181a0383c1785,0xe0f8108c0e0706a168f0,0x860e1285a3c218384080,0x5a3c0e08452648f0860,0xe100e0848f0c1a43a8f0,0xe040690ea3c381021a3c,0x164384088066140e63c3,0x619850858f05a0e143c2,0x65850598f83860dc060d,0x80e0f0501b8508783e04,0xe0e070558563c0e0d85,0x6e8681f0f438506f0f0,0x850e101b61b0f8382a14,0x68390f0a8443c228383,0x583705f0f83850a8160,0xdf0f05e0e183743d0705,0xe0e142207783c3c16039,0x71c1b0a842c3e0e1417,0x2601641f0f8386048220,0xa89841f0f03870d4340b,0xc2a01a0f8387c3e0e084,0x2510068390f094443c22,0x83830583705f0f83850d,0xd0f41c1783850881de0f,0xf0580e41c706f01c3c2,0x3838506f01c3c2183850,0x8806c3c0e0845e0c1d28,0xc1cc3d07038783a0f084,0x303a0f084341c9503a0f,0x100607a0f838483a0f08,0x4341c0e83c28103681e0,0xe0590f141401c210be16,0x8390f1c3683a070590f1,0x49905a0e81d0f141de0f,0xf81c1603860182201c2,0xa85b0f038708b83c3c16,0x3a071b8326016c3e070,0x3860da078381643c5084,0x685a0e0890f182201b0,0xf038361422e0f0f81c16,0x386e0c1607038c3e070,0x3870dc368381701d0f05,0x876181481e0e83c50641,0x60520783a0f181685007,0x45e0e83c60509983a070,0x3c581c1403a0f1014234,0xf03a0714150503681c0,0xf03868511701e0e03c52,0x36144480703c0e1816e0,0xc1d10b0f81c0e1c37058]) else (natLimbs [0x3c381000,0xa3c1f0781c143d0001f0,0x7039143b057020e049c3,0x88f1c1ba050ea3c3b170,0x2c382223c406e8143a8f,0xe0506d858398f0d8508,0x8200760e101b6060e63c,0x36170f4382109c421820,0x7c1d070507c1d0781c1,0x2007c860741c1421000,0x2007c1d0706c0d0ec3c3,0x6100007c1d0781c17030,0x810e07421170f0b42109,0xc4c081c2181d07c5c3c2,0xd08427130f07c1e0704c,0x3c1f0701e110f07c1c08,0xc21143c0183a0dc36143,0xb068388390f0dc6c0e0e,0xc3c36120e43c360c2007,0x50f83836170303b0f0d8,0x48390f0d830830e0908f,0x103d438390c3d438390f,0x770e0908f15850f18,0xf08e0e14208181d83846,0x43763c2383850f18563,0xc23838507a8f0860e110,0x60801d8384075060820e,0x10030f01a03837143707,0xe0f0406e8500a8f108,0x50681b05b0e23c50690e,0xa3c38103605b0e23c4a1,0x41805a8f4385a1416072,0x8f43851201b0598f8385,0x58200760e118106c166,0x3e0e1785e0f81a103614,0x3c63c160660e14160d82,0xc388f1436c008fc383c,0x1683a3c420c1a43a8f0e,0x40d81dc381623c50d90,0xe0e4160f451201b0598f,0x8385058200760e118106,0xc1663e0e143c63c16066,0xe15858398f0e0401b85,0xe0c23e040e0d8705b850,0x8f83e040e0d870703383,0x8281283a3c0e0d841203,0x605b0e23c546436c3816,0x23c506e81a3c421281a3,0xc420c1ac381b0588f141,0xa43a8f0e04c3d0e08430,0x101aa1b0e43c2f144821,0x83c0db0fc38141c3c0db,0xf43816050606f0f0850,0xe101406b001230e43c60,0x6f0f0860e10228390f0c,0x643e0e0bc41203c05b0,0xf83854503c43c1983854,0x503cc3c0e058506f05c3,0xc2383850181e83e0e101,0xa12014c3a0f140643a0f,0xd040860f4383120190d,0x816c3a0f19140db0e03c,0x1915140d90e05a0f1600,0x64140d83c8390f05880,0x8a16c3c140385c16140f,0x30f0580e181685098437,0xf0386850368381643c5,0x86168382243c508b05c,0x3c0e0d85c16140f30f05,0x80e181607041c1438c3c,0xe1e140da0e0590f1421,0x858148390f15830801d8,0x38400b85e0f81108506d,0x8f1083a0c02a3c421283,0xa3c1643840f50e0e4306,0xc02a068f108508a81a3c,0x18438508a81a3c164385,0x898563c1683850f0996,0x141663e0e1822e1783e0,0x4180580e1c376058f05a,0xe170e43c220c840f10e,0xdc3c3d0e08427130e43,0xc22098406b032181dc38,0x20181cc3886074110806,0x450e07416080506b004,0x3f0e0f050f01111437c3,0xd0e1b0f0850e0c1ac010,0xfc383714160750e09020,0x141d43820090406b0083,0xf0e0f0583d0e0f0383c2,0x10810e101a0581bc3a0f,0x170e0801683c40841c21,0xb0e06c0f18210590e08a,0xf1700c3a0f0f040f037,0x11411c3e0e180643e0e0,0xc840190f83826103c0dc,0x2b0d0f0dc2b0c8607420,0x8384080860760e103c05,0x80e0dc4088200760e101,0xc03f0e0f040440fc383c,0x10212180fc3820170003,0xf0e0f040e61183c3d0dd,0xe181883c3c044374386])) else (if j<8 then (natLimbs [0xe83c361,0x4100760e83c361511088,0xe83c361414e13820d81,0x643c3c1e116178103b03,0x108605b032603c038371,0xa11e0703038360e06047,0x30f00e0d83718228440,0xe43c361407e13820d816,0x43c371c110580e43c371,0x4228440e43c361416e12,0xf0f04115860c80e83c3,0x4141403a0f0f040720f0,0x383c10450848fc383084,0x8fc3830e03008383e042,0x12650e2283a042143899,0xe060689923f0e103805,0x783e04212650e1c1a23c,0x99c38423c21c38323f0e,0x8430848fc383a1681a0,0xc214383818200908fc38,0x40901b4388f084523f0e,0x8430908608099c388f1,0x81d0908fc3844581a0e1,0xea3c560d810860e2643,0x81985605830860e0e060,0x8c1a8198f83850848f83,0x8323c21c38323f0e0843,0x848fc38323f0e08430e,0x2507785e0c970850e22,0x85a0c21438970e060689,0x723f0e103005d0e23c21,0x142123f0e0c9925f0e23,0xc40689723f0e108fc382,0x10c242181d25f0e23c6a,0x16830850e25c38182123,0xd0e0c1a2649710c8fc38,0x64581a0e10ea3c508499,0x23f0e102306906a3d0e1,0x42125f0e23c44581a0e1,0xea3c508c1a41a8f4385,0x60d810520e0d8505b83e,0x4212660e19836158104,0x60e0d860598560583086,0xe18218598f838461583,0x1e0e0d850598560c212,0x5e0e18218598f8384086,0x168398f103785e16e178,0x381d0e1e170dc420ab85,0xe0e0743880de1781f85e,0xc3643870e0370961781,0xf85e0c36438908b85e0e,0xe6182a1a07e178310a0,0xe0a860d4340bd868390f,0xa870882c0ac2661a0e4,0x3c2a210f83899c1c4451,0x70bd0f83a86182460f0,0x72190f8381d1c460a822,0x83b85e0d071088260164,0x1f85e0c3705e0e220e43,0xc98c1c445107a182f061,0xf83878390f263071046,0xe141704b8341c9883880,0xdc16e140ee0d07108745,0xd1641c8683e0ea347094,0x1943e0e084543e0e2670,0x7111441c2f43e0ea1860,0x9183c1c8643e0e074741,0x5030e1070de0e0d87a0b,0x78390f0e05451070be8,0x60682343e0e230743e0e,0xdc408c1a43e0e0885e0,0xf01038a3070583a0f254,0x361282c1e0e83c361517,0x41c1583a0f0d86064152,0x1a82c1c0f838362015c1,0xc0e83c3614360a20f838,0x3709c60770783a0f0d85,0x41c3707a0e83c361837c,0x1c0e83c3614480641481,0xf84e08360590f2784e08,0x3681c162650f1c370580,0xee178381c421f85e0c37,0x580e81c981c168590f0,0x3a07634609011e13820d,0xa070590f0dc960e820d8,0x1643e070e437218385a0,0x743c0e0dc6e0c3603a07,0xe0521b850df830e00e8,0x1c362086256070390f0d,0x860742881c0e43c36198,0x40da07e081461a0f1c48,0x6784e081681c1483c80,0x518681c0e83c341a1405,0x2070398683c685186052,0x703a0f198681c0e83c3,0x1614052070398683c68,0x50a3071860520703a0f2,0x2076190f838461a0743e,0xe12076190f838460d86,0x760743e0e181181e0f0,0x383714a30701181e0f03,0x8371c1dc382423c40e50,0xe0f4323f0e0dc3a0d0ea]) else (if j<9 then (natLimbs [0x9743c60f,0x383e043643848183c864,0x380c383e050e0d880d81,0x9e138243c481a1612036,0xe138210c2f43c8a1b05e,0x50e07041181c06784e0,0x90f12064658183836104,0x505b83e043c83848190f,0x820e0f440510f838971,0x1ce060e0e0411438e06,0xe0d84115034043c0e11,0x40da0e1d1440d010f038,0x838361e0e43c38104408,0xc1a43c22838505781038,0x3610450520e43c381020,0x83e0e0d841143c83e0e0,0xd841143c83c0e0d84116,0xf43986850408c1a61a0,0xf43a141821a1184a0982,0x83d860bc81203646684a,0xb006118245a0f0bcba1,0x98683d0e0d02f1915a19,0x8683d0e0c02f1c19e138,0x20da0f12060510e83c98,0x110e83e8645044381c83,0xc38101ce13824509783c,0x608784e08974520f1848,0x81c1ce138210e0f0bc8c,0x2183f84e082f10c7a1,0x104a09020d8974520f20,0x4806684a090440897450,0x3605a0f2c1483d0e25c4,0x5e8643a0f450583d0e2,0x5c32609783d0e101483d,0xe25c405d0e83c211036,0x1f84e089703c2f1d14e,0x13820580725e0f1c4841,0x8924520f83860d434418,0x2f83a0f0a87048864520,0xf8385465164504804a0f,0x83870f21460d8103b051,0x870f014e0f814361603,0x8342214e0f810583c039,0xd2608850110f784e083,0x60590f0f0985811e110f,0xf0411a140d90f0f43c1,0x614c140e0d8381781038,0x36104485086e0f810f00,0xec14380d890810f03836,0x10458500725f84e08360,0x590f203605007e138285,0x90f0bc80598460a140d8,0x9743c7052148580e43c5,0x83b85e042b10856060ee,0x17830a842189723f0e0d,0x540901a1681a0c421c1,0xd0908fc3842648fc3830,0x901b2188fc3850901d21,0x88fc385118420a81de17,0x8325d0e201da1505a0d0,0x340897108825c8fc3832,0x5c8fc38326497c388f10,0x9723f0e0c9723f0e0c24,0x2181d25f0e23c60df85e,0xc1601c9743874611610,0x90ea3c51201460d810f1,0x8505a0e2022e0f810589,0x98386114240458560583,0x5a0e202209185605830,0x5a0e1c37e178301c1683,0x860898560c1625e0e1a1,0x663e0e0c860801d43842,0x18200750e10220750e08,0x40881d0810e10220801,0xd438407303844200750e,0x18112610e83c22141b04,0x48643a0f07068390f61a,0x11121143e0e0f0408b85,0xe04984460e183a0ac3c8,0x383714378383c0d110de,0xe0f040449843e0e0f05,0x4450f8383c101804c3c8,0x383714112610f8383714,0x204381d090400c980f10,0xe0dc50810e0742412114,0x3e0e0f040de0e0f03068,0x378383c10118390f0e03,0xc151143e0e0f040443c8,0x38370d850443843e0e0d,0xc50560f838200d8586c1,0x50800e83c361a818460f,0x4383716818460f438371,0x4112610e83c22150e83e,0x8644442610e83c22101b,0x448643a0f07064460f4,0x383712812620f4383714,0x2183d0e0dc40de0f8391,0x124850ac2683e0e0dc50,0x449283e0e0dc51189824,0x81183e0e0dc74460f838,0x37101283e0e0dc426092,0x83c0e0dc50449203e0e0,0xdc52480f838371010446]) else (natLimbs [0x12219608341,0x851143608a166083d0c,0x88c20488598310c2f22c,0x685e1661607104885983,0x10c2f22c685e16612071,0x2176082a108485a0760c,0x37104508a16614390988,0x91c1c864380c04122166,0xc430bc545019c14380d,0x8520c23092820f0361a1,0x482d8681c2f160b60a07,0xe01c85064510da190a0,0xd0512207c15830bc4318,0x480641682f0025d141c4,0x6263004509225c60d10d,0xa050a25d141a1445281c,0x1700260971c38110900d,0x8971515a05080c036161,0x405c380d840d43483607,0xbc2a184621914248412,0x11945892450521883604,0x24074525c8906cb91043,0x2658325c8bc286a0499c,0x2897101d25f0a224b914,0x240748660f0a25c62370,0x3261110f0524b0326111,0xdc52609244437102126,0x48cc20425d830849922f,0x8188620d85090201424,0x8499c208c06c6a0c99c,0x2021108620d810901d14,0x972241b2e44265830848,0xbc2097189961497c2021,0x141d25f08224b91583c2,0x2125c42649823707128,0x481d0726498143924f07,0x60c470dc6a0a0041c990,0xe036182408e0741d83a0,0x8370d8845c3b23c38102,0x10708f07c40e08f0ec30,0xe08f0ec30dc3823c3b11,0x190ec8f0e040881a0ec8,0xf0e050841f23c1c10210,0x7c1c23c40841f23c1c10,0x2107c1c23c40841f23c1,0xc11856058308e0e0d860,0x7d0f07023102206414e0,0xf81438481c1ce1382858,0x2223c607019e138223c4,0x818480f11945283a0a81,0x60d81614422c3c46418a,0xe8183985108811a1605,0xd8560c92604188389090,0x11e13820f08f11474528,0x4a0984608360588f0f09,0xf411e13820d88f0583c,0x202404785e050e114611,0x6116158260685a068310,0x8911685a0411a0c42182,0x4e13820dc8f11460d811,0xe13820dc160f0452304c,0x82423e160f060f50e0e,0x4309285a041805a83438,0x7c130223c24858371919,0x451836060e0d8381d196,0x160e0d838151160d8560,0x60e0d8381c1960d81616,0xe0d860e185605838383,0x619836043c0da0e06438,0x1c240e18560583838361,0xc1e23e0e0f036148f838,0x3c0d84078378388f0d85,0x721781f84e0a1623c71,0x211985d1481e84612826,0x8360588f311905e07e1,0x3820d81623c808a17e17,0x8381e1643870de176158,0x360a85a0e07108905c16,0xe178381c42181ce13828,0x582223c661182a12820d,0xa0723c37221781e85a0d,0xe0d8381c3805e85a0e8,0x1438361f05a1703a0c18,0xdc1605d0e2438a16830,0xdd0e05c361f83e043c43,0xa14070381f84e0836850])))))
def g127H9 (j : Nat) : Nat := if 15 ≤ j then 0 else (if j<7 then (if j<3 then (if j<1 then (natLimbs [0x72824600,0xe09952fe6447400000,0x6a1b00001dbdc547d,0x2811400000000000,0x14a8d0000000024,0x2a600000000000000000,0,29597440,77755768736,0,0xb27c00000000000,0,0,0x5c44d806c00000000000,0,0,0x4acac000,42446112,0xb000008650000000000,0x6a1ac000000000000,0,0x108430000189980,0x38a7c0001,0xa17d2013800000001626,0x50000085700000e01000,94666489856,0xfda6a0f6,772,0xba0000d0a5903700001e,0x2b0000078a4400019c41,0xd21d0000088c40000000,0x1e001000032,0xbf6d14a0000000000000,0x2fc000000000000,0x2125f0bb38e70000000,0,0,88361065,0x48000000000000000017,0xe8000000000000055f4,0,32,0x9a0000000015bf600000,0xd4d6000058ff0000,0xe8a200000000000,0,0,0x246a20000000,0,0,8296,0x600000000266db82e200,0,0x66692d00e00000000,0x2c358000000000000000,0x6e400000000000000,0,0x58a640000000,0x48fb00001181300,75623301120,945128544,0x8000064b790468000000,0,0x1e0200000c18b,0xe0800000000000000f46,0x9000000001e1c29169f0,0xfc863762b3000000000,0xc7da000000007ab24000,0,0x68cf8000000000,0x2e71d08be00000000,0x74398000000000000000,0x190080000902b00001c,0x7740000000000001f7d5,0xc4960000000009162000,0,95318704130,0x8a780000000000000000,0x704a7a39a24ccee88c2,0xf4000010000003000013,0x3000121d400102004,0x52000100120110400,0x1011000001510120,0x12000000101030011132,0x23100040030315101100,0x1233010621102210000,0x10300000132101210200,0x4010106100201010013,0x107110500100150010,0x500012000103402002,0x12212120402000210011,0x1010201204013,0x20221010003261a0000,0x10000010000020001210,0x11100101041020001,0x50001018010341001000,0x11002010000011000110,0x10101000422000001002,0x13020010000731010200,0x11000000000000001400,0x3000003000020420110,0x3100000021000000,0x1011230200000111200]) else (if j<2 then (natLimbs [0xc04b800000,0x3883000060aa40000,7187,0x7000030c140000000000,0x2c583ebaa00000,0,741,0x8c0000a82bd0b8606720,0x3cd880000000102ad,0,0,0x104bc0000000000000,0,0x584ecc557a8,0xaf000000d14000000000,0x206bc0000e591,0x8702000000002e1,0x9c00000000259c8125c0,0x1c56510a000000001,0xb14a40df1887c5322000,0xa11e35,0xd7482c80000000041278,0x1849a00000000,0x2e1ae000000000000000,0x78a140000a,0xa6e00000000000000000,0xa05b0000000000000000,0x183c0000000,0x105b000000000,0x4154000000000000,0,0x385ce00000,0,0x64640000000000000000,0,0xa319000008ef146c0,0x7cee80000000,0xc1df800017125288a00,0xf47ea,0x3edc20a000000001a72,0x40000000075b30000000,0,8387166208,0,0x243c3ea97000000,0x2d60b644d445600000,0x1a416000000000000,0x127e5d8900000000000,0x2b2000000a8b0,0x7107c000181269105,0x8000000000000ecdfda8,0xcd736800000000000000,0x41fad2cd00000,0xe223c92800000000,0,0x284e6000000000,0x20fac15b8000,0,544229,0x8ca00000000000000000,0xd57f8000000000000000,0x1612c000068,0xf5483da52230000783c8,0x8293000000000000,0x41c380000000020,0x91c57f20c85c0f8a2ef5,0x80e2460000000000000,0x1819d42c000001910000,6827884,0x171f85c0000000000001,0x61fc0000000000001e22,0x10000230a80000015800,0,0x229a37d00000000,9005056,0x9a000000000000000,0x689e000000000,0x8a31000,48,0xfa000000000412080000,0,0x1b8c80000000033198d8,0xf6000000002460400000,0x1a86f0581c4250000,0x58f0b03a79c820000000,0,0x6c090000000000001,0x635200005118c00006b9,0x10000000000000000000,0x32ed80000000000000,0,0xf0938000000,0x629cc00000,0,0x74af000000000403,0x98000000000000000000,0x9194d09a5,0x32a0000000079018000,0,0,0x62a30000000000000,0x28e63496200000000340]) else (natLimbs [941317003,0x821f3800000000000000,0,0x3413c000095d58000,0,0,0x80230000109640000,0x400380001ca72000,0,0,0x16320814100003c07,0x80000ea4d80000000000,0x81c480001c0f400000,0x60620000000000000,0,0xc0fe00000000000000,0xc283ed94a85080000,0x115c000000000000,161,0x37000000000000000000,0x61cc0000c3d9b41e8000,0x1fc0000000000249,0x20000010190000000016,0x1c400000000000000000,0,0x198f9517500,0x27461c10c623a10208,0x58f98000,129,0xb0a47880000000121c80,0x58400000000,0x6098073b600000000000,0x1184400000000000000,0x1218800000000,0x3c93a000,0xcb2500,0,0,0x161d0000000000000000,0x123440000642c1078c0,7566951116,0x568d00001c144717,0xa80003491c0000000022,0xa500001c071000038280,0,362915,0xb732392226c000000000,0xa0a80000,0x342e6000000c3800,0,0x804c7852745f6,0x60bf80002f016000,0x1826a000079,0xe600001748ec48c00000,0x9c965a12,0x80000000000000000000,0x1f9c6b6008000000000,0xbc31d210640ea0000,0,0x276a80000000010,0x7400001b052000000001,0x445913af595900000000,40,0x34aa38e8768000000000,37,0,8036304,0x73400000000000000000,0,0,0x1e1f500004,0x4ef10342000010670000,0x1705d00003a86340,0x9e000000000000000000,0,0x2430c000009f,0xb000000001ca89000000,395976,5254,0x7a863c01688d3c42f200,0x60638000000000,0,0xf1bb800,53,0x2b000000000000000000,0,0x3ed000000e415f1,0xf02d00000000082068,0x78cb0000,0x101a80000cd268000000,0xbb5f20cf8000000000,71784,0,0xc31c423e80,0x514a00000,0,0,0,0x36694000000000000,0x192bc000103746856000,0xa6ed52700000000000,16962,0x55e64cfabc5ac000]))) else (if j<5 then (if j<4 then (natLimbs [425230336,0,0xd9a100000000207600,0x1092800000000,0,0x51700000f50ec9,0xb400000000000000001,0x358089460fa368bdf24,0x28240f45a54ac0000000,0x70dcd48b600000,12675,0x88e904797042811c1000,0x1452000000000000000,0,0x486980000826,0x2000000003047000003c,0x39000000000417c00000,24596,0x3a44e0000f1823906fc0,0x332148000000000b84c0,17432576,0xc08aaa10000000000000,0xb16c00,0,0x3e1c08880000000,0x20984000000,0x3566320b30,0x17792000031c2,0x80003890200000000000,0x19139a4180000000036,0x16600000000000000001,0xa429b0eca886d4826000,0x48fc105c6000000,0x837781a400007,0x88c00000000000000000,0x70c50000145,0xe4000000000000000000,0x235000000001842a,0x68dab7232122ea51,0x58000000000000000000,0,2061,0xe0000000002e3c000000,0x516c900d176b000000,0,0x325200000000000,0,0x4126800000000,0x11a000000000000,0x2878800001d,0xa5800000000000000000,0,0x206218a2000000000000,0,0,377679680,0x5d8c18c6d00000a22f00,0,0xaca02880000000,0x43eb0000383a4000182,0x80211e80002c7fa832cb,0x11b00000000000000000,0,0x392800004aa840,0,0x818c0000000,0x5f1868382000025,0xd80000000007b4e00000,0,0,0,0xe57d8000183f40000,0,0,3,0xa03a0000f0ef80000000,45516800,0x3c28dd52500ba0,0x1800a9d400000000806b,0,0,0x64400000708280000,0,0,0,0,0x684800000000000,0x80130000681e000000,6501826560,0x2823200009cb,0x58000081de0000000000,0x8106000000000,0,0x1ab02000000003851000,0xe4c000000f34000009,0x1ef14896c3f600000000,68528128,0,226924,0x7af2780d0000,0x32fec0000000000,0,0x3866e00005d9f0000]) else (natLimbs [102948,0,80,0x60400000000000000000,979664896,0x212fe15702167c81880,0xbbd42e6e218000000005,0x44f00000000000000000,0x1a400b7b100e4b1e5289,0x20000000000000000000,1,0xc3c70000000000000000,0,0x60e200000,0x3859a000000002031,0x7045e000090e39646000,0,0x3001e0000,0,0x284d00000000000,0xc95e81d8,0x342000000000000,0,0,0,0x144450000000,0x1834c0000000000,0xa821000000000,4273,0xe0000000000000000000,0,0x202160000000052a6,0x80000000000000000000,0,0,0x48a5800000000000,0,0,0x1e1b1000044f1c000,0x987600003633a00,0,412024832,0x58cc4000000000000500,0x57f658a42061d9101f40,0x14b930000000000000,0x6aec40000000,0,482928,8417,0x30ead236c00,0x4001cc412f,0x8cfa82af2280000001e8,297635840,0x6017000000000000000,0x24872000000004ab9c,0x446100000000,0x40f50000000,0x2855e00000,0x6c7d3c31ee1d10000,0x188d4000000000000000,0,182602,0x40bc000000000991,0xd000000000000043a601,0xaf800000000aacabc2b0,0,0x2008a000000000000000,0x489ec00000,0x60e30000000010412,0xe19400000000425,0xac027000004087000000,0x3245b6a9f819d80003,0xf10a0000c23800000000,0xea17d03580003861c00,13728,25100,0x8000243c5c8ba5e05000,0x721a088483,0x6200000b1421823c0000,0x317ef83b9828da25,0x200003c1380000000000,0x214d000007cbbf,0xca10000010e700000000,0x90a188cd800,0,0x387b80000,0,6677376,197908,0x4abaf03e,0x6000080b7c04100001ab,0x2e000000000000000000,0x40aa80001a3975db1,0x85294000000000000291,0xd581d000000000000000,0x1c3640000000000000,0x488e57494000,8355053568,0,26747,0x80000000000007aae000,0x510b000000,0x4d248000000000000])) else (if j<6 then (natLimbs [2,0xc3120000bc558000288a,0xe0000b22780000000142,0xa7500bb8950000000000,0x1843c494200000000,0,0x45166044000000000c,0x40400000000000000000,0x2626a48b0000,0,983784,0x6bb805900000000,0x30226000000000000000,14,0xa2500000000000000000,0xc1da3693c00000000000,0xd43d68,0x2b4d4996218e23980000,0x5580000000,0x183ff013800000000000,0xb05880000c7a7a0f10,0x785c0000128932018,0x80000c04400000000000,3203840,0x58fe00000,0,0x10280000000000,0x348ec000000002,0x20a4000082eb00000000,0x3daaf83d400,0x628a400000,0x78f46763089f2,0x611c400000000000,0,460742,0xb57c0000000000000000,0x4069c000000,2,0x253284400001494a0000,0,0xa49b995c211040,1,0x83400000000000001437,0x80000000000000000000,778088,0x91530000,0x3b4ac000000000000274,0x9c000000000000000000,0,0x3e4320000000,0x702dc00000000000000,0,0x1a399000000000000,0xf0e780000000000,0x80708ed7000000000e,0xdbe0e40000000000000,0,0,0xd048000000001,0x72655057000004184d37,0x5e91130e830241b2b300,0x510400000000000000,0x106edc1db00000000,0,0,0,0x4d9158257b827813c41f,0xb00a8800000000b00500,0,0xdb0d000000001c3f,0x30a800000000000,0x3166600000,0,0x2a1180000a0df8422800,0,0x706c000000000,479223808,0,0,0x60d90000,0x32420000000,16,0x361a17d1011c841d1c0f,3138,0xb80000000002bc000000,205055,0x851a0000000000000000,0x60106078c000000,0,0,0x1807200000000000,0x131f90000000000,0,392,0x8000078ed98904000000,0x608ca8254824b901b0,0,0,0,0x3700000000000000000,0,0x6c11102660000625480,0x280d80000000000000]) else (natLimbs [0x74a00000,0,0x500a0000000000000000,0x7072a8e280,6494355456,0,144,0xb2e80000000000000000,0x214b07b4671100000,0x9df30000000,2389024,0xac3d0000000000000,539,0x6e855c00012832000000,0x8cd980000,0,24454144,87229599584,0,0,0x143e000000000000000,16388,0x60ff8000183f2000,0x586a80000000000,870496,772302849,0x80000000000000000000,23,0xa5500007837400000000,0x2803e0000000,14,0x59400000000000000001,0x61d20000000000000000,0,0x840600000,0x2066a00000000,0,0x1c3181064800011,0x4fc61f241bcf30280000,4743168,0xc10b000000000000000,0x78b456576616609d1a,0x5640001c14d00000000,0,357760,0x58dbc00010abc,470323200,5301888,0x2891e00004582188b4,0x73b4000000000000,0x708b800013b,0xf000000001039400000,0x2603d7267ba7c0000,0x122f87188e70,0x8000000000000070d640,0,963026944,0xa33d32,0x11288640000000000000,0,0x45c00000000000,0,0,0xa052cc12c00000000000,0,0x871ce46c000000d8c,0x16275e1fc80000000,130,0x1a000062cb4c1540000b,0xc0880002b35000000000,0x427c0000000,0,0,0,21171456,934608,0x82f2976a000000000000,0x6c4000000000089800,0,0xbdad80000000041ba,0xc2000000000000000000,0x487a400000000c42580,0x2c7aae758,0,0x2a63950ce00,0xd21b8000000000000e,0xe180000c2efe42f0000,0,0x181ea0000000000,231628,0,0,0x45a8000000002,0x9c80001c46f00000000,898,0x50000000000000181fc0,0xc0d98000204b80000,402685952,0x50cc87582000090b100,0x8281000039084,0xe13600003811,0xe3e3f5fbba4b4000000,0x318600000000000000])))) else (if j<11 then (if j<9 then (if j<8 then (natLimbs [0x488900000000,0x680c187d2ea8e79,0x5b60c50e438000000005,0x91680000000000000000,0xe19c0000172,0x34000000000000000000,0,0,0,0,0x40eb7505,0xa0000000000000000000,0xf41c00000000000000,0xc1a600000000,910,0x44000000006d30800000,0xf1899ad200000,0,0x3008042de10,0x84800000000000000004,0xaba80000000000000000,0x1801d00000000181,0xe60000b423c22e40001c,0x16100000000252a40000,0,0,1,0x4762000000001909c000,3488168,0x9000021140000000000,6262,0xe90ca40e400000000000,0x3f49600005032800000,0,0,0x39060000000,0xe45100000,30251,0,0x80d900000000000000,0,0xab540000c28a000,0,0xc011000000001,0xa4500000c57880001b0c,0x92156500200000000000,0,0x61197566d89c50000,0xf065681,0x48000000000000000000,0,0x381540000000,0xca9300,729328,0,0,0x530000000000,0xc52b8000000000000,0xe1935038000000000000,0x8d6000000000000000,0,0xf17a00000000,0x50fbbc75400,0,0,0,0xa11f000000003c,0x26262fe00bdd875d05d9,0xcb2361ebf11e58606000,0x2441a000000,0x182f41a300000,0,520,0xa40000c1fd8000000000,0x7ac0000000000,0x1ed2400000000000,4329057,0x24c00000000acdcd22ec,0x42480000000000000000,339,0x94ddc8f0a97e948f1550,0x102d60000a045,0x80000000121a00000000,0x370fa0000119e000000,230812,0x1a0d9c7b6000,0,0,0,0,0x133a200000000000010,0x49c000078e1800000000,0,0,0,0x6164000000000000,0x854a50032a,0x9c0000000000001415a0,0x2cf04000000000000,0x7048ac4ae212b0000000,0xde2f800000]) else (natLimbs [24,0x9fc0a680000000000000,0x864c0000032d00000000,0x385120000882c0000003,0x25206000000000000000,33720,0x5018400000000000,0x8710c308000000,0,0,37959680,0,0x3e234000000000000,551,0x12894400000000000000,0x180a3f18a800000000,0x3d0db638,0xb00001056ff132000000,0x18530000000000,5843,0x30466000000000000000,0,0x5912384c60000,0x87000000000000,0xe076d2,0xc7f428e79a7000000000,0x81fec256c059e553,0xa24a700006a37aa27800,0,0,0x10d2000001887c224f01,0xa8061600000000000000,0x1068000000000,0,0,0x205a0a3ac00000,0xa1a2000026e8,0xc0000000000005127800,0,0,0x201728394000,1160576,0x206240000415200000,0x1bb5100000000083f,0xa0000000000000000000,0,0x2869a00001203,0x80003c6fc00000000000,0xc0ae80dd40,0xa2923081009f9851f,0x2231d11f2879c0000000,0x2233442d2128200,0xbb5300000,0,0x28272000000002a87000,0x18064f8510000000000,0x8291c1ef6a1a,304848896,0,0x202900004ca02,0xda0000000000000000,54642176,0x5c3ac000000000,0x309f40000619b0000,0,0x2d31a00000000000000,0x8a100000000000000,0,0,0x387f8c32b00000,0x3319a816e00000000,0,0x3221000000003842e6,0x3a300000000000000000,0,40,0x84000162041c1000000,0,160,0x5ba90ff6d08237200000,0,0x22cec0001c112a21d800,2502336,0,0x482b0000000020576000,0x1f2800000000000024,0x6200000a4e3a4ae00000,0xe23e0000,0,0,0x4ab9800000000,0x3818328d135d,0x6a105000000000000000,0,0xd1be00000000,0xfde5f8331c94600,658732,0xd70e2e6f31400007cdd,0x68f7c0001eb67e962800,0x1c08600000000000000,0xcbb30000000000000,0x6da5000000000000,0x3427c000000])) else (if j<10 then (natLimbs [0x76018800,0,0xd21b0000000000000,0,0x172ae724880,0,0x12365645200003823,0x60000605380000000000,0x445e00000000000000,0,0x18cfc000062370000000,0,0x504e80003700e,0xdde88000104a362e,0x59c64db04d44d60000b8,0xc3a06740000000000000,0xc50c5b2db15fc12e,0x4843b095a00000000000,0x80b68225400000,0,1817,0xa000000000e2c6000000,0x1f4ff2327000000000,0,0x214a000000003809800,0x237ea00000,9493,0,0xe790411a0000010f96,0x4f6cc0d812dfaf180000,0,0x248780000018594,0x2dfe4480000000000000,0x408600000000,0x161ef000038f3400,0,2883,606208,0xd2c0000000000002a,0x2f800000000000000000,0x71b480000000,0xe460500180003920ba1,0x1d000050924000000000,0x2c0a600000000,0x81d3800,0,0x90b1800038646,0x7865c0000000,0x15d9280300000000000,0x68bb80000e2c800000,18701,0x40001406900000000000,0x38f3b805c0,0x3807800000000,0x240c00000000000,0,0xc0000000002,0x8060000000000000000,0,0,0x7e03ba0c200000000,0x1336a00000000000,27,0xe000000000000000000,0,0x3d460000000,0x1e306000000000,21196,0x382e8000000000000000,0,0,0,0x28058000071ff2e,0x2bc00000000000000000,0x1a2f9000000c78000,0xa01180000000000,0xa83000000000000000,734527488,0,0,0x1a99f0000000000000,0x481c00000000,0,0,0,0xc5660000000,0xa0466478400000,0x2d642e3da,0,0x4129000000,0x198170000591dc,0x70775816,42152448,0,0x2400a00000000,0x8d400000739c9243800,0x1c7c802d5293efacb00,0xc0e0000000000,0x21af0000000000000e0d,0xe0000000000000000000,721416,0,0x80a8000000000000000]) else (natLimbs [2211296,0x9dc00000000000000001,0x34b00000000000000990,0x20000000000000000000,6,0x1da80000000000000000,0xcd80800,0x2114800000,0x160250000000000000,0,0x106aee95c000180bee2,0x5400003164e5a94821f8,0x28896000000000ac9,0x7831000,12,0x1e400000000000000000,0x287ac8a60000000,0x2708c0000000058,0x1ecc6940000000000000,0,0x1105000000000037ac91,0x2e000040b68459400000,0x1845a51471c1e0000,0x703c3c61e00000000000,0,0,70,0xd0000000000000235500,0x343d8000000006,0xc5040000611c00000000,0,0x611740001e,0x29700000000000000000,0x40f4000000000523,0x200000000038dd000000,2513,0x8d600004dce00000000,0xda3b000000000000000,0,0,0x25a00000000000,0x21153ac738,0x90bc0a20000000000001,0xe05e0000000000000000,0x18660000000,0x2d770000000178,2178,0x239600000000000,0x221ef061140afc,0x3a9b1798000000000000,3588,0x70000344a60000000000,132084,0xe82ca19d08533472,0x7b9f3000000000000000,0x402480000000000000,0xceb0000000000000,0xc12c037fac86800,0x2c48800000,156686,1608,161,0x3c80000000000007dacc,0x89c40001f86c00000000,0x5a5e00000000000,2457344,0x4090000000000000a3b3,1497,0xcb9119426c0000419700,0,0xd17b00000000,34132480,792928,0x18f800000000a30a0000,0x3042a00000000000,0x78c5000000,116990,0x4084000000002c912000,0,0x5866800000000b1b35,0x8b920878000060c13465,0xc09560000000000003c1,0xd63b0b000000001c9140,0,3601,0x180002910e0000000000,263828,919240704,418,0xf000000003c6a800000,0,0x123957075000,0x600200000000605a00,0x303d00000,0x1ce000010deb209a642,0xb000000000157e000021,0x1280002869de16c35136,0x88f0a55f8949b1b3c081,0xe42d42a9be4a88000000,0,0,0x42740000022]))) else (if j<13 then (if j<12 then (natLimbs [0xe940000090,0xad000000000c8ad50560,0x220cc000000007e1f,0x80000000000000000000,0x203a400000000000000,0x12700001914c,0x7927c0000000,0x4aa7800000000b1,0xf000000000000000004,0x8ccc0000f0f700000000,293,0x2000000007e33800000,0x7da9191540000a024,0xc17b8000350d20000000,0xe0f81cde00,0x8417000000000,0,8795226,0x480000000d485a498ba0,0x38d4c00000000a12c,0x80000000000000000000,0x807a03f3815c800000,0x84590000000000000,0x38a300000000,0x787d80000000000,0x347560000811f8,0x1c9c800000000,91045888,0x5ce7400000,0,0x210800000000000,0x2110c00000000000000,0,0,54680576,0x3880400000,0x5e1fc000158160000,1889,0xbc000000000000721300,0x6a9c40000,0x4141b1e2869300000000,4253440,934688,0,0x40a00000000,2716960,0x3dae8000000000000,0x4539c018000,0,0x10afc0000082d4,0x23220000489b4000,0x280500000000000,0x503440000a02b0,0,0x1c2a00000291,0xb946c00000000000000,0,0,0x277d8000002,0x586cfc0000638000000,0x836a000000000000,0,0x5845c00000,0,0xd24c78f480000609b425,0x20000308100000842700,0x309700000000000002,0x8802000090f00000271b,0xd62dc000022160000000,0x416180000000000000,0x2c79e00000000,33611776,0,0x6560000000000,0x70800058e000,0,0x20ee40000000000000,0x2ad491d70000,1,0x3f2b9200000000000010,0xd700000000305e00000,0,0,65827,0xc4c94bc4000000000000,0,0x1233b0908000000000,0,0x58538000122460000000,74705334464,0x1a222660668c740001,0x219e0000180500000000,17016832,5,0x122de0b40b3800000000,0x9c2500000000303,0xb0000030640000000000,0,0x5828f020000000000000,120,0x46000000000000000003,0x44d40000000000000000]) else (natLimbs [0x50d1c7530000091ae000,0,0x686e1857c,0,224,0x9f800000000000000000,0x107e5646100000000,0x1cc6a2f0000410e000,0x1d91e000046ca00001c,0x2bd00000000000000000,0x5843400000000000,0x16423ed8636,0xa4e80340000000000001,0xc40b618d000000000000,0x4a369007c1b,0x30311382a1c08fc00000,0x44b000000000,0x3159600000000000,0,0,0x50040000000000000000,0,0x60a76c1c00000,16420,0x80000000000000000000,0xc3b80001c,0x3ccc4e1800000001818c,0xe12b0000000000000000,0x64f2800000000000000,0,9359,0x40000000038830000000,1981952,61670,0x28267c85dcbcd0000000,0x764c00000000000000,0x29fa0000000000000,0,2,0x260000000000000259e0,0,0x692c200,0x9703ef00004cae40001e,0x4ac00000000000000000,0,0,0x14920000000000002,0x61ca0000000000000000,0x955300001150800,0x71fb80000000000000,0x52b40234,0x32cc80001440538c4d0f,0xea845000000000000000,0,0,0x683fc0000000000,0x586ac00006a2300000,0,0x249400000000000,0x1e32f00000000000000,0x2032e029fea85,0x3f0000000000000000,0x2124800000000000000,0x42700000000056091,0xc808000001ad80000000,0x18081000000003842600,797234,0xd3100002b7ae244a0000,0x47d400000000000,0xd066800000,0x141b4000000001848a,672063488,0x181370568000000,0x1f00500001,0x11b8000183c10000340f,0x40000000000007866000,0,0xa5e55ea69b26a0000,0x7c1c000,0x1e1500001844400de00,0xb77c2100000000016ed2,0xa0be0000e1d780000000,0xa258000000,0x46d6884ec00008,0x24400002c8f600000000,0,0,0,1027,0x30000000000000000000,0,0,0x298f00000000000,0,0x921800000000,0,0,0x322a00000,0xa0dc80000000,0x245980000000000,0x21dd8000000000000d,0x1a4aa88b804c00000000])) else (if j<14 then (natLimbs [0xa37100006a00ac77c000,0xc0f5800000000000000,83964796008,0,0x430083920000528d144,0xa00000b1768000124f20,0,385,0x3800000001c0af00004f,0x46c4aa0000000008ba4,0x20bf00000000,0x6a865048f41,0x5500000000000000000d,0x43300000000000000000,0xe0df800,0,8905749060,0x102840000000,0,0x179ae00854,0x40c000020dbc05f8872,0xd3046c34600000000000,0,115357,353973512,0x38000000015881000000,0xc06780000,0,0x4097d310400,1942832,5156,0x80000000000000000000,0x1841d6d32000000,0x4443000000000,842113024,0,721368,18206,0xa896c000000000000000,0,0x191e000000000,2569,0xe8000000000000000000,0x596200000,0x410e000000000000,0,91345273440,0x2040c00000000,0x37236606eb462800,6882240,0x123704417800000001,0x226734c874ad40000000,0,0x341d8e21000003,0x29980001e3f400000000,0x207400002242210,0xd0000000000000000000,0,0x1c8220000000,0x70c2400000000000028,0xba000000000000000000,13408,0x20000b42200000000000,0,4373807104,0x200e8000000000000000,0xf195000000,0x718b000000000,0xf16fb67140000bbe,0xb424a800000000f871dd,0x2158f740001632400000,32459,0xb85cd01c9b20d2410de3,0xc021d4c1d10000000000,0x2c7060000,0,0,0x31f1e042000000003,0x83ca000070eb3ea6c000,0xd3ec63,0x6c000000000000000000,0,0,13,0x60601bd00000000206ac,0x8a6c0000000,0x44899b68b82ac00,73192,0x64440000,0xa39b00000000000,15,0xb3700000000000000000,0,0xf8cd80,0,0x159e9ddaf00000418,0xe000000007877222cc00,0x1a154000000000,0x9e100000000000000000,0x2c0cc00000000000,0x22a88255000000,0x1ebaf0000409300000]) else (natLimbs [0xc02c0000,338366464,0x1813800000000321200,0x10083000000000,5229,0xc0000000000000000000,2,0xc4c00000000164300000,0x1c02400000000000,0x386ae00000000120202,0xb80000000058c940000,0x648c800039216000,4940800,0x1949500000,0,82656256,30,0x1e6000000002c56c0000,0x11710000000000000000,0x4824c00000000a1cf00,0xc682000000000e459,0x2bde28700000000102e,0x400000000000000001f9,0xeb0000188ed832000000,0x48268000000000000,0x1048800007098000,4885248,1462,0x1bff0000707dc90c2000,0,0,0xa840000000000000000,564,0xa20000c45ee8e740001c,0x295f8818000000000000,796,0x78000000000000000000,0x204220000000028ca0,0x1884d00000817c000,0x13f80000000000,0,0,0x5b270000000,0x1a15f0000000000,0,0,0,0,6207,0x35978000205,0x1c00009061c01e400000,0x28544000062ff,0x1816000000000000,0,0x190ca0000000000000,0,63159296,0xf1e4085d400002ae50,0x47074000000000000,0x400d0000000,2142912,0x23e20000000000000,0x62cf000000000000122e,0x180240000000000,95278881952,0x61f80000000000000000,0x236c46bb400000000000,0x90d40000187920,0x10b5dc58a0000,0x50fc400000000000,38,0xc6400000000000020644,0,0x11a8c10d680000000000,0x360840000040e0,0x106d8000000001dab,0x800000001002a0000101,0x680001a48d0000000000,0,0x155e8000000004b8,0xe201c000000000000000,0x288ac00003a8b781f8])))))
def g127D10 (j : Nat) : Nat := if 2 ≤ j then 0 else (if j<1 then (natLimbs [300998840,0xa851b4391e16146c8587,0x23c2c28642c858723e00,0x361707810b0385c2e0f0,0x216070a180b617078107,0xc831b4391e16170b83c,0x8581c2e1707810b0385,0xb0183985c1e04700e20,0x6c818723c2c29050d0f8,0x705050c8520a168043e1,0xc3818430f0a038503438,0x1e141029050b03a1e286,0x2d85c1e04840e1f0b83,0xc08581c2904783787c38,0x223058781181c021f0e1,0xb90061e438220f140d0f,0x7044409846063c0343c,0x6e0e20780608c001f0e1,0xb8e13088f01e37070c06,0x10c3c220e14223c078dc,0x1c28186e81870441e343,0xf02111e05a060e1b9014,0x88f01c41078c160d617,0x7811c03870a85060064,0x28851e0e2022831e0191,0xe37070e060d61707811c,0x38742854428f070b85c,0x1e042c0e142e1687c380,0xe28480c2a03c3c1c3040,0x4a06038861e0e1f06168,0x78380e28500e0e078983,0x8781c1c20446e070703c,0x58005fc57db9f3b7bb5e,0xa8798de2777d1db874f5,0xd1c7381cad717dc236f7,0x9ba26d51b0f6b29a7c69,0x25a0d672198c64d58f06,0x2ad85d60857e55e81752,0x5c116da5a7966b58995f,0xc572558d554550c53414,0x9451854014f3939b4d11,0x2ff4b0d27e48e51eb462,0xd158444d0e0429107a41,0x1d0023f60fae3dc8f2d3,0xbc4eb5399ce103708d7d,0x3528d173324c8d3144bf,0x12e8cb552c64ae62acca,0x6e28a49e426c497e252c,0x90f23708a921b483a201,0xc7d41e187531c806db1a,0xa067e192c606174c5971,0x52451613b049e116441d,0xfa83b70dec32d0bc42a,0xc097821907501a105b81,0x3b03fc0ba021c05d00cc,0xffee6b17fd7358bfe,0xb1ac5ffdc562ffae2b17,0xff7058bfeb82c5ffdd93,0x2ffcec997fd764cbfe3b,0x265ffdc132ffae0997fd,0x32d83febaac1ff59560f,0xfae8b07fd64583feb9ac,0x1ff58d60ffae4b07fd62,0x583fe992c1ff5c560ffa,0xc2b07fe76543febb2a1f,0xf5c950ffec4a87fd6254,0x3fe992a1ff5c550ffec2,0xa87fd61543fea0aa1ffd,0x8d40ffac6a07ff61503f,0xeb0a81ff54540ffcec98,0x7fd764c3febaa61ffd95,0x30ffaca987fd744c3ffb,0x2261ff59130ffae4987f,0xf624c3feb1261ff54930,0xffae2987ff614c3feb0a,0x61ff50530ffa42987ff6,0x5483feb2a41ffd8d20ff,0xac6907fd53483ffb0a41,0xff58520ffaa2907fd314,0x83ffb2221ff59110ffaa,0x8887ff62443feb1221ff,0x54910ffa64885fd73d8a,0xfeb8ec57f5c362bfee6b,0x15ff7158affb82c57fdd,0x932bfaec997ed624caff,0xb82657f5d760bfae9b05,0xfd73d82feb96c1bf58b6,0xbfae3b05ff755837fb2,0xac1bf59560bfee8b06ff,0x645837eb22c17fdcd60b,0xfee4b06ff625837eb12c,0x17fdc560bfeeca85fd76,0x542ffb92a17fdc550ff2,0xc0a85fd76503fcb02817,0xfdd930bfaec985ff754c,0x2ffba2617f5d130fbac6,0x987dd434c2ffb9261f74,0xc930bfee2987f9604c3f,0xca82617f5d920bfaea90,0x5fd73483f6b1241fb549,0x20ff2c0905fd76442feb,0xa2217f5c910ff2c0887f,0x950443fca0221fe4c110]) else (natLimbs [0x320c768f1c0,0xb02418843e8f0e0c2210,0x8904683034091f0e240c,0x811da3c70285c2102408,0x843e8f0e1006c2e0f020,0xe1187070b61707810d03,0x870381a042d878844e30,0x803e860e870503084401,0xf0e8706198a00c854220,0x500030143c5a21139a0e,0x1b0a03088803b0f07084,0x6018186e0e1e0a190a12,0x10a368723c2c40f06c8f,0x870642c30602c0ec2e0f,0x2421f0b83c08602c0e1,0x88a11418dc6d0e478588,0x110906c838723c2c3858,0x7185c1e041c361c2c061,0xc6170781070d880b20d1,0xe0e1b0a17038da1c8f0b,0xd001b8d91f0e0b85871,0xe0da1f0e43050620c160,0x192405a1f0e0a12150a,0x2186d810710478a41428,0x3c87a181c38510c41828,0x70710f071106430501e0,0xe208c1403a1a1c0f178d,0x14800506d0e4303c70b8,0x510d148025e1c0f20281,0x28321a289207838841a3,0xd0d0e10481b41a191f0e,0x18448147a1a1c28dc2e8,0x64ba051f0e1e0c8647c3,0x84434383a11100a16114,0x383a11100c1408c381e2,0x2190c210881a010e0788,0x8708866010e078f06098,0x443a2207080603044780,0xe1b8a3c0c606221181a6,0x21e370714110e8881c20,0x140c111e0386e2e04790,0x3088e0390f1b83890ac1,0x90c11078388238440f0e,0x78884c30840d0008c38,0x1e221c2e8108c021c0f1,0xb8e1288c1822921b8381,0xe4044210643074391148,0x3c1c50190a8f10c3851,0xe0650c9942a3e1c38190,0x68f10c3851206d068647,0xc386832191f0e100c814,0x78861c28dc2e9740a191,0xf0e1e0c8647c3848321a,0x1c8f13063787a181d071,0xb0618432621e0e838f06,0x4303c1c8d838d831bc3d,0xc0e838d834121838388,0x783a0e40560c82430712,0xa0f0741c9144190c1c13,0x83c1d072204240ea0c0c,0x8f870e378123e1c17170,0xb83c08581c2a0c783b1b,0xc0a1c8f1c103b40c3a04,0x8f1c0c1cc2e0f0223070,0xc411e0e86f028743e063,0x620143c1d0de05038743,0xc6c40f06e3a0303a070f,0x1b101e0340c6d0f070d0,0x1e23e1c19170b83c086,0x1c2c00481d418191f0e,0x1c461ac2e0f0206070e2,0x30e61707810303871bc0]))
def g127H10 (j : Nat) : Nat := if 4 ≤ j then 0 else (if j<2 then (if j<1 then (natLimbs [0x961c2509,0x18058e957bb13e01190,0x31e1b4620000a4dd5,0x94129867a1012bb562b2,0x222c137cdbbfd4180e4e,0x56e014c768e3e46e5c8a,0x290f13bd42de2a700007,0x96514940a0720170feb,0x5ab40f860aa38d700006,0x277bd8561066d5e5e426,0x1977c682632000020e90,0xe11bd9ebd8250000f,0xc1b524fcce8000060140,0x31b561216a6cfc699,0x22c0000820b90fbb60c7,0x5178a0145e006b50bd4,0x1ccb5a1f53a781651d19,0xd1d17762c4545d712b9,0xcc38a46f040a2a010cf7,0xeb51631404491d0607e3,0x8fd982160f9062b614d,0xc1eb5aaee2815a46c293,0x18230e1102b61ffe2624,0x20d609cb206922b00000,0x413ce4510000fd792,0x1a4b22aa4ad715600004,0x286341cfc1d8a8610332,0x25400000000f0422a970,0xdc07a92ba0d92c3c58b0,0x316b6e5aa0d08e43d,0xc411362aaa0000e1233,0x227b61540520a1792393,0x25cb2b6708dd1b8be252,0x4bc1e0f15fc090d154d,0x1c229517175516561e6f,0x12231d3625b0000b0a51,0xdac989c0000924481465,0x96bd4a1a840f18bf234f,0x60aeca1202c894bfe349,0x17da2a56c30b086d1809,0xea0948fba0854178cb10,0x5131f2050,0x94930000f920f046a,0x89492112cf97a00003,0xe3640a9a0c3a087209ea,0x1e5dc6735a3f575e05a0,0xd97dadc5aa6321422,0xe9ff011a0aca001a0174,0x5cd0b900000e5816a95,0x169169b0000e02e20cd9,0x1d7360eb212323c70c2f,0x85ba066c59dd5a821c50,0x61200007032e1fac4ec7,0x1c6c96491f0717ea1ee7,0xdba36b4f07d307cacb21,0x1590686d18f283ea1c04,0x25832b30000f2a8fc574,0x63ed19b3db612a9acb3f,0x347969c62a0189e065f,0x85e41b341fb462cfe5c1,0x112d25d91bb3e7550cb9,0x42a6049d198be8e22ad7,0x1245d64f97f3411c1dce,0x221280ab1a1a1c75d939,0xda6e0d601395d5cfdbc2,0xa121260a053b419c12a1,0x844e08a224821ed311a7,0x42b6e715a8e04904111e,0x59145d1041244231dd18,0x804807d8900201038d41,0xe320100805a91a01c142,0xf020267c170285412000,0xda0e0800040045005040,0xcb80b060080a5838814,0x34000090c6a000400408,0x16f86c160202800040d,0x70d802090103ce26e00,0x600023f896011057,0x41c120791014039980cb,0xc483f800043000048080,0x37983048221813c7e430,0x88bc2a070280c4238058,0x186a4900018000113800,0x8631009b01a170100044,0x790a8201c015c0380001,0x198281e000281c0a3907,0xe846332883c60010001,0x1e2919038000a0782c0,0x3c1208076300084c481,0xc0003c000002008e6100,0x83cfa080100d82602c1,0x749a0302930a26c0b800,0x782e0101054040180800,0x6000020f008080c02,0x20440a0400884040201,0x90d9c04028283c0e109c,0x812000680cec08030000,0x40004028560600000141,0x7000000c050295068090,0x980c1844418604003078,0xba07008d4002c050f0,0x8004600c4026020d804,0x5048683603010e80000]) else (natLimbs [0xc5d52c10,0x53df40c000008dec40d6,0x28d0000949e4974843f0,0x61700000000665d00009,0xb6ade6f050000000001,0x40611940000617600007,0x295905b6224000098b73,0x1bc68751d1ba235e0b59,0x10dec56556278b88cfac,0x109d10bf0411a27520c6,0x94dd0137283340ab5670,0x281a252d8dc6deed1aca,0xcbf720339e0a029c0fa8,0x2dacc2c58dde6de082c,0x28b0d757280ca0c6d9e1,0x1e9145002751d2a2b8a,0x1a288a172c571d938121,0x6b19449d1cfa08084910,0x194e000000001e577,0x59a7d70e1f4d1c8380f2,0x63691554d13209f6054f,0xaa390afc2ba11bae0374,0xce0cfe21343e7cf1588,0x29f902405e2316e822d0,0xc114408505b361274,0xe4e663ce20e08ace0779,0xdb40000bc5ae90256b2f,0x166cc0fe27919d301dc,0x2ae68f3d1b67407809df,0xda46e4d517f9db59199e,0x3b56fdd044981a19f3,0x26f8061a14b2202a21fe,0x6a6ae4f78136143c9373,0xc5e698612d60f60965e,0x285dc4d0536558559848,0x92501014105124c46a87,0x29b1dbe6859a29200004,0x69a9d67d4523c5440ed1,0x2ab05c7d1619dc2a1a98,0xb0a0b2cd6e29f225d2e,0x2b7000050a1f2a451bd2,0x26800001097bd3c14312,0x45314485d0000054350,0x4ccc6a0000b17200000,0x7c5fe5739a7f6d2f5,0x808da9688ab0000003bd,0x128000025991266a45f2,0x6330000b12fd0b429f7f,0xe4bf27fe5b8519e92595,0x192a204d0c8421ec2565,0x29a0000503a100ea0744,0x299000000001284e2ac6,0x4238035bdc409769dae5,0xaa4c14d2413000050bb5,0x282696c1073f6af416c2,0xf284ed610721a552c2f,0xd9fe2a1d0f40c3191704,0x4d7dbdc932b1eb6099b,0x23de24171aa20ffc0564,0x6ac10430000e232c55dc,0x17ad0d5f059828852890,0xa95621b228ca0b3c1a81,0xfca2c6a267a15cfcb59,0xde510d412870000f884a,0x36e058805511f58a030,0x419a51df40c12d5bc,0x148f23edc4a3133458f0,0x65e809ef08a50,0xa5da602f7570b,0x1afc12e28ba0eb3c006c,0x1689021000041da00004,0xaa56461ac1a203026a7d,0x181c069c9d57de800000,0xdbf269900ee424202255,0xc5e4569d249b408d11e0,0x124ade39b2407,0x1b7d2573e86928a917c3,0x262df08d59367331bf0,0xfd9dd01b784100003,0x9dd1208290740dc85b08,0x4dac598dc78000000005,0x14ead07b4ae00f5f0ef6,0xb1103ea9d9b1aeae762,0x5df01cba554859e0000a,0x1ad352f61cd0079e0818,0xc1384294009b07240470,21807,0x8e00002e08195300006,0x29e308b0000e00400000,0xd51525228e1d5f8820,0xc1935db1ee94d2070,0x5580110fb616b,0x1645448b5ad0000d0230,0x4d9b761d0000b21cf,0xd31e03009400000561f,0x29800006648c9d800009,0xd8e9b010ca0e54ccae2,0xeaa537a1b90000e8e82,0x5ebe1fc853e80e7f2706,0x147b215f1d8413248157,0xaee0d7018331736120f,0x11381a7fc9e307681be2,0xc6b81c1529ce5a9820ad])) else (if j<3 then (natLimbs [0x8a2b26be,0x4f316aaa5e000092007,0x97e54c8b210000000000,0x3dfb7d37348da1024,0x2be0000690a766c0000d,0x19082b5000065a000000,0x54972b9d5b9a06cf2b08,0x752535614a000041a3b,0x24e306321b4210c515de,0x2b4cc5572610dc610685,0x59bee6c1ebd026e2983f,0x220000911d000000000,0x528fc4323246d,0x70300cc1871e3762793,0x216923a0000ccea8297f,0x2338012ba06000082a64,0x1e988f5bc18b06440480,0x40a7c94c00e5c141c,0xd5871dbb9f5a1f30000a,0x9f1255100005d9ce1e87,0x29db5820000816db1031,0xeb7a6a3d619f07800009,0xd6f000021cee05dce9ef,0xaa65440b18a0000c28e8,0x158130000012236a1af,0x3fa22f92963219d0cc8,0x44300000000d27b3c622,0xe9a8093015ae2650000d,0x167b21869b8615b00003,0x60b0000983fe230f0f77,0x2384cfc00000000c1531,0x211ad6d2e6631f1b8867,0x1b2f255e2aa000000008,0x2718638edb74ebcc21aa,0x6fc0dd61b1b14f506a7,0x126a4141188d4db00005,0x41b5038b1ec2610f1a0b,0x4a060bf000000000000e,0x2be5500005cffc0e29,0x16330570171106d11502,0xa8911f6e507000041176,0x5d4f08c6c4f7debc410e,0x9e33c04acc3232944,0x2200000d01acc76f209b,0x20e26cb00f100500000,0x716f20e6e0f1893cb,0x2af641d7196f0da21291,0x2591f7000061fd7e240,0x6c9d827dc1c910eb5,0x5d9427485a210c9a02a0,0x1910000b26af8a40,0x60c6450f78d6cca05,0x21d127271de04d901dd9,0x15e34d8bd5a0000a6ab3,0x450592eca14e1158083f,0xd80e10071ea712582690,0xe89ebbe613c110103c0,0x9b0000f264d15730fde,0x53c80d98915f2c08a79e,0x1f900b711e2824b3aab1,0x494b20fea52000000009,0x6350000855300000dfc3,0x2379253b088c0a490a63,0x69c00f9b178a69d8896c,0x65e710aa669e140207b6,0x151c0a84d1a103d55774,0x24794ee2071342210b88,0x60d60d21564000090312,0x5e5e80109536aa51f8a,0x1971628067948e1e6ba,0x1c3c23b06bad0391db81,0x9e8b4343104f0a35db2e,0xcfba11cc18e01c4a0607,0x5d306114dca4a8bdc775,0xa9100008226897c4c611,0x166a0e362a341ef52312,0x5a512b2c0bc505f627e6,0x18d2c5320e0407a30c0a,0xdafd293225fe5dd7ce9e,0x2a229cd523611388263d,0x5790000161c0ea20409c,0x95400004c88f27c05a70,0xc1a60000ace6f01f6,0x24500ada09aee5900000,0xd9785a4c31955,0x5ee0952000030db00000,0x611fc2bd81f2323f0,0xbe25d6719c02296db0f,0xa9301b02a19000041790,0x42b104dcc,0x11800000000600a96ad0,0x184a27800004541bc7b9,0x275d13dd90611ab813fe,0x920d9690ab6a8536940,0x460404e40ec7116b18c2,0x9eaf273025ae18575d83,0xc73a62dd1862174dc7a8,0x1d60e3d200769f4500bf,0x1e77427590b00009dc1e,0x10fea198f6101c51080,0x6ea1fe10283135b0dfe,0x2170000ee200000417b3,0xe5b60de0000322e02bc0]) else (natLimbs [788466,0x160784230a2b13ae6041,0x21381e342bf6a87710e9,0xcc1e1e4b1d4d0c720847,0xd710214d24dba1cecd60,0xb405d603d590b2513,0x25e00008291b08980f34,0x26d40bab58c1e56d27ab,0xf0e8b96091a09812764,0xe1c72430000b62ea1caa])))
def g127D11 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0xa160e04381860685838,0x1020e18180c083c38500,0x8583810e06181a160e04,0x58387061405000f0e1,0x81a160e0438581061100,0x30f0e1c1a160e043850,0x683820f0e071bbda8bd5,0x120cd0511906c00ffd8b,0xfd62ff4cbff60ff583fd,0x50ff503fd30ff483fd10])
def g127H11 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x3313e1da45,0x281f622289fa80c70f71,0x78f041c0504f8000b01f,0xc6f758aa39740b812000,0xa19fdd8c34d0bc000e5,0x8dc18644c00051e18164,0xd2000071ddc6d0002729,0x11578113104000d184e3,0x138b2817d954036f1c74,0x50453500651ec000216b,0x67445e970c094027695,0x3465c175c2e800583f00,0x27ff517a3e000341ff,0x946a380998828a530000,0x11ac82d413614440e0b1,0x740ae826c93087f00008,0x470c187c2089f1ce02f,0xe3b712c96080cc000000,0x3414c1971880005c,0x358830000000b500000c,0x9d9882cc0b42aa133880,0xf0f317605dfc090c2800,0x3d0e468000385ffd2a6,0x6ec2040006410000b04d,0x44a000136db0f8000c0e,0xc072e192d3c1de381b61,0x46037350d201611ec0f9,0x842c0eb53ac4670d4710,0x7180547389871bf12126,0x70c20c6ed14db620000c,0x31d83000099040008080,0xc5431c2349281440dd97,0xb90a51f990171a940a55,0x9474790510790c2e4663,0x7982ca4c7d5fb9f4b67,0x5884e5281d60599d9ad1,0x882ac3a8a0355ea076a,0x36f5b400000004560001,0xa78910ef1d0000c5b657,0x6f68000301590c845ce1,0xa48452d62e3d64cb84ff,0x87403c092849a17ac7a,0xdd90000d0a5c23290000,0x1458a9df41ca0e4f,0x7741105034d8ea352975,0x440ecc50630000c02000,0x1d3d650641a602114891,0xb1209e1cc44e915d8740,0xdc3a6d5402c425cf2b57,0x303e0046510004511c01,0x513a9805010013013c36,0x21005e0e000c011c180a,0x24102b5a0425000b0d00,0x304420160d10012201,0x1e1d0c190c09050812])
def g127D12 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x5080c1010037f
def g127H12 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [38962,0x5474200000486a536498,0x502205500664904dda89,0x121010019551471ad693,0x55807289430016b02459])
def g127L : Nat → Packing
  | 6 => (89,6,7,0,0,10,0,g127D6)
  | 7 => (765,5,7,0,0,15,0,g127D7)
  | 8 => (1210,4,7,0,0,16,0,g127D8)
  | 9 => (711,3,7,0,0,16,0,g127D9)
  | 10 => (132,2,7,0,0,14,0,g127D10)
  | 11 => (10,1,7,0,0,9,0,g127D11)
  | 12 => (1,0,7,0,0,0,0,g127D12)
  | _ => emptyPacking
def g127I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupWord 37 191 7 13 7 2 g127H7
  | 8 => lookupWord 335 2153 7 16 10 2 g127H8
  | 9 => lookupWord 474 7019 4 17 11 2 g127H9
  | 10 => lookupWord 308 1409 9 16 10 2 g127H10
  | 11 => lookupWord 60 277 8 14 8 2 g127H11
  | 12 => lookupWord 6 31 5 10 4 2 g127H12
  | _ => fun _ => none
def g127 : Forest := ⟨127,12,fun i => g127Y[i]?.getD (0,0),g127C,g127A,g127L,g127I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P6_0 : block g127 6 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P6_2 : block g127 6 2 87=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g127B6 : block g127 6 0 89=true := (@block_merge g127 6 0 2 87 g127P6_0 g127P6_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P7_0 : block g127 7 0 63=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P7_63 : block g127 7 63 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P7_159 : block g127 7 159 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P7_255 : block g127 7 255 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P7_351 : block g127 7 351 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P7_447 : block g127 7 447 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P7_543 : block g127 7 543 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P7_639 : block g127 7 639 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P7_735 : block g127 7 735 30=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g127B7 : block g127 7 0 765=true := (@block_merge g127 7 0 351 414 (@block_merge g127 7 0 159 192 (@block_merge g127 7 0 63 96 g127P7_0 g127P7_63) (@block_merge g127 7 159 96 96 g127P7_159 g127P7_255)) (@block_merge g127 7 351 192 222 (@block_merge g127 7 351 96 96 g127P7_351 g127P7_447) (@block_merge g127 7 543 96 126 g127P7_543 (@block_merge g127 7 639 96 30 g127P7_639 g127P7_735))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_0 : block g127 8 0 41=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_41 : block g127 8 41 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_137 : block g127 8 137 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_233 : block g127 8 233 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_329 : block g127 8 329 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_425 : block g127 8 425 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_521 : block g127 8 521 7=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_528 : block g127 8 528 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_624 : block g127 8 624 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_720 : block g127 8 720 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_816 : block g127 8 816 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_912 : block g127 8 912 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_1008 : block g127 8 1008 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_1104 : block g127 8 1104 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_1200 : block g127 8 1200 10=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g127B8 : block g127 8 0 1210=true := (@block_merge g127 8 0 528 682 (@block_merge g127 8 0 233 295 (@block_merge g127 8 0 41 192 g127P8_0 (@block_merge g127 8 41 96 96 g127P8_41 g127P8_137)) (@block_merge g127 8 233 192 103 (@block_merge g127 8 233 96 96 g127P8_233 g127P8_329) (@block_merge g127 8 425 96 7 g127P8_425 g127P8_521))) (@block_merge g127 8 528 384 298 (@block_merge g127 8 528 192 192 (@block_merge g127 8 528 96 96 g127P8_528 g127P8_624) (@block_merge g127 8 720 96 96 g127P8_720 g127P8_816)) (@block_merge g127 8 912 192 106 (@block_merge g127 8 912 96 96 g127P8_912 g127P8_1008) (@block_merge g127 8 1104 96 10 g127P8_1104 g127P8_1200))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_0 : block g127 9 0 4=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_4 : block g127 9 4 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_100 : block g127 9 100 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_196 : block g127 9 196 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_292 : block g127 9 292 43=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_335 : block g127 9 335 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_431 : block g127 9 431 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_527 : block g127 9 527 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_623 : block g127 9 623 36=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_659 : block g127 9 659 52=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g127B9 : block g127 9 0 711=true := (@block_merge g127 9 0 335 376 (@block_merge g127 9 0 100 235 (@block_merge g127 9 0 4 96 g127P9_0 g127P9_4) (@block_merge g127 9 100 96 139 g127P9_100 (@block_merge g127 9 196 96 43 g127P9_196 g127P9_292))) (@block_merge g127 9 335 192 184 (@block_merge g127 9 335 96 96 g127P9_335 g127P9_431) (@block_merge g127 9 527 96 88 g127P9_527 (@block_merge g127 9 623 36 52 g127P9_623 g127P9_659))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P10_0 : block g127 10 0 59=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P10_59 : block g127 10 59 73=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g127B10 : block g127 10 0 132=true := (@block_merge g127 10 0 59 73 g127P10_0 g127P10_59)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P11_0 : block g127 11 0 10=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g127B11 : block g127 11 0 10=true := g127P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P12_0 : block g127 12 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g127B12 : block g127 12 0 1=true := g127P12_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127T : checkedTables g127 12 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g127 0 0 0 = true)
  · exact (rfl : block g127 1 0 0 = true)
  · exact (rfl : block g127 2 0 0 = true)
  · exact (rfl : block g127 3 0 0 = true)
  · exact (rfl : block g127 4 0 0 = true)
  · exact (rfl : block g127 5 0 0 = true)
  · exact g127B6
  · exact g127B7
  · exact g127B8
  · exact g127B9
  · exact g127B10
  · exact g127B11
  · exact g127B12
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127G : graphValid g127 (boundsBefore K119) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low127 : Lower true (varsX 127) (graphGoal 127) 13 := lower_forest (g:=g127) (i:=0) (hints:=4146) (before_sound K119 V119) g127G g127T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K127 := extendKnown K119 13 [(127,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V127 : Known true K127 := extend_ok (m:=127) V119 low127 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255R : Impossible true graph 13 sevenInputs.toFinset := by
  change Impossible true (graphGoal 255) 13 sevenInputs.toFinset
  exact cut_root (m:=255) (before_sound K127 V127) (128,0,127,0,13) (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.L_meta_121998

open PEqualNP.Outside.L_meta_121998 in
theorem PEqualNP.Outside.L_meta_121998 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o fit _ correct
  exact replaceShort g255R gates o fit correct
