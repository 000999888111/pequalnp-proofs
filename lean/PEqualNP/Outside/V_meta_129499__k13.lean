import PEqualNP.Defs
/- SPDX-License-Identifier: Apache-2.0
   Checker and bridge adapted from open-goat/pequalnp-proofs pull requests #142272
   (grayboywilliams, V_meta_128109__k13.lean) and #141867 (b-chase, V_meta_127691__k13.lean). Namespace and row payload changed. -/

namespace PEqualNP.Outside.V_meta_129499__k13

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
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
def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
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
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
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
abbrev Row := Fin 64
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
      simp [eqv]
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
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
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
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | 5 => 0xffffffff00000000
  | _ => 0x0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^64 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 64 && Nat.blt p.2 64 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,ite_eq_left rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  dsimp at *; omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^64) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^64 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 64
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [Bool.cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^64)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^64 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^64 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^64 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^64 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^64 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29)
        (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨63, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨63, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨63, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨63, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨63, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨63, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨63, by omega⟩ h = true := by
      cases hb : bit ⟨63, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨63, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨63, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
theorem phaseSlice {R T R' G E' d L vs w} {flip : Bool}
    (hB : baseOK G R' E' = true) (hL : LowN true R' G L)
    (h : sliceChk R (if flip then Nat.xor T full else T) R' G d vs w = true) :
    SliceN true R T (d,L,vs) := by
  have b := baseOK_ok hB
  simp only [sliceChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.any_eq_true, Nat.blt_eq, List.contains_eq_mem,
    decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  let v := restrictRows f (observe (W T))
  have e : (if flip then inv v else v) = observe (W G) := by
    funext r
    have eq := (hr r.val r.isLt).2
    change (if flip then Nat.xor T full else T).testBit (f r).val = G.testBit r.val at eq
    have hf : full.testBit (f r).val = true := by rw [← bit_W (f r) full, W_full, bit_one]
    have obs : v r = T.testBit (f r).val := bit_W _ _
    change (if flip then inv v else v) r = bit r (W G)
    rw [bit_W, ← eq]
    cases flip
    · exact obs
    · change Bool.not (v r) = (Nat.xor T full).testBit (f r).val
      rw [obs, tb_xor, hf]
      cases T.testBit (f r).val <;> rfl
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · exact Or.inr (Or.inl ⟨false,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · exact Or.inr (Or.inl ⟨true,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · have eq : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [eq]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · intro hc
    apply observe_proper b.prop
    rw [← e]
    cases flip
    · exact hc
    · exact inv_constant hc
  · intro p bank run hit
    apply hL p bank run
    rw [← e]
    cases flip
    · exact hit
    · exact avail_inv rfl hit

theorem lowProjected {R T E d L vs k}
    (hB : baseOK T R E = true) (sl : SliceN true R T (d,L,vs))
    (h : k < L + sumc d (R.map xN)) : LowN true R T (k+1) := by
  have root := baseOK_ok hB
  obtain ⟨⟨f,roots,dom,rest,nc,lo⟩,_⟩ := sl
  apply lowOf hB
  intro j hj live
  have run := list_run live (rootsW R) root.nodup rfl
  have supply' : supply true (roots.map observe)
      (((rootsW R).map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    exact rest w hw
  have cost' : sumc d (R.map xN) ≤ mass (((rootsW R).map observe).map (restrictRows f)) := by
    simpa only [rootsW, RF, List.map_map, Function.comp_def] using sumc_ok dom (R.map xN)
  have bound := projected_bound f run nc Reach.start supply' lo
  change L + mass (((rootsW R).map observe).map (restrictRows f)) ≤ 0+j at bound
  omega

theorem levelAppend {u T k} {l r : List StP}
    (hl : LevelNT u T k (.leaf l)) (hr : LevelNT u T k (.leaf r)) :
    LevelNT u T k (.leaf (l ++ r)) := by
  intro b p hp
  change p ∈ l ++ r at hp
  rcases List.mem_append.mp hp with h | h
  · exact hl b p h
  · exact hr b p h
abbrev LA {u T k l r} := @levelAppend u T k l r

def w0 : Nat := 0xff00ff00ff00ff00
def w1 : Nat := 0xf0f0f0f0f0f0f0f0
def w2 : Nat := 0xaaaaaaaaaaaaaaaa
def w3 : Nat := 0xcccccccccccccccc
def w4 : Nat := 0xffff0000ffff0000
def w5 : Nat := 0xaaaa0000aaaa0000
def w6 : Nat := 0xffffffff00000000
def w7 : Nat := 0x3030303030303030
def w8 : Nat := 0xaaaa0000aaaa
def w9 : Nat := 0xeeeecccceeeecccc
def w10 : Nat := 0xaaaa8888aaaa8888
def w11 : Nat := 0x4444cccc4444cccc
def w12 : Nat := 0xfcfcfcfcfcfcfcfc
def w13 : Nat := 0xf0f00000f0f0000
def w14 : Nat := 0x8888888888888888
def w15 : Nat := 0xffffccccffffcccc
def w16 : Nat := 0xfff0fff0fff0fff0
def w17 : Nat := 0xffaaffaaffaaffaa
def w18 : Nat := 0xffccffccffccffcc
def w19 : Nat := 0xf0f00000f0f00000
def w20 : Nat := 0x2222222222222222
def w21 : Nat := 0xf000f000f000f0
def w22 : Nat := 0xffc0ffc0ffc0ffc0
def w23 : Nat := 0x3333000033330000
def w24 : Nat := 0xeeeeeeeeeeeeeeee
def w25 : Nat := 0xa0a0a0a0a0a0a0a0
def w26 : Nat := 0xff000000ff000000
def w27 : Nat := 0xc0c0c0c0c0c0c0c0
def w28 : Nat := 0x5555000055550000
def w29 : Nat := 0xfffff0f0fffff0f0
def w30 : Nat := 0xb0b03030b0b03030
def w31 : Nat := 0xff000000ff0000
def w32 : Nat := 0xcfcfcccccfcfcccc
def w33 : Nat := 0xff44ffccff44ffcc
def w34 : Nat := 0xff00ffccff00ffcc
def w35 : Nat := 0xffffaaaaffffaaaa
def w36 : Nat := 0xa0a0a0a0a0a0a0a
def w37 : Nat := 0xff00f000ff00f0
def w38 : Nat := 0xffffffffff00ff00
def w39 : Nat := 0xaa00aa00aa00aa
def w40 : Nat := 0xcc00cc00cc00cc
def w41 : Nat := 0x30003000300030
def w42 : Nat := 0xafafaaaaafafaaaa
def w43 : Nat := 0xffa0ff00ffa0ff00
def w44 : Nat := 0xf4f4fcfcf4f4fcfc
def w45 : Nat := 0xffffffffcc00cc00
def w46 : Nat := 0xfafafafafafafafa
def w47 : Nat := 0x8a8a8a8a8a8a8a8a
def w48 : Nat := 0xa0a00000a0a00000
def w49 : Nat := 0xcccccccc
def w50 : Nat := 0x5050505050505050
def w51 : Nat := 0xf0f00000f0f0
def w52 : Nat := 0xcccc0000cccc
def w53 : Nat := 0xaa00aa00aa00aa00
def w54 : Nat := 0xffaa0000ffaa0000
def w55 : Nat := 0xbaba3030baba3030
def w56 : Nat := 0xffeeffccffeeffcc
def w57 : Nat := 0xfa00f000fa00f0
def w58 : Nat := 0xaaaaaaaa00880088
def w59 : Nat := 0xfcfc0000fcfc0000
def w60 : Nat := 0xfcfcccccfcfccccc
def w61 : Nat := 0xc0c0c0c0c0c0c0c
def w62 : Nat := 0xececccccececcccc
def w63 : Nat := 0xfafaf0f0fafaf0f0
def w64 : Nat := 0xfff00000fff00000
def w65 : Nat := 0xffffffffcccccccc
def w66 : Nat := 0x3333303033333030
def w67 : Nat := 0xcfcf0000cfcf0000
def w68 : Nat := 0xa8a8a8a8a8a8a8a8
def w69 : Nat := 0xa0aaaaa0a0aaaaa
def w70 : Nat := 0x5050f0f05050f0f0
def w71 : Nat := 0xf0fff0f0f0fff0f0
def w72 : Nat := 0xffffffffc0c0c0c0
def w73 : Nat := 0xff30ff30ff30ff30
def w74 : Nat := 0xffffffff00cc00cc
def w75 : Nat := 0xa0a0aaaaa0a0aaaa
def w76 : Nat := 0xb0003000b00030
def w77 : Nat := 0xee00cc00ee00cc
def w78 : Nat := 0xaa00aa88aa00aa88
def w79 : Nat := 0xf0f03030f0f03030
def w80 : Nat := 0x2222000022220000
def w81 : Nat := 0xf0a0f0a0f0a0f0a
def w82 : Nat := 0xaaaaaaaa80808080
def w83 : Nat := 0xff000000fff00000
def w84 : Nat := 0x3300330033003300
def w85 : Nat := 0xf000f000f000f000
def w86 : Nat := 0x5555444455554444
def w87 : Nat := 0x5454545454545454
def w88 : Nat := 0xd0d0d0d0d0d0d0d0
def w89 : Nat := 0xf0003000f00030
def w90 : Nat := 0xa0a8a8a0a0a8a8a
def w91 : Nat := 0x3330333033303330
def w92 : Nat := 0xecececececececec
def w93 : Nat := 0xff000000ff00
def w94 : Nat := 0xcc00cc00cc00cc00
def w95 : Nat := 0xf0f0f0f0
def w96 : Nat := 0xf0f0c0c0f0f0c0c0
def w97 : Nat := 0xc0c0f0f0c0c0f0f0
def w98 : Nat := 0xcececececececece
def w99 : Nat := 0xffc00000ffc00000
def w100 : Nat := 0xffe0ffc0ffe0ffc0
def w101 : Nat := 0xffaaff00ffaaff00
def w102 : Nat := 0xe0e0c0c0e0e0c0c0
def w103 : Nat := 0x1010303010103030
def w104 : Nat := 0xcececccccececccc
def w105 : Nat := 0xaaaaa0a0aaaaa0a0
def w106 : Nat := 0xeecceecceecceecc
def w107 : Nat := 0xaaaaaaaa00a000a0
def w108 : Nat := 0xffffffff00f000f0
def w109 : Nat := 0xcccccccccc00cc00
def w110 : Nat := 0xf3f3f0f0f3f3f0f0
def w111 : Nat := 0x3232323232323232
def w112 : Nat := 0xf0f0c0c0f0f0c0c
def w113 : Nat := 0xf5f5f0f0f5f5f0f0
def w114 : Nat := 0xfcfc0000fcfc
def w115 : Nat := 0xbabababababababa
def w116 : Nat := 0xfc00fc00fc00fc00
def w117 : Nat := 0xfc00fc00fc00fc
def w118 : Nat := 0xfff4fffcfff4fffc
def w119 : Nat := 0x3030323230303232
def w120 : Nat := 0x8a8a88888a8a8888
def w121 : Nat := 0xa0a00000a0a0000
def w122 : Nat := 0xdddd0000dddd0000
def w123 : Nat := 0xfff0fffcfff0fffc
def w124 : Nat := 0x8888000088880000
def w125 : Nat := 0xf0f0fafaf0f0fafa
def w126 : Nat := 0xf0f05050f0f05050
def w127 : Nat := 0xcccc0000cccc0000
def w128 : Nat := 0xf0f00003fff0000
def w129 : Nat := 0xff30ff30
def w130 : Nat := 0x4444444444444444
def w131 : Nat := 0xff00ff00
def w132 : Nat := 0xf0f0f0f030303030
def w133 : Nat := 0xfffffffff000f000
def w134 : Nat := 0xf0f0f0f0f000f000
def w135 : Nat := 0xf0f0a0a0f0f0a0a
def w136 : Nat := 0xff00cc00ff00cc00
def w137 : Nat := 0xff00cc00ff00cc
def w138 : Nat := 0x5555505055555050
def w139 : Nat := 0xccccfcfcccccfcfc
def w140 : Nat := 0xf2f2f2f2f2f2f2f2
def w141 : Nat := 0x2aaaaa002aaaaa
def w142 : Nat := 0xaa000000aa0000
def w143 : Nat := 0xc0c0c8c8c0c0c8c8
def w144 : Nat := 0x2a002a002a002a
def w145 : Nat := 0x2020202020202020
def w146 : Nat := 0x8888aaaa8888aaaa
def w147 : Nat := 0x5f5f00005f5f0000
def w148 : Nat := 0x2222aaaa2222aaaa
def w149 : Nat := 0x3030f0f03030f0f0
def w150 : Nat := 0xf000f000f000f00
def w151 : Nat := 0xffffff00ffffff00
def w152 : Nat := 0xff00ff00c000c000
def w153 : Nat := 0xff00ff00c000c0
def w154 : Nat := 0xff00ff00fff0fff0
def w155 : Nat := 0xf0f0f0f000c000c0
def w156 : Nat := 0xff00ff0033003300
def w157 : Nat := 0xcccccccc00c000c0
def w158 : Nat := 0x3333333300300030
def w159 : Nat := 0x3333333333003300
def w160 : Nat := 0xffffffff30303030
def w161 : Nat := 0xff00ff00ffccffcc
def w162 : Nat := 0xf0f0fefef0f0fefe
def w163 : Nat := 0x5454444454544444
def w164 : Nat := 0xeeee0000eeee
def w165 : Nat := 0xfafa0000fafa0000
def w166 : Nat := 0xfafa0000fafa
def w167 : Nat := 0xdcdcdcdcdcdcdcdc
def w168 : Nat := 0xbbbbaaaabbbbaaaa
def w169 : Nat := 0xbbb03330bbb03330
def w170 : Nat := 0xba003000ba0030
def w171 : Nat := 0xa0a0a8a8a0a0a8a8
def w172 : Nat := 0xf400fc00f400fc
def w173 : Nat := 0xffb0ff30ffb0ff30
def w174 : Nat := 0xaafa00f0aafa00f0
def w175 : Nat := 0xa8a88888a8a88888
def w176 : Nat := 0x3232303032323030
def w177 : Nat := 0xf0f0fcfcf0f0fcfc
def w178 : Nat := 0xeaeac0c0eaeac0c0
def w179 : Nat := 0xfcfc5454fcfc5454
def w180 : Nat := 0x3030baba3030baba
def w181 : Nat := 0x5454fcfc5454fcfc
def w182 : Nat := 0x4c4ccccc4c4ccccc
def w183 : Nat := 0xc0c0ccccc0c0cccc
def w184 : Nat := 0x2a2a2a2a2a2a2a2a
def w185 : Nat := 0x50f050f050f050f0
def w186 : Nat := 0xcfcccfcccfcccfcc
def w187 : Nat := 0xff0fff00ff0fff00
def w188 : Nat := 0xf0a0f0a0f0a0f0a0
def w189 : Nat := 0xffaa0000ffaa
def w190 : Nat := 0xfff00000fff0
def s0_T : Nat := 0x7e7e7e7e7e7e7e7e
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by
  intro q h; cases h
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,9,s0_C.map (mkCut true s0_Z),(RN (RN (RN (RN (RL (1,0)) (RL (3,0))) (RL (6,7))) (RN (RL (3,7)) (RL (1,7)))) (RN (RN (RL (2,0)) (RL (5,7))) (RN (RL (4,0)) (RL (2,7))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D1 : BTree StP := BL []
theorem s0_I1 : LevelNT true s0_T 1 s0_D1 := levelEmpty
noncomputable def s0_G2x0 : List StP := [([w14,w24,w1],[3,4,9]),([w2,w3,w140],[2,3,4,7]),([w2,w3,w88],[1,3,4,5]),([w2,w3,0xf4f4f4f4f4f4f4f4],[1,3,4,5]),([w2,0xb0b0b0b0b0b0b0b0,w3],[2,3,4,6]),([w25,w3,w46],[2,6,8]),([w2,w98,w1],[2,3,4,6]),([w2,0xc4c4c4c4c4c4c4c4,w1],[1,2,5,6]),([w2,w167,w1],[1,2,5,6]),([0x8c8c8c8c8c8c8c8c,w2,w1],[2,3,4,6]),([w2,w27,w12],[1,5,7]),([0xaeaeaeaeaeaeaeae,w3,w1],[1,3,4,5]),([0xa2a2a2a2a2a2a2a2,w3,w1],[1,2,5,6]),([w115,w3,w1],[1,2,5,6]),([w47,w3,w1],[1,3,4,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_ok : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := by decide +kernel
noncomputable def s0_D2 : BTree StP := (BL s0_G2x0)
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (LL s0_B s0_W s0_I1 s0_G2x0_ok)
noncomputable def s0_G3x0 : List StP := [([w14,w2,w3,w1],[1,2,3,4,5,6,0]),([w2,w3,w24,w1],[1,2,3,4,5,6,0]),([w20,w2,w3,w1],[1,2,3,4,5,6,9,0]),([w130,w2,w3,w1],[1,2,3,4,5,6,9,0]),([w25,w2,w3,w1],[1,2,3,4,5,6,0]),([w2,w3,w1,w46],[1,2,3,4,5,6,0]),([w36,w2,w3,w1],[1,2,3,4,5,6,8,0]),([w50,w2,w3,w1],[1,2,3,4,5,6,8,0]),([w2,w27,w3,w1],[1,2,3,4,5,6,0]),([w2,w3,w1,w12],[1,2,3,4,5,6,0]),([w61,w2,w3,w1],[1,2,3,4,5,6,7,0]),([w7,w2,w3,w1],[1,2,3,4,5,6,7,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G3x0_ok : K true s0_T s0_t 2 s0_D2 s0_G3x0 = true := by decide +kernel
noncomputable def s0_D3 : BTree StP := (BL s0_G3x0)
theorem s0_I3 : LevelNT true s0_T 3 s0_D3 := (LL s0_B s0_W s0_I2 s0_G3x0_ok)
noncomputable def s0_G4x0 : List StP := [([w2,w3,w1],[1,2,3,4,5,6,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G4x0_ok : K true s0_T s0_t 3 s0_D3 s0_G4x0 = true := by decide +kernel
noncomputable def s0_D4 : BTree StP := (BL s0_G4x0)
theorem s0_I4 : LevelNT true s0_T 4 s0_D4 := (LL s0_B s0_W s0_I3 s0_G4x0_ok)
theorem s0_L : LowN true s0_R s0_T 5 := lowSearchT s0_B s0_I4 0 rfl
def s1_T : Nat := 0x1ffa1ffa1ffa1ffa
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_slice : SliceN true s1_R s1_T (0x3333333333333333,5,[0,2,3]) := mkSlice (w := 0) s1_B s0_B s0_L rfl
theorem s1_L : LowN true s1_R s1_T 6 := lowProjected (k := 5) s1_B s1_slice (by decide)
def s2_T : Nat := 0x3ffe3ffe3ffe3ffe
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_slice : SliceN true s2_R s2_T (0x5555555555555555,5,[1,2,3]) := mkSlice (w := 0) s2_B s0_B s0_L rfl
theorem s2_L : LowN true s2_R s2_T 6 := lowProjected (k := 5) s2_B s2_slice (by decide)
def s3_T : Nat := 0x6666666666666666
def s3_R : List Nat := [0,1]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_Y : ∀ q ∈ s3_Z, SliceN true s3_R s3_T q := by
  intro q h; cases h
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,4,s3_C.map (mkCut true s3_Z),(RN (RN (RL (1,0)) (RL (2,0))) (RN (RL (1,3)) (RL (2,3)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0 : List StP := [([w2,w3],[1,2,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_G2x0_ok : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := by decide +kernel
noncomputable def s3_D2 : BTree StP := (BL s3_G2x0)
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_G2x0_ok)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 0 rfl
def s4_T : Nat := 0x6e6e6e6e6e6e6e6e
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_slice : SliceN true s4_R s4_T (0xf0f0f0f0f0f0f0f0,3,[0,1]) := mkSlice (w := 4) s4_B s3_B s3_L rfl
theorem s4_L : LowN true s4_R s4_T 4 := lowProjected (k := 3) s4_B s4_slice (by decide)
def s5_T : Nat := 0x606060606060606
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_slice : SliceN true s5_R s5_T (0xf0f0f0f0f0f0f0f,3,[0,1]) := mkSlice (w := 0) s5_B s3_B s3_L rfl
theorem s5_L : LowN true s5_R s5_T 4 := lowProjected (k := 3) s5_B s5_slice (by decide)
def s6_T : Nat := 0x2e2e2e2e2e2e2e2e
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_Y : ∀ q ∈ s6_Z, SliceN true s6_R s6_T q := by
  intro q h; cases h
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,4,s6_C.map (mkCut true s6_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s6_D1 : BTree StP := BL []
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := levelEmpty
noncomputable def s6_G2x0 : List StP := [([w2,w3,w1],[1,2,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_G2x0_ok : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := by decide +kernel
noncomputable def s6_D2 : BTree StP := (BL s6_G2x0)
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_G2x0_ok)
theorem s6_L : LowN true s6_R s6_T 3 := lowSearchT s6_B s6_I2 0 rfl
def s7_T : Nat := 0x6fe06fe06fe06fe
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3]),(0xff00ff00ff00ff00,4,[0,1,2]),(0x5555555555555555,3,[1,2,3]),(0x3333333333333333,3,[0,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_Y : ∀ q ∈ s7_Z, SliceN true s7_R s7_T q := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s7_B s4_B s4_L rfl,mkSlice (w := 8) s7_B s5_B s5_L rfl,mkSlice (w := 0) s7_B s6_B s6_L rfl,mkSlice (w := 0) s7_B s6_B s6_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (2,[])) (RL (1,[]))) (RN (RL (0,[])) (RL (3,[]))))
def s7_t : Tabs := (4,9,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RL (1,0)) (RL (10,14))) (RL (4,12))) (RN (RL (3,11)) (RL (9,13)))) (RN (RN (RL (2,0)) (RL (9,11))) (RN (RL (4,0)) (RL (10,11))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s7_D3 : BTree StP := BL []
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := levelEmpty
noncomputable def s7_G4x0 : List StP := [([w2,w3,w24,w1,w0],[1,2,3,4,5,6,7,8,9,10])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G4x0_ok : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := by decide +kernel
noncomputable def s7_D4 : BTree StP := (BL s7_G4x0)
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_G4x0_ok)
noncomputable def s7_G5x0 : List StP := [([w2,w3,w1,w0],[1,2,3,4,5,6,7,8,9,10,11,12,13,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G5x0_ok : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := by decide +kernel
noncomputable def s7_D5 : BTree StP := (BL s7_G5x0)
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_G5x0_ok)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearchT s7_B s7_I5 0 rfl
def s8_T : Nat := 0x3e3e3e3e3e3e3e3e
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_slice : SliceN true s8_R s8_T (0x5555555555555555,3,[1,2]) := mkSlice (w := 0) s8_B s3_B s3_L rfl
theorem s8_L : LowN true s8_R s8_T 4 := lowProjected (k := 3) s8_B s8_slice (by decide)
def s9_T : Nat := 0x3ae03ae03ae03ae
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := [(0x5555555555555555,4,[1,3,2]),(0xf0f0f0f0f0f0f0f,4,[0,1,3]),(0x3333333333333333,3,[0,3,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_Y : ∀ q ∈ s9_Z, SliceN true s9_R s9_T q := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s9_B s5_B s5_L rfl,mkSlice (w := 0) s9_B s8_B s8_L rfl,mkSlice (w := 0) s9_B s6_B s6_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (1,[(1,0,2)]))) (RN (RL (1,[])) (RL (2,[]))))
def s9_t : Tabs := (4,17,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RN (RL (2,6)) (RL (9,11))) (RL (3,10))) (RN (RL (2,0)) (RL (1,13)))) (RN (RN (RL (9,13)) (RL (1,6))) (RN (RL (5,13)) (RL (7,13))))) (RN (RN (RN (RL (2,10)) (RL (5,12))) (RN (RL (7,6)) (RL (7,0)))) (RN (RN (RL (1,0)) (RL (1,11))) (RN (RL (8,10)) (RL (7,15)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s9_D2 : BTree StP := BL []
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := levelEmpty
noncomputable def s9_G3x0 : List StP := [([0xf0c0f0c0f0c0f0c,w2,w3,w0],[1,2,3,11,13,14]),([0xbbaabbaabbaabbaa,w3,w1,w0],[1,2,3,4,5,6,10])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G3x0_ok : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := by decide +kernel
noncomputable def s9_D3 : BTree StP := (BL s9_G3x0)
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_G3x0_ok)
noncomputable def s9_G4x0 : List StP := [([w3,w1,w0,w17],[1,2,3,4,5,6,8,9,10,18,20]),([w2,w3,w1,w0,w18],[1,2,3,4,5,6,7,8,15,16,19,0]),([w84,w2,w3,w1,w0],[1,2,3,4,5,6,7,8,9,12,18,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G4x0_ok : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := by decide +kernel
noncomputable def s9_D4 : BTree StP := (BL s9_G4x0)
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LL s9_B s9_W s9_I3 s9_G4x0_ok)
noncomputable def s9_G5x0 : List StP := [([w2,w3,w1,w0],[1,2,3,4,5,6,7,17,18,19,21,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G5x0_ok : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := by decide +kernel
noncomputable def s9_D5 : BTree StP := (BL s9_G5x0)
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LL s9_B s9_W s9_I4 s9_G5x0_ok)
theorem s9_L : LowN true s9_R s9_T 6 := lowSearchT s9_B s9_I5 0 rfl
def s10_T : Nat := 0x2efe2efe2efe2efe
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := [(0x5555555555555555,3,[1,2,3]),(0xff00ff00ff00ff00,3,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_Y : ∀ q ∈ s10_Z, SliceN true s10_R s10_T q := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s10_B s6_B s6_L rfl,mkSlice (w := 8) s10_B s6_B s6_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s10_t : Tabs := (2,10,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RL (2,0)) (RL (7,15))) (RL (10,14))) (RN (RL (4,0)) (RL (13,15)))) (RN (RN (RN (RL (1,0)) (RL (11,15))) (RL (13,12))) (RN (RL (4,12)) (RL (6,14))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s10_D2 : BTree StP := BL []
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := levelEmpty
noncomputable def s10_G3x0 : List StP := [([w3,w24,w1,w0],[1,3,4,5,8]),([w2,w3,w85,w1],[1,2,5,6,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_G3x0_ok : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := by decide +kernel
noncomputable def s10_D3 : BTree StP := (BL s10_G3x0)
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_G3x0_ok)
noncomputable def s10_G4x0 : List StP := [([w2,w3,w1,w0],[1,2,3,4,6,7,9,10,11,12,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_G4x0_ok : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := by decide +kernel
noncomputable def s10_D4 : BTree StP := (BL s10_G4x0)
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_G4x0_ok)
theorem s10_L : LowN true s10_R s10_T 5 := lowSearchT s10_B s10_I4 0 rfl
def s11_T : Nat := 0xacacacacacacacac
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_Y : ∀ q ∈ s11_Z, SliceN true s11_R s11_T q := by
  intro q h; cases h
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s11_t : Tabs := (0,4,s11_C.map (mkCut true s11_Z),(RN (RN (RL (2,0)) (RL (3,1))) (RN (RL (2,6)) (RL (5,1)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s11_D1 : BTree StP := BL []
theorem s11_I1 : LevelNT true s11_T 1 s11_D1 := levelEmpty
noncomputable def s11_G2x0 : List StP := [([w2,w3,w1],[1,2,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G2x0_ok : K true s11_T s11_t 1 s11_D1 s11_G2x0 = true := by decide +kernel
noncomputable def s11_D2 : BTree StP := (BL s11_G2x0)
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := (LL s11_B s11_W s11_I1 s11_G2x0_ok)
theorem s11_L : LowN true s11_R s11_T 3 := lowSearchT s11_B s11_I2 0 rfl
def s12_T : Nat := 0xa8cca8cca8cca8cc
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_slice : SliceN true s12_R s12_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3]) := mkSlice (w := 4) s12_B s11_B s11_L rfl
theorem s12_L : LowN true s12_R s12_T 4 := lowProjected (k := 3) s12_B s12_slice (by decide)
def s13_T : Nat := 0xaac8aac8aac8aac8
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_slice : SliceN true s13_R s13_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3]) := mkSlice (w := 4) s13_B s11_B s11_L rfl
theorem s13_L : LowN true s13_R s13_T 4 := lowProjected (k := 3) s13_B s13_slice (by decide)
def s14_T : Nat := 0xaefeaefeaefeaefe
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_slice : SliceN true s14_R s14_T (0x5555555555555555,3,[1,2,3]) := mkSlice (w := 0) s14_B s6_B s6_L rfl
theorem s14_L : LowN true s14_R s14_T 4 := lowProjected (k := 3) s14_B s14_slice (by decide)
def s15_T : Nat := 0xeac8eac8eac8eac8
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_Y : ∀ q ∈ s15_Z, SliceN true s15_R s15_T q := by
  intro q h; cases h
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s15_t : Tabs := (0,6,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RL (3,1)) (RL (14,10))) (RL (6,2))) (RN (RN (RL (3,2)) (RL (14,12))) (RL (13,12)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s15_D2 : BTree StP := BL []
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := levelEmpty
noncomputable def s15_G3x0 : List StP := [([w2,w3,w1,w0],[1,2,3,4,5,6])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_G3x0_ok : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := by decide +kernel
noncomputable def s15_D3 : BTree StP := (BL s15_G3x0)
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LL s15_B s15_W s15_I2 s15_G3x0_ok)
theorem s15_L : LowN true s15_R s15_T 4 := lowSearchT s15_B s15_I3 0 rfl
def s16_T : Nat := 0x35fbafe035fbafe
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,0,16)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := [(0x3333333333333333,6,[0,3,2,4]),(0xff00ff00ff00ff,6,[1,0,2,4]),(0x5555555555555555,6,[2,4,1,3]),(0xff00ff00ff00ff00,6,[0,2,1,4]),(0xf0f0f0f0f0f0f0f,5,[0,4,1,3]),(0xcccccccccccccccc,4,[4,3,2,0]),(0xf0f0f0f0f0f0f0f0,4,[4,3,1,0]),(0xffff0000ffff,4,[0,2,1,3]),(0xffff0000ffff0000,4,[2,3,1,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_Y : ∀ q ∈ s16_Z, SliceN true s16_R s16_T q := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s16_B s1_B s1_L rfl,mkSlice (w := 0) s16_B s2_B s2_L rfl,mkSlice (w := 0) s16_B s7_B s7_L rfl,mkSlice (w := 8) s16_B s9_B s9_L rfl,mkSlice (w := 0) s16_B s10_B s10_L rfl,phaseSlice (w := 2) (flip := true) s12_B s12_L rfl,phaseSlice (w := 4) (flip := true) s13_B s13_L rfl,mkSlice (w := 0) s16_B s14_B s14_L rfl,phaseSlice (w := 16) (flip := true) s15_B s15_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(3,1,3)]))) (RN (RL (2,[(2,0,1)])) (RL (3,[(2,1,3)])))) (RN (RN (RL (4,[(1,0,1)])) (RL (2,[(3,1,2)]))) (RL (1,[(1,1,2)])))) (RN (RN (RN (RL (7,[])) (RL (1,[(1,0,3),(3,2,4)]))) (RL (1,[(0,2,3),(1,0,4)]))) (RN (RN (RL (2,[(0,0,1)])) (RL (3,[(1,1,2),(1,2,3)]))) (RL (3,[(1,0,1)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (1,[(3,1,3),(1,2,4)]))) (RL (0,[(2,0,3)]))) (RN (RN (RL (0,[(2,2,3)])) (RL (2,[(1,1,2),(3,3,4)]))) (RL (1,[(0,2,3),(1,0,2)])))) (RN (RN (RN (RL (0,[(1,0,3)])) (RL (1,[(2,2,3)]))) (RL (0,[(0,0,3)]))) (RN (RN (RL (1,[(1,0,1),(3,3,4)])) (RL (3,[(3,2,3)]))) (RL (3,[(3,1,3)])))))) (RN (RN (RN (RN (RN (RL (0,[])) (RL (1,[(1,0,1),(3,2,4)]))) (RL (3,[(3,0,3)]))) (RN (RN (RL (2,[(1,0,1)])) (RL (2,[(1,0,2),(3,3,4)]))) (RL (1,[(3,1,2)])))) (RN (RN (RN (RL (2,[(1,0,2)])) (RL (1,[(1,2,3)]))) (RL (3,[(1,0,2),(1,1,2)]))) (RN (RN (RL (0,[(3,0,2)])) (RL (3,[(1,2,3)]))) (RL (3,[(2,1,2),(1,0,4)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (1,[(1,0,2),(3,3,4)]))) (RL (0,[(0,1,3)]))) (RN (RN (RL (1,[(1,0,2)])) (RL (3,[(1,0,2)]))) (RL (1,[(0,2,3)])))) (RN (RN (RN (RL (2,[(2,1,2)])) (RL (2,[(3,0,2)]))) (RL (0,[(0,1,2),(0,3,4)]))) (RN (RN (RL (1,[(1,0,3),(3,1,4)])) (RL (3,[(0,1,3),(1,2,4)]))) (RL (0,[(2,0,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(2,2,3),(1,0,4)]))) (RN (RL (3,[(1,0,3)])) (RL (3,[(3,1,3),(2,0,4)])))) (RN (RN (RL (2,[(2,0,2)])) (RL (2,[(1,0,2),(0,3,4)]))) (RL (1,[(3,1,2),(2,3,4)])))) (RN (RN (RN (RL (2,[(3,0,1)])) (RL (1,[(3,0,3)]))) (RL (2,[(1,0,2),(1,1,2)]))) (RN (RN (RL (3,[(3,1,3),(1,0,4)])) (RL (3,[(2,1,2)]))) (RL (3,[(3,0,1)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (1,[(1,0,2),(3,1,4)]))) (RL (0,[(3,2,3),(2,0,4)]))) (RN (RN (RL (0,[(1,2,3)])) (RL (2,[(0,0,1),(1,2,4)]))) (RL (1,[(3,2,3),(1,0,2)])))) (RN (RN (RN (RL (0,[(3,2,3)])) (RL (1,[(3,2,3),(2,1,4)]))) (RL (0,[(3,1,2)]))) (RN (RN (RL (1,[(3,1,3)])) (RL (3,[(0,1,3),(1,0,4)]))) (RL (4,[(2,0,1)])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (1,[(3,1,2),(1,3,4)]))) (RL (0,[(1,0,2)]))) (RN (RN (RL (0,[(0,1,2)])) (RL (2,[(1,1,2),(0,3,4)]))) (RL (1,[(1,1,3)])))) (RN (RN (RN (RL (0,[(0,2,3)])) (RL (1,[(2,2,3),(1,1,4)]))) (RL (0,[(2,0,3),(1,2,4)]))) (RN (RN (RL (0,[(3,0,3)])) (RL (3,[(3,2,3),(1,0,4)]))) (RL (3,[(0,1,3)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (1,[(3,0,2)]))) (RL (0,[(3,2,3),(1,0,4)]))) (RN (RN (RL (1,[(3,2,3),(1,1,4)])) (RL (3,[(1,1,2)]))) (RL (1,[(3,2,3)])))) (RN (RN (RN (RL (2,[(1,1,2)])) (RL (2,[(0,1,2)]))) (RL (1,[(1,0,1)]))) (RN (RN (RL (1,[(1,0,3)])) (RL (3,[(1,1,3)]))) (RL (0,[(2,0,3),(2,2,4)]))))))))
def s16_t : Tabs := (98,59,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RN (RN (RL (20,28)) (RL (15,31))) (RN (RL (12,8)) (RL (9,29)))) (RN (RN (RL (19,27)) (RL (3,0))) (RN (RL (13,29)) (RL (13,0))))) (RN (RN (RN (RL (2,10)) (RL (19,21))) (RN (RL (25,29)) (RL (3,10)))) (RN (RN (RL (7,23)) (RL (11,26))) (RL (5,21))))) (RN (RN (RN (RN (RL (19,23)) (RL (5,0))) (RN (RL (24,26)) (RL (24,0)))) (RN (RN (RL (4,0)) (RL (7,21))) (RN (RL (6,14)) (RL (18,27))))) (RN (RN (RN (RL (20,21)) (RL (24,8))) (RN (RL (20,0)) (RL (4,29)))) (RN (RN (RL (24,28)) (RL (6,23))) (RL (17,0)))))) (RN (RN (RN (RN (RN (RL (25,27)) (RL (12,30))) (RN (RL (22,23)) (RL (18,26)))) (RN (RN (RL (12,28)) (RL (6,0))) (RN (RL (24,10)) (RL (16,21))))) (RN (RN (RN (RL (11,10)) (RL (3,23))) (RN (RL (12,10)) (RL (4,23)))) (RN (RN (RL (16,0)) (RL (11,31))) (RL (15,27))))) (RN (RN (RN (RN (RL (11,27)) (RL (9,8))) (RN (RL (15,14)) (RL (1,21)))) (RN (RN (RL (12,14)) (RL (9,27))) (RL (13,28)))) (RN (RN (RN (RL (2,0)) (RL (17,21))) (RN (RL (22,21)) (RL (11,29)))) (RN (RN (RL (1,0)) (RL (9,10))) (RL (25,28))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s16_D3 : BTree StP := BL []
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := levelEmpty
noncomputable def s16_G4x0 : List StP := [([0xe0eeeee0e0eeeee,w2,w12,w0,w4],[2,4,11,14,22,37,53,59]),([w2,0xe0e0eeeee0e0eeee,w12,w0,w4],[2,5,8,9,11,14,22,37,56]),([w84,w2,w162,w0,w4],[1,2,5,9,11,14,21,22,49]),([0x5f5f50505f5f5050,w42,w3,w0,w4],[2,5,8,9,10,11,21,38]),([w163,w2,w1,0xfc00cc00fc00cc00,w4],[2,4,6,8,11,14,27,37,106])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G4x0_ok : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := by decide +kernel
noncomputable def s16_D4 : BTree StP := (BL s16_G4x0)
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (LL s16_B s16_W s16_I3 s16_G4x0_ok)
noncomputable def s16_G5x0 : List StP := [([w87,w3,w1,w0,w4,w35],[1,2,3,4,5,7,9,10,11,12,13,16,28,35,61]),([w28,w115,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,10,11,13,19,21,31,32,60]),([w87,w2,w3,w1,w116,w4],[1,3,4,5,6,8,9,10,11,12,16,22,35,61,63,79]),([w117,w87,w2,w3,w1,w4],[1,2,3,4,5,6,9,10,12,15,16,57,63]),([w13,w7,w75,w3,w0,w4],[1,2,3,6,7,8,9,10,12,13,14,15]),([w137,w112,w2,w3,w1,w4],[1,2,3,4,5,6,7,10,12]),([0xf0ff0f00f0ff0f0,w2,w3,w0,w4],[1,2,3,5,7,8,9,17,20,23,30]),([w42,w3,w32,w1,w0,w4],[1,3,5,6,7,8,10,11,13]),([w42,w3,0xefefeeeeefefeeee,w1,w0,w4],[1,2,3,6,7,8,9,10,11,13,24]),([0x2323222223232222,w42,w3,w1,w0,w4],[1,2,6,7,8,11,12,13,18,21,25,41,83,85])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G5x0_ok : K true s16_T s16_t 4 s16_D4 s16_G5x0 = true := by decide +kernel
noncomputable def s16_G5x1 : List StP := [([w42,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,11,12,13,21]),([w112,w50,w2,w3,w0,w4],[1,2,4,5,6,7,10,12,15,16]),([w2,w3,w1,0xfcfca8a8fcfca8a8,w0,w4],[1,2,3,4,5,8,9,14,16,17,18,60]),([w7,w2,w3,w113,w0,w4],[1,2,3,4,5,6,7,10,11,12,19]),([w114,w28,w2,w3,w1,w0],[1,2,3,4,5,6,7,10,15,16,19,25]),([w2,w3,w1,w116,w59,w4],[1,3,4,5,6,7,8,11,14,61,79]),([w114,w2,w3,w1,w116,w4],[1,3,4,5,6,7,8,11,12,14,22,52,61,63,79]),([w117,w2,w3,w1,w59,w4],[1,2,3,4,5,6,7,12,14,17,26,61]),([w114,w117,w2,w3,w1,w4],[1,2,3,4,5,6,7,12,14,17,49,63]),([w2,w3,w1,0xfefeaaaafefeaaaa,w0,w4],[1,2,3,4,5,6,8,9,11,14]),([w2,0xaaaafefeaaaafefe,w3,w1,w0,w4],[1,2,3,7,9,14,15,19,33]),([w2,0xababaaaaababaaaa,w3,w1,w0,w4],[1,2,3,6,8,9,10,11,13]),([0xababaaaaababaaaa,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,12,13,17]),([w2,w3,w96,w1,w136,w4],[1,2,3,5,6,7,11,13,14,61,98]),([w2,0xafafaeaeafafaeae,w3,w1,w0,w4],[1,2,3,7,9,10,11,12,13]),([w2,0xbbbbbababbbbbaba,w3,w1,w0,w4],[2,3,4,5,6,8,9,10,11,14,15,62])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G5x1_ok : K true s16_T s16_t 4 s16_D4 s16_G5x1 = true := by decide +kernel
noncomputable def s16_G5x2 : List StP := [([w2,w24,w1,w59,w0,w4],[1,2,4,5,6,7,8,11,14,19,24,26,37]),([w2,w24,w1,w110,w0,w4],[1,4,5,6,7,8,10,11,12,24]),([w42,w3,w24,w1,w0,w4],[1,2,3,6,7,8,9,10,11,13,24,62]),([w42,w3,w1,w0,w4,w35],[1,2,3,4,5,6,7,8,9,10,11,28]),([w135,w50,w3,w0,w4,w35],[1,2,4,5,6,8,9,10,11,13,15,18]),([w2,w3,w1,w59,w0,w35],[1,2,3,4,5,6,7,8,9,10,14,17,24,26,28]),([w135,w7,w2,w3,w0,w4],[1,2,3,4,5,6,7,8,9,10,12,20,21]),([0xa8a8fcfca8a8fcfc,w2,w3,w1,w0,w4],[1,3,5,6,12,13,14,15,16,19]),([0x5555545455555454,w2,w3,w1,w0,w4],[1,2,3,4,5,6,9,10,12,15]),([0x5151505051515050,w2,w3,w1,w0,w4],[1,2,3,4,5,7,9,10,12,15]),([0x4545444445454444,w2,w3,w1,w0,w4],[1,2,3,4,5,6,9,10,11,14,15,19,62])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G5x2_ok : K true s16_T s16_t 4 s16_D4 s16_G5x2 = true := by decide +kernel
noncomputable def s16_G5x3 : List StP := [([w13,w2,w12,w0,w4,w15],[2,3,4,5,7,9,10,11,12,16,71,101,113]),([w13,w2,w3,w139,w0,w4],[1,2,3,4,5,6,7,15,23,33])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G5x3_ok : K true s16_T s16_t 4 s16_D4 s16_G5x3 = true := by decide +kernel
noncomputable def s16_G5x4 : List StP := [([w164,w2,w1,w12,w0,w4],[1,2,4,5,6,7,8,10,11,12,14,37,48,60,88]),([w86,w3,w1,w46,w0,w4],[1,2,3,4,5,7,11,16,19,20,21,25,31,32,60]),([w50,w168,w3,w1,w0,w4],[1,2,3,4,5,6,7,10,11,12,13,28,35,61]),([w13,0x5f5f50505f5f5050,w2,w3,w0,w4],[2,3,5,6,7,8,9,10,11,13,15,60,0]),([w2,w3,0xcfcf8a8acfcf8a8a,w1,w0,w4],[1,2,3,7,8,9,10,13,17,18]),([w2,w1,0xfcfcececfcfcecec,w0,w4,w35],[1,2,3,4,5,6,7,8,9,11,14,28]),([0x7575303075753030,w2,w3,w1,w0,w4],[1,3,4,5,6,7,8,15,19,29]),([w86,w2,w1,w12,w0,w4],[2,3,4,6,9,11,12,13,16,19,26,27,31,60,62,90,101]),([w2,w19,w12,w0,w4,w15],[1,2,5,6,7,11,12,13,14,16,21,73,112]),([0x5555101055551010,w2,w3,w1,w0,w4],[1,2,3,4,5,7,9,10,15,19]),([w2,w3,0xefefaaaaefefaaaa,w1,w0,w4],[2,3,4,6,8,9,10,11,27]),([w13,0x3f3f30303f3f3030,w2,w3,w0,w4],[2,3,5,6,7,8,9,10,13,15,40,60]),([w137,w86,w2,w3,w1,w4],[1,2,3,4,5,6,9,10,15,16,19,25,55,67]),([w163,w2,w3,w1,w0,w4],[1,2,3,4,6,8,9,10,11,14,15,16,41,60,62]),([w2,w1,0xfc00cc00fc00cc00,w60,w4],[2,3,4,6,7,8,9,11,13,14,16,27,61,100,106,0]),([0x4444545444445454,w2,w3,w1,w0,w4],[1,2,3,4,5,6,9,10,11,12,13,14,15,62])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G5x4_ok : K true s16_T s16_t 4 s16_D4 s16_G5x4 = true := by decide +kernel
noncomputable def s16_G5x5 : List StP := [([w2,w3,w24,w162,w0,w4],[1,2,3,6,7,9,14,17,22,24,46]),([w2,w3,w162,w0,w4],[1,2,3,5,6,7,9,14,17,22,46,63,103,0]),([0xe0eeeee0e0eeeee,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,10,11,60,62,0]),([w2,w3,0xeeee0e0eeeee0e0e,w1,w0,w4],[1,2,4,5,6,9,10,11,12,20,21]),([w111,w2,w3,w19,w0,w4],[1,2,3,4,5,6,7,10,11,14,21,67]),([w23,w2,w3,w1,w0,0xffff5050ffff5050],[1,2,3,4,5,6,7,8,11,12,14,15]),([w2,0xafaf8c8cafaf8c8c,w3,w1,w0,w4],[1,2,3,4,5,6,10,11,12,16]),([w2,w1,w60,w0,w4,w35],[1,2,3,4,5,6,7,8,9,11,14,45]),([w87,w2,w3,w19,w0,w4],[1,2,3,4,6,9,10,11,12,14,16,21,58,67,123]),([w117,w2,w3,w19,w12,w4],[1,2,3,4,5,6,7,10,11,12,14,16,21,105]),([w112,w2,w3,w1,w136,w4],[1,2,3,4,5,6,7,8,11,29,61,98]),([w163,w2,w1,w60,w0,w4],[1,2,3,4,6,8,9,14,16,17,41,60,68,71,0]),([0xfc00cc00fc00cc,w2,w1,w60,w4],[2,3,7,8,9,11,12,13,14,16,27,61,100]),([w138,w2,w3,w19,w0,w4],[1,2,3,4,5,6,7,8,9,10,11,15,19,31,60]),([w66,w2,w3,w19,w0,w4],[1,2,3,4,5,6,7,8,10,11,15,44,60])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G5x5_ok : K true s16_T s16_t 4 s16_D4 s16_G5x5 = true := by decide +kernel
noncomputable def s16_G5x6 : List StP := [([w2,w24,w19,w12,w0,w4],[1,2,4,5,6,7,10,11,14,21,22,24,37,0]),([w13,w2,w24,w12,w0,w4],[1,2,6,7,9,10,11,14,22,37,38,70,0]),([w2,w3,w19,0xfefefefefefefefe,w0,w4],[1,3,4,5,6,7,8,10,11,14,15,16,17,21]),([w2,w3,w24,0xf0f01010f0f01010,w0,w4],[1,2,3,4,6,7,8,9,14,17,24]),([w2,w3,0xeeeee0e0eeeee0e0,w1,w0,w4],[1,2,3,8,9,14,16,17,20,25]),([w2,w3,0xe0e0eeeee0e0eeee,w1,w0,w4],[1,2,3,5,6,7,8,11,13,14,18,24,63,64,0]),([w13,w111,w2,w3,w0,w4],[1,2,3,5,6,7,10,14,21,32,38]),([w13,w2,w3,w167,w0,w4],[1,2,3,5,6,10,11,13,14,16,17,21,25,70]),([w13,w50,w3,w0,w4,w35],[1,2,4,5,8,9,10,11,15,18,84]),([w13,w50,w42,w3,w0,w4],[1,2,4,7,9,10,12,13,64,0]),([w13,w87,w2,w3,w0,w4],[1,2,3,4,6,9,10,11,12,13,15,16,70]),([w2,w3,w19,w116,w12,w4],[1,3,4,6,7,8,9,10,12,14,16,17,40,79]),([w13,w2,w115,w3,w0,w4],[2,3,4,5,6,7,8,9,10,11,13,23,32,103]),([w13,w7,w42,w3,w0,w4],[1,2,4,6,7,8,9,10,12,13,21,97]),([w13,w138,w2,w3,w0,w4],[1,2,3,4,7,9,10,12,13,15]),([w13,w66,w2,w3,w0,w4],[1,2,3,4,5,6,7,10,13,15]),([w13,w2,0xaaaafafaaaaafafa,w3,w0,w4],[2,3,4,5,6,8,9,13,15,23]),([w75,w3,w32,w1,w0,w4],[1,2,5,6,7,8,10,11,13,15,23,63,97])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G5x6_ok : K true s16_T s16_t 4 s16_D4 s16_G5x6 = true := by decide +kernel
noncomputable def s16_G5x7 : List StP := [([w2,w3,w1,w165,w0,w15],[1,2,3,5,6,8,10,11,14,16,18,19,51]),([w2,w3,w1,0xfafac8c8fafac8c8,w0,w4],[1,2,3,5,8,11,14,16,20,33]),([w2,0xc8c8fafac8c8fafa,w3,w1,w0,w4],[1,3,7,8,9,12,14,15,20,33]),([w166,w23,w2,w3,w1,w0],[1,2,3,4,5,7,8,10,12,13,15,20]),([w2,0xafaf0000afaf0000,w3,w1,w0,w15],[1,2,3,4,6,7,8,9,10,11,14,16,26,109]),([0x7373505073735050,w2,w3,w1,w0,w4],[1,3,4,5,6,7,8,10,12,21]),([w23,w86,w2,w1,w0,w4],[1,2,3,4,6,8,9,13,15,16,19,26,54,62]),([w86,w2,w3,w1,w136,w4],[1,2,3,4,6,9,14,15,16,19,29,31,67]),([w2,w1,w110,w0,w4,w15],[1,3,4,5,6,7,8,10,12,13,16]),([w42,w3,w1,w0,w4,w15],[1,2,3,4,5,6,8,10,11,16,18,43,83,85]),([w137,w2,w3,w96,w1,w4],[1,2,3,5,6,7,11,12,13,22,51,61])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G5x7_ok : K true s16_T s16_t 4 s16_D4 s16_G5x7 = true := by decide +kernel
noncomputable def s16_D5 : BTree StP := (BN (BN (BN (BN (BL s16_G5x0) (BN (BL s16_G5x1) (BL s16_G5x2))) (BL s16_G5x3)) (BL s16_G5x4)) (BN (BL s16_G5x5) (BN (BL s16_G5x6) (BL s16_G5x7))))
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := (LN (LN (LN (LN (LL s16_B s16_W s16_I4 s16_G5x0_ok) (LN (LL s16_B s16_W s16_I4 s16_G5x1_ok) (LL s16_B s16_W s16_I4 s16_G5x2_ok))) (LL s16_B s16_W s16_I4 s16_G5x3_ok)) (LL s16_B s16_W s16_I4 s16_G5x4_ok)) (LN (LL s16_B s16_W s16_I4 s16_G5x5_ok) (LN (LL s16_B s16_W s16_I4 s16_G5x6_ok) (LL s16_B s16_W s16_I4 s16_G5x7_ok))))
noncomputable def s16_G6x0 : List StP := [([w2,w24,w1,w12,w0,w4],[1,2,3,5,6,7,9,11,12,14,22,24,25,48,60,61,62,64,70,82,88,102,107,0]),([w2,w3,0xe0e0e0e0e0e0e0e0,w24,w1,w0,w4],[1,2,3,6,8,10,11,13,15,16,18,24,27,60,61,62,63,64]),([w2,w3,w1,0xfefefefefefefefe,w0,w4],[1,2,3,5,6,7,8,9,11,12,14,16,21,33,61,63,65,66,67,68,70,86,95,0]),([0xe0e0e0e0e0e0e0e,w2,w3,w24,w1,w0,w4],[1,2,3,4,5,6,7,10,11,12,18,24,60,61,62,64]),([0xe0e0e0e0e0e0e0e,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,9,10,11,12,14,15,61,62,63,64,65,66,67,68,122,126,138]),([w111,w2,w3,w1,w46,w0,w4],[1,2,3,4,5,6,7,8,10,14,20,21,32,61,62,63,77]),([w111,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,14,19,21,60,61,62,63,64,65,66,67,68,77,95,0]),([w2,w3,w167,w1,w0,w4],[1,2,3,4,5,9,10,12,18,21,29,36,60,61,62,64,65,66,67,68,70,86,0]),([w50,w3,w1,w0,w4,w35],[1,2,3,4,5,6,7,8,10,11,12,13,16,18,21,25,28,35,63,64,68,76,93,0]),([w28,w3,w1,w0,w4,w35],[1,3,4,5,7,8,11,12,15,16,18,19,20,28,29,31,62,64,68,76,93]),([w2,w3,w1,w12,w0,w4,w35],[1,2,3,4,5,6,7,9,10,11,12,18,22,25,28,60,61,62,63,64,67,70,93,111,0]),([w7,w2,w3,w1,w0,w4,w35],[1,2,3,4,5,6,7,8,9,10,11,12,18,25,28,42,60,67,77,0]),([w28,w2,w3,w1,w12,w0,w4],[1,2,3,4,5,7,10,11,12,16,20,22,25,31,60,61,62,63,68,89,94,0]),([w7,w28,w2,w3,w1,w0,w4],[1,2,3,4,5,7,10,11,12,16,19,20,25,31,42,60,64,68,0]),([w87,w2,w3,w1,w12,w0,w4],[1,2,3,4,6,9,10,12,14,16,21,22,60,61,62,63,64,0]),([w87,w2,w3,w1,w0,w4],[1,2,3,4,5,6,9,10,11,12,14,16,21,35,36,60,61,62,63,64,65,66,67,68,70,86,129,0]),([w2,w3,w1,w116,w12,w4],[1,3,4,5,6,7,8,9,10,11,12,14,16,22,61,63,66,79,82,141,0]),([w117,w2,w3,w1,w12,w4],[1,2,3,5,6,7,9,12,13,14,15,16,22,61,63,65,82,105,142,0]),([w2,w115,w3,w1,w0,w4],[1,2,3,5,6,7,8,9,11,14,21,32,33,60,61,62,64,65,66,67,68,77,118,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G6x0_ok : K true s16_T s16_t 5 s16_D5 s16_G6x0 = true := by decide +kernel
noncomputable def s16_G6x1 : List StP := [([w2,w3,w1,w136,w4,w15],[1,2,3,4,5,6,7,8,9,11,13,14,15,16,19,26,61,66,67,91,98,143,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G6x1_ok : K true s16_T s16_t 5 s16_D5 s16_G6x1 = true := by decide +kernel
noncomputable def s16_G6x2 : List StP := [([w23,w2,w97,w3,w1,w0,w4],[1,2,3,4,7,8,12,13,14,15,20,27,34,40,60,61,63])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G6x2_ok : K true s16_T s16_t 5 s16_D5 s16_G6x2 = true := by decide +kernel
noncomputable def s16_G6x3 : List StP := [([w2,w3,w1,w165,w0,w4],[1,2,3,4,5,6,7,8,9,12,14,17,39,60,61,62,63,64,65,66,68,84,0]),([w2,w3,w1,w0,w4,0xfffffafafffffafa],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,20,61,62,63,65,66,67,78]),([w166,w2,w3,w1,w46,w0,w4],[2,3,4,7,8,12,14,15,20,27,32,50,60,63,64,68,121]),([w2,w3,w1,w0,w4,0xffff5050ffff5050],[1,2,3,4,5,6,7,8,9,10,11,12,15,60,61,62,63,64,65,66,67,78,127,0]),([w2,0xafaf0000afaf0000,w3,w1,w0,w4],[1,2,3,4,5,7,8,9,10,12,16,17,20,28,60,61,62,63,64,65,66,68,69,109,0]),([w2,w3,0xf0f0a0a0f0f0a0a0,w1,w0,w4,w35],[1,2,3,4,5,6,7,8,9,11,12,13,14,28,60,63,64,67,68,72,76,0]),([w135,w2,w3,w1,w0,w4,w35],[1,2,3,4,5,7,8,9,10,11,12,13,20,28,60,63,64,67,0]),([w28,w2,w3,w1,w113,w0,w4],[1,2,3,4,5,7,10,12,13,15,16,19,20,31,60,63,68]),([w2,w3,w1,w113,w0,w4],[1,2,3,4,5,6,7,8,9,10,12,13,15,60,61,62,63,64,65,66,68,78,128,0]),([w2,w3,w1,w59,w12,w0,w4],[1,3,4,5,6,8,11,12,14,16,18,22,60,61,62,63,67,0]),([w114,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,9,11,12,14,15,23,39,60,61,62,63,64,65,66,67,80,130,0]),([0x303000003030000,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,12,13,14,15,17,61,63,64,65,66,68,73,0]),([w2,w3,w96,w1,w0,w4,w15],[1,2,3,4,8,9,11,13,14,16,18,26,60,61,62,63,0]),([w112,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,9,10,11,12,13,17,60,61,62,63,64,65,66,67,73,132,0]),([w2,w3,w1,0xfafaaaaafafaaaaa,w0,w4],[1,2,3,5,6,7,8,9,12,14,17,18,33,60,61,62,63,64,65,66,68,84,153]),([w66,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,13,15,60,61,62,63,64,65,66,67,81,0]),([w2,0xaaaafafaaaaafafa,w3,w1,w0,w4],[1,2,3,5,6,8,9,12,14,15,20,33,60,61,62,63,64,65,66,67,125,135,0]),([w2,w42,w3,w1,w0,w4],[1,2,3,4,5,6,8,9,10,12,13,17,60,61,62,63,64,65,66,68,69,76,83,85,99,0]),([w42,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,11,12,13,17,63,68,69,76,83,85,99,0]),([w2,w3,w32,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,13,17,19,60,61,62,63,64,65,66,68,73,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G6x3_ok : K true s16_T s16_t 5 s16_D5 s16_G6x3 = true := by decide +kernel
noncomputable def s16_G6x4 : List StP := [([w2,w3,w1,w165,w46,w0,w4],[1,2,3,4,5,6,7,8,11,12,14,20,32,60,63,64,67]),([w166,w2,w3,w1,w0,w4],[1,2,3,4,7,8,9,11,12,14,15,20,23,27,39,60,61,62,63,64,65,66,67,92,121,0]),([0x505000005050000,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,12,13,14,15,17,19,50,61,62,63,65,66,68,69,0]),([w135,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,11,12,13,17,20,35,60,61,62,63,64,65,66,67,69,0]),([w28,0xa0a0f0f0a0a0f0f0,w2,w3,w1,w0,w4],[1,3,4,5,12,13,14,15,16,19,20,27,31,60,63,68,76]),([w2,w3,w1,w59,w0,w4],[1,2,3,4,5,6,7,8,9,12,14,17,26,39,60,61,62,63,64,65,66,68,71,0]),([w2,w3,w1,w0,w4,0xfffffcfcfffffcfc],[1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,18,61,63,64,65,66,67,81,0]),([w114,w2,w3,w1,w12,w0,w4],[1,2,3,4,5,7,12,14,15,16,20,22,60,61,62,63,68,0]),([w2,w3,w1,w110,w0,w4],[1,3,4,5,6,7,8,9,10,12,13,15,40,60,61,62,63,64,65,66,68,81,0]),([w138,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,12,13,15,16,60,61,62,63,64,65,66,67,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G6x4_ok : K true s16_T s16_t 5 s16_D5 s16_G6x4 = true := by decide +kernel
noncomputable def s16_G6x5 : List StP := [([w51,w23,w2,w3,w1,w0,w4],[1,2,3,4,7,8,11,12,13,14,15,20,27,38,44,81])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G6x5_ok : K true s16_T s16_t 5 s16_D5 s16_G6x5 = true := by decide +kernel
noncomputable def s16_G6x6 : List StP := [([w2,w3,0xeeee0000eeee0000,w24,w1,w0,w4],[1,2,3,4,5,6,8,9,10,11,16,18,24,61,62,64,67]),([w2,w3,0xeeee0000eeee0000,w1,w0,w4],[1,2,3,4,5,8,9,10,12,14,17,18,36,60,61,62,63,64,65,66,68,139]),([w2,w3,w1,w0,w4,0xffffeeeeffffeeee],[1,2,3,4,5,6,7,8,9,10,16,17,19,29,60,61,63,65,66,67,72,75,87]),([w164,w2,w3,w24,w1,w0,w4],[1,2,3,4,5,6,7,10,11,18,19,24,61,62,64,68,0]),([w164,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,14,17,19,34,60,61,62,63,64,65,66,67,88,96,140,0]),([0x1111000011110000,w2,w3,w1,w0,w4],[1,2,3,4,5,7,8,9,10,11,12,15,18,19,29,36,60,61,63,65,66,68,72,74]),([0x3333222233332222,w2,w3,w1,w0,w4,w35],[1,2,3,4,5,6,7,8,9,11,15,18,25,28,61,62,67,74]),([0x3333222233332222,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,12,15,17,29,60,61,62,63,64,65,66,67,72,74]),([w28,w2,w3,0xddddccccddddcccc,w1,w0,w4],[1,2,3,4,5,6,11,15,16,18,19,25,31,61,62,68,75,89,94]),([w2,w3,0xddddccccddddcccc,w1,w0,w4],[1,2,3,4,5,9,17,18,19,29,36,60,61,62,63,64,65,66,68,75,87]),([w86,w2,w3,w1,w0,w4],[1,2,3,4,5,6,9,10,11,15,16,19,29,31,36,60,61,62,63,64,65,66,67,75,87,90,0]),([w23,w2,w1,w0,w4,w15],[1,2,4,5,7,8,9,11,12,13,19,21,26,34,36,61,62,67,68,90,0]),([w2,w3,w19,w1,w0,w4,w15],[1,2,3,4,5,6,8,11,13,14,16,18,26,30,60,61,62,67,73,114,119,0]),([w13,w2,w3,w1,w0,w4,w15],[1,2,3,4,5,8,9,10,11,13,16,18,38,43,60,61,62,63,71,75,115,120,0]),([w2,w168,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,12,17,28,29,60,61,62,63,64,65,66,68,72,74,151,0]),([w23,w2,w3,w1,w0,w4,w29],[1,2,3,4,5,6,7,8,10,11,12,13,15,30,34,80]),([w2,w3,w19,w0,w4,w29],[1,2,3,4,5,6,7,8,9,10,11,15,17,30,60,63,67,68,0]),([w13,w2,w3,w0,w4,w29],[1,2,3,5,6,7,8,9,10,11,13,15,17,23,30,60,62,63,0]),([w51,w13,w2,w3,w0,w4],[1,2,3,4,7,8,9,10,11,12,15,17,20,23,27,46,60,63,68,0]),([w13,w75,w3,w1,w0,w4],[1,2,5,6,7,8,9,10,11,12,13,14,15,17,23,63,68,69,97,137,157,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G6x6_ok : K true s16_T s16_t 5 s16_D5 s16_G6x6 = true := by decide +kernel
noncomputable def s16_G6x7 : List StP := [([w23,w2,w24,w1,w0,w4],[1,2,4,5,6,7,8,9,10,11,12,13,18,21,24,34,61,62,64,67,74,88,0]),([w2,w3,w24,w1,w0,w4,w29],[1,2,3,4,5,6,7,8,10,11,13,15,18,24,30,61,62,63,0]),([w51,w2,w3,w24,w1,w0,w4],[1,2,3,4,7,8,10,11,14,15,18,20,23,24,27,60,61,62,0]),([w13,w2,w3,w24,w1,w0,w4],[1,2,3,4,6,7,8,9,10,11,13,18,23,24,60,61,62,63,64,0]),([w2,w3,w19,w1,w0,w4,w35],[1,2,3,4,5,6,7,8,9,11,12,13,14,30,45,60,64,67,68,69,72,76,0]),([w13,w2,w3,w1,w0,w4,w35],[1,2,3,4,5,6,7,8,9,10,11,12,13,28,38,60,63,64,84,0]),([w28,w2,w3,w1,w0,w4,w29],[1,3,4,5,7,8,10,11,13,15,16,19,20,30,47,92]),([w51,w28,w2,w3,w1,w0,w4],[1,3,4,7,11,12,13,14,15,16,19,20,27,31,38,78]),([w2,w3,w67,w1,w0,w4],[1,2,3,4,5,8,9,10,12,17,18,29,36,60,61,62,64,65,66,68,0]),([w86,w2,w3,w1,w0,w4,w15],[1,2,3,4,5,6,9,11,15,16,19,25,26,61,62,64,67,104,0]),([w23,w2,w168,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,11,15,25,34,61,62,64,68,96]),([w138,w2,w3,w1,w0,w4,w29],[1,2,3,4,5,6,7,8,9,10,12,13,15,30,63,64,0]),([w66,w2,w3,w1,w0,w4,w29],[1,2,3,4,5,6,7,8,10,13,15,30,61,62,63,0]),([w2,w3,w139,w1,w0,w4],[1,2,3,5,9,12,13,15,18,36,39,60,61,62,64,65,66,67,80,0]),([w2,w3,w1,w0,w4,w29],[1,2,3,4,5,6,7,8,9,10,11,12,13,15,30,60,61,62,63,64,65,66,78]),([w13,w2,w42,w3,w1,w0,w4],[1,2,3,4,6,8,9,10,11,12,13,23,60,63,64,69,0]),([w13,w2,w3,w32,w1,w0,w4],[1,2,3,4,6,7,8,9,10,11,13,23,60,61,62,63,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G6x7_ok : K true s16_T s16_t 5 s16_D5 s16_G6x7 = true := by decide +kernel
noncomputable def s16_G6x8 : List StP := [([w2,w3,w24,w19,w1,w0,w4],[1,2,3,4,5,6,7,8,10,11,14,18,24,30,60,61,62,0]),([w2,w3,w19,w46,w0,w4],[1,2,3,4,5,6,7,8,9,10,11,14,15,17,20,21,60,63,64,67,92,0]),([w13,w2,w3,w46,w0,w4],[1,2,3,4,5,6,7,8,9,10,11,13,17,20,21,23,32,60,63,64,67,0]),([w13,w50,w2,w3,w0,w4],[1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,17,21,60,63,64,67,69,0]),([w2,w3,w19,w12,w0,w4],[1,2,3,4,5,6,9,10,11,12,14,15,16,17,18,60,62,63,67,70,71,80,102,112,0]),([w13,w2,w3,w12,w0,w4],[1,2,3,4,5,6,9,10,11,12,13,16,17,18,23,37,60,62,63,67,70,73,102,113,0]),([w13,w7,w2,w3,w0,w4],[1,2,3,4,5,6,7,8,9,10,11,12,13,15,17,60,62,63,67,77,118,0]),([w13,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,11,12,13,17,23,60,61,62,63,64,65,66,69,0]),([w13,w42,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,11,12,13,17,23,63,64,68,69,83,85,99,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G6x8_ok : K true s16_T s16_t 5 s16_D5 s16_G6x8 = true := by decide +kernel
noncomputable def s16_G6x9 : List StP := [([w2,w3,w1,w46,w0,w4,w15],[1,2,3,4,5,6,7,8,10,11,13,19,20,21,26,32,60,61,63,64,67,108,116,0]),([w23,w2,w3,w1,w46,w0,w4],[1,2,3,4,5,6,7,8,10,11,12,13,20,21,32,34,61,63,68,0]),([w50,w2,w3,w1,w0,w4,w15],[1,2,3,4,5,6,7,8,10,11,13,16,21,26,35,60,61,62,67,75,110,117,0]),([w23,w50,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,10,11,12,13,16,21,34,35,60,61,64,68,74,0]),([w23,w2,w3,w1,w0,w4,w35],[1,2,3,4,5,6,7,8,9,11,15,18,25,44,45,61,62,96]),([w28,w2,w3,w1,w0,w4,w15],[1,2,3,4,5,7,8,11,15,16,19,20,25,43,47,89,94,104]),([w2,w1,w12,w0,w4,w15],[2,3,4,7,9,10,11,12,13,16,19,20,22,26,27,60,61,62,68,82,90,91,101,148,0]),([w2,w3,w1,w0,w4,0xffff3030ffff3030],[1,2,3,4,5,6,7,8,9,10,11,15,29,60,61,62,64,65,66,67,0]),([w112,w2,w3,w1,w0,w4,w15],[1,2,3,4,5,6,7,10,11,12,13,16,26,60,61,62,0]),([w137,w2,w3,w1,w4,w15],[1,2,3,4,5,6,7,9,10,11,12,13,16,19,26,61,65,67,91,124,144,0]),([w23,w2,w3,w1,w110,w0,w4],[1,3,4,5,6,7,8,10,12,13,15,34,60,61,0]),([w2,w3,w1,w60,w0,w4],[1,2,3,5,6,9,13,16,17,18,39,60,61,62,64,65,66,68,71,0]),([w2,w1,w60,w0,w4],[2,3,7,8,9,12,14,16,17,20,27,33,60,61,68,71,100,145,154,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G6x9_ok : K true s16_T s16_t 5 s16_D5 s16_G6x9 = true := by decide +kernel
noncomputable def s16_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL (s16_G6x0 ++ s16_G6x1)) (BL [])) (BL s16_G6x2)) (BN (BL s16_G6x3) (BL s16_G6x4))) (BL s16_G6x5)) (BL s16_G6x6)) (BN (BL s16_G6x7) (BN (BL s16_G6x8) (BL s16_G6x9))))
theorem s16_I6 : LevelNT true s16_T 6 s16_D6 := (LN (LN (LN (LN (LN (LN (LA (LL s16_B s16_W s16_I5 s16_G6x0_ok) (LL s16_B s16_W s16_I5 s16_G6x1_ok)) levelEmpty) (LL s16_B s16_W s16_I5 s16_G6x2_ok)) (LN (LL s16_B s16_W s16_I5 s16_G6x3_ok) (LL s16_B s16_W s16_I5 s16_G6x4_ok))) (LL s16_B s16_W s16_I5 s16_G6x5_ok)) (LL s16_B s16_W s16_I5 s16_G6x6_ok)) (LN (LL s16_B s16_W s16_I5 s16_G6x7_ok) (LN (LL s16_B s16_W s16_I5 s16_G6x8_ok) (LL s16_B s16_W s16_I5 s16_G6x9_ok))))
noncomputable def s16_G7x0 : List StP := [([w2,w3,w24,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,14,17,18,24,60,61,62,64,65,66,107,146,0]),([w2,w3,w1,w46,w0,w4],[1,2,3,5,6,7,8,9,11,12,14,20,21,32,33,60,62,63,64,65,66,95,108,116,0]),([w50,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,11,12,13,16,21,35,60,62,64,65,66,86,110,117,0]),([w2,w3,w1,w0,w4,w35],[1,2,3,4,5,6,7,8,9,10,12,17,18,28,29,60,62,64,65,66,67,72,93,111,0]),([w28,w2,w3,w1,w0,w4],[1,2,3,4,5,7,8,9,10,11,12,15,16,19,20,29,31,60,62,64,65,66,68,87,89,94,0]),([w2,w3,w1,w12,w0,w4],[1,2,3,5,6,9,11,12,14,16,18,22,33,60,61,62,63,64,65,66,70,82,147,0]),([w7,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,11,12,13,42,60,62,64,65,66,77,131,149,0]),([w2,w3,w1,w0,w4,w15],[1,2,3,4,5,6,8,9,10,13,16,17,18,19,26,60,61,62,64,65,66,67,75,91,150,0]),([w23,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,12,13,15,17,34,60,61,62,64,65,66,68,74,133,152,0]),([w2,w3,w19,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,11,12,14,17,30,60,62,64,65,66,68,71,84,114,119,0]),([w2,w3,w1,w0,w4,w29],[1,2,3,4,5,6,7,8,9,10,11,12,13,15,30,60,62,63,64,65,66,67,78,81,134,155,0]),([w51,w2,w3,w1,w0,w4],[1,2,3,4,6,7,8,9,10,11,12,14,15,20,23,27,60,62,64,65,66,67,80,92,136,156,0]),([w13,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,11,12,13,17,23,60,62,63,64,65,66,68,69,73,115,120,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G7x0_ok : K true s16_T s16_t 6 s16_D6 s16_G7x0 = true := by decide +kernel
noncomputable def s16_D7 : BTree StP := (BL s16_G7x0)
theorem s16_I7 : LevelNT true s16_T 7 s16_D7 := (LL s16_B s16_W s16_I6 s16_G7x0_ok)
noncomputable def s16_G8x0 : List StP := [([w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,12,14,17,62,64,65,66,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G8x0_ok : K true s16_T s16_t 7 s16_D7 s16_G8x0 = true := by decide +kernel
noncomputable def s16_D8 : BTree StP := (BL s16_G8x0)
theorem s16_I8 : LevelNT true s16_T 8 s16_D8 := (LL s16_B s16_W s16_I7 s16_G8x0_ok)
theorem s16_L : LowN true s16_R s16_T 9 := lowSearchT s16_B s16_I8 0 rfl
def s17_T : Nat := 0x6a6a6a6a6a6a6a6a
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_slice : SliceN true s17_R s17_T (0xcccccccccccccccc,3,[0,2]) := mkSlice (w := 2) s17_B s3_B s3_L rfl
theorem s17_L : LowN true s17_R s17_T 4 := lowProjected (k := 3) s17_B s17_slice (by decide)
def s18_T : Nat := 0x1a1a1a1a1a1a1a1a
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_slice : SliceN true s18_R s18_T (0x3333333333333333,3,[0,2]) := mkSlice (w := 0) s18_B s3_B s3_L rfl
theorem s18_L : LowN true s18_R s18_T 4 := lowProjected (k := 3) s18_B s18_slice (by decide)
def s19_T : Nat := 0x1ab81ab81ab81ab8
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x3333333333333333,4,[2,0,3]),(0xff00ff00ff00ff00,4,[0,1,2]),(0xf0f0f0f0f0f0f0f0,3,[3,1,0]),(0xff00ff00ff00ff,3,[0,2,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_Y : ∀ q ∈ s19_Z, SliceN true s19_R s19_T q := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s19_B s8_B s8_L rfl,mkSlice (w := 0) s19_B s17_B s17_L rfl,mkSlice (w := 8) s19_B s18_B s18_L rfl,phaseSlice (w := 4) (flip := true) s11_B s11_L rfl,mkSlice (w := 0) s19_B s11_B s11_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (2,[(3,1,2)]))) (RL (3,[]))) (RN (RN (RL (1,[])) (RL (1,[(2,1,2)]))) (RL (0,[(1,0,1)])))) (RN (RN (RN (RL (4,[])) (RL (0,[(2,0,2)]))) (RL (1,[(0,1,2)]))) (RN (RN (RL (2,[])) (RL (2,[(1,0,1)]))) (RL (0,[(1,0,2)])))))
def s19_t : Tabs := (12,32,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RN (RN (RL (3,1)) (RL (9,10))) (RN (RL (7,6)) (RL (3,10)))) (RN (RN (RL (3,2)) (RL (4,2))) (RN (RL (9,13)) (RL (9,0))))) (RN (RN (RN (RL (4,0)) (RL (3,6))) (RN (RL (12,14)) (RL (4,14)))) (RN (RN (RL (4,6)) (RL (7,13))) (RN (RL (11,10)) (RL (9,15)))))) (RN (RN (RN (RN (RL (7,15)) (RL (12,8))) (RN (RL (12,13)) (RL (4,1)))) (RN (RN (RL (9,1)) (RL (4,8))) (RN (RL (7,1)) (RL (9,2))))) (RN (RN (RN (RL (11,15)) (RL (3,15))) (RN (RL (5,13)) (RL (5,0)))) (RN (RN (RL (9,8)) (RL (11,8))) (RN (RL (5,1)) (RL (12,15))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s19_D2 : BTree StP := BL []
theorem s19_I2 : LevelNT true s19_T 2 s19_D2 := levelEmpty
noncomputable def s19_G3x0 : List StP := [([w185,w2,w106,w1],[1,3,5,7,9]),([w53,0xaa88aa88aa88aa88,w106,w1],[1,3,13,30,38]),([w68,w53,w3,w1],[1,2,3,4,5,7,12,29]),([w47,w53,w3,w1],[1,2,3,4,7,12])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G3x0_ok : K true s19_T s19_t 2 s19_D2 s19_G3x0 = true := by decide +kernel
noncomputable def s19_D3 : BTree StP := (BL s19_G3x0)
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := (LL s19_B s19_W s19_I2 s19_G3x0_ok)
noncomputable def s19_G4x0 : List StP := [([w145,w2,w3,w1,w0],[2,3,4,5,8,10,12,13,39]),([w2,w3,w88,w1,w0],[1,2,3,6,7,8,9]),([w20,w7,w2,w1,w0],[1,2,3,4,6,7,8,9,12,14,24,32,33]),([w25,w2,w92,w1,w0],[1,2,3,4,5,6,7,8,9,19,35]),([w2,w3,w92,w1,w0],[1,2,3,4,5,6,8]),([w2,w92,w1,w0],[1,2,3,4,6,8,9,11,39]),([0x4c4c4c4c4c4c4c4c,w25,w2,w1,w0],[1,2,3,5,6,8,10,11,13,19,39]),([w25,w2,w3,w12,w0],[1,2,4,5,6,7,8,9,13,35]),([w7,w25,w2,w3,w0],[1,2,3,4,5,6,7,8,9,12,14,26,33]),([w2,w3,w98,w1,w0],[2,3,4,5,7,10,12]),([w36,w7,w2,w3,w0],[1,2,4,5,6,7,9,10,12,13,14]),([w2,w3,w106,w1,w0],[1,2,3,4,5,6,8,15,17,23,33,36,38,40]),([w2,w106,w1,w0],[1,2,3,4,9,11,17,34,38,40,44]),([w185,w2,w3,w1,w0],[1,2,3,4,6,8,9,11,20,33]),([w53,w2,w3,w106,w1],[1,2,3,4,5,6,15,23,33,36,38,40]),([w53,w2,w106,w1],[1,2,3,4,5,6,7,9,17,34,38,40,0]),([0x44cc44cc44cc44cc,w53,w2,w1],[1,2,3,4,5,6,7,8,9,12,34,38,42]),([w53,w2,w3,w1,0xfaf0faf0faf0faf0],[1,2,3,4,5,6,7,9,10,12,34]),([w185,w53,w2,w3,w1],[1,2,3,4,5,6,7,8,9,20,0]),([w53,w2,w3,w1,w12],[1,2,3,4,5,6,7,8,9,21,33,39,0]),([w7,w53,w2,w3,w1],[1,2,3,4,5,6,7,8,9,12,14,33,38,0]),([w39,w2,w3,w1,w12],[1,2,3,4,5,6,7,8,10,15,21]),([w39,w7,w2,w3,w1],[1,2,3,4,5,6,7,10,12,14,15]),([w68,w2,w3,w1,w0],[1,2,3,4,5,6,7,8,17,39,0]),([w2,w3,w85,w12,w0],[1,2,3,5,6,7,8,10,11,13,22]),([w47,w2,w3,w1,w0],[1,2,3,4,5,7,10,12,0]),([w7,w2,w3,w85,w0],[1,2,3,4,5,6,7,10,22,31,35,41]),([w150,w7,w2,w3,w0],[1,2,4,5,6,7,8,10,12,13,35]),([0x88aa88aa88aa88aa,w2,w3,w1,w0],[1,2,3,4,5,6,8,11,33,34]),([w2,0xc0f0c0f0c0f0c0f0,w3,w1,w0],[1,2,3,6,7,8,9]),([0xaaa0aaa0aaa0aaa,w2,w3,w1,w0],[1,2,5,6,10,11,16,18,33,34]),([w2,w3,w1,0xfcccfcccfcccfccc,w0],[1,2,3,4,5,6,8])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G4x0_ok : K true s19_T s19_t 3 s19_D3 s19_G4x0 = true := by decide +kernel
noncomputable def s19_G4x1 : List StP := [([0xa0aaa0aaa0aaa0aa,w2,w3,w1,w0],[1,2,5,6,8,11,16,18,33,34]),([w2,w3,w186,w1,w0],[1,2,3,4,5,10,12]),([w2,w186,w1,w0],[1,2,3,4,5,10,11,12,34,37,41])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G4x1_ok : K true s19_T s19_t 3 s19_D3 s19_G4x1 = true := by decide +kernel
noncomputable def s19_D4 : BTree StP := (BN (BN (BN (BN (BN (BN (BL (s19_G4x0 ++ s19_G4x1)) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := (LN (LN (LN (LN (LN (LN (LA (LL s19_B s19_W s19_I3 s19_G4x0_ok) (LL s19_B s19_W s19_I3 s19_G4x1_ok)) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s19_G5x0 : List StP := [([w20,w2,w3,w1,w0],[1,2,3,4,6,7,8,9,11,13,15,24,33,34,35,36,37,0]),([w25,w2,w3,w1,w0],[1,2,3,4,5,6,8,9,11,18,19,33,34,35,36,37,0]),([w36,w2,w3,w1,w0],[1,2,3,4,5,6,9,10,11,18,28,33,34,35,36,37,0]),([w53,w2,w3,w1,w0],[1,2,3,4,5,8,9,11,25,33,34,35,36,37,38,0]),([w53,w2,w3,w1],[1,2,3,4,5,6,7,8,9,33,34,36,38,0]),([w39,w2,w3,w1],[1,2,3,4,5,6,7,10,15,16,33,36,43,0]),([w2,w3,w1,w12,w0],[1,2,3,4,6,7,8,9,11,21,33,34,35,36,37,39,0]),([w7,w2,w3,w1,w0],[1,2,3,4,5,6,7,10,12,14,33,34,35,36,37,41,0]),([w84,w2,w3,w1,w0],[1,2,3,4,5,6,7,10,11,13,27,33,34,35,36,37,0]),([w2,w3,w85,w1,w0],[1,2,3,4,5,6,10,11,16,22,33,34,35,36,37,0]),([w150,w2,w3,w1,w0],[1,2,3,4,5,6,8,9,11,12,16,20,33,34,35,36,37,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G5x0_ok : K true s19_T s19_t 4 s19_D4 s19_G5x0 = true := by decide +kernel
noncomputable def s19_D5 : BTree StP := (BL s19_G5x0)
theorem s19_I5 : LevelNT true s19_T 5 s19_D5 := (LL s19_B s19_W s19_I4 s19_G5x0_ok)
noncomputable def s19_G6x0 : List StP := [([w2,w3,w1,w0],[1,2,3,4,5,6,10,11,33,35,36,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G6x0_ok : K true s19_T s19_t 5 s19_D5 s19_G6x0 = true := by decide +kernel
noncomputable def s19_D6 : BTree StP := (BL s19_G6x0)
theorem s19_I6 : LevelNT true s19_T 6 s19_D6 := (LL s19_B s19_W s19_I5 s19_G6x0_ok)
theorem s19_L : LowN true s19_R s19_T 7 := lowSearchT s19_B s19_I6 0 rfl
def s20_T : Nat := 0x6a006a006a006a
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_slice : SliceN true s20_R s20_T (0xcccccccccccccccc,4,[0,2,3]) := mkSlice (w := 2) s20_B s5_B s5_L rfl
theorem s20_L : LowN true s20_R s20_T 5 := lowProjected (k := 4) s20_B s20_slice (by decide)
def s21_T : Nat := 0x1a001a001a001a
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_slice : SliceN true s21_R s21_T (0x3333333333333333,4,[0,2,3]) := mkSlice (w := 0) s21_B s5_B s5_L rfl
theorem s21_L : LowN true s21_R s21_T 5 := lowProjected (k := 4) s21_B s21_slice (by decide)
def s22_T : Nat := 0xaefcaefcaefcaefc
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := [(0x5555555555555555,3,[1,2,3]),(0x3333333333333333,3,[0,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_Y : ∀ q ∈ s22_Z, SliceN true s22_R s22_T q := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s22_B s6_B s6_L rfl,mkSlice (w := 0) s22_B s11_B s11_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s22_t : Tabs := (2,12,s22_C.map (mkCut true s22_Z),(RN (RN (RN (RN (RL (4,0)) (RL (5,1))) (RL (10,8))) (RN (RN (RL (9,1)) (RL (13,12))) (RL (2,0)))) (RN (RN (RN (RL (4,12)) (RL (6,14))) (RL (10,14))) (RN (RN (RL (9,8)) (RL (15,14))) (RL (3,1))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s22_D2 : BTree StP := BL []
theorem s22_I2 : LevelNT true s22_T 2 s22_D2 := levelEmpty
noncomputable def s22_G3x0 : List StP := [([0x5500550055005500,w3,w1,w0],[1,2,5,6,7]),([w2,w1,w12,w0],[1,2,3,4,11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G3x0_ok : K true s22_T s22_t 2 s22_D2 s22_G3x0 = true := by decide +kernel
noncomputable def s22_D3 : BTree StP := (BL s22_G3x0)
theorem s22_I3 : LevelNT true s22_T 3 s22_D3 := (LL s22_B s22_W s22_I2 s22_G3x0_ok)
noncomputable def s22_G4x0 : List StP := [([w2,w3,w1,w0],[3,4,5,6,8,9,10,12,13,14,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G4x0_ok : K true s22_T s22_t 3 s22_D3 s22_G4x0 = true := by decide +kernel
noncomputable def s22_D4 : BTree StP := (BL s22_G4x0)
theorem s22_I4 : LevelNT true s22_T 4 s22_D4 := (LL s22_B s22_W s22_I3 s22_G4x0_ok)
theorem s22_L : LowN true s22_R s22_T 5 := lowSearchT s22_B s22_I4 0 rfl
def s23_T : Nat := 0x8a808a808a808a8
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_slice : SliceN true s23_R s23_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3]) := mkSlice (w := 1) s23_B s6_B s6_L rfl
theorem s23_L : LowN true s23_R s23_T 4 := lowProjected (k := 3) s23_B s23_slice (by decide)
def s24_T : Nat := 0x88b888b888b888b8
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_slice : SliceN true s24_R s24_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0]) := phaseSlice (w := 4) (flip := true) s6_B s6_L rfl
theorem s24_L : LowN true s24_R s24_T 4 := lowProjected (k := 3) s24_B s24_slice (by decide)
def s25_T : Nat := 0x1a88b8001a88b8
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12),(4,1,17)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := [(0xff00ff00ff00ff,7,[0,1,2,4]),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4]),(0x3333333333333333,5,[2,0,4,3]),(0xffff0000ffff0000,5,[0,1,2,3]),(0xf0f0f0f0f0f0f0f0,5,[4,3,1,0]),(0xf0f0f0f0f0f0f0f,4,[0,1,4,3]),(0xffff0000ffff,4,[0,1,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_Y : ∀ q ∈ s25_Z, SliceN true s25_R s25_T q := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s25_B s19_B s19_L rfl,mkSlice (w := 1) s25_B s9_B s9_L rfl,mkSlice (w := 0) s25_B s20_B s20_L rfl,mkSlice (w := 16) s25_B s21_B s21_L rfl,phaseSlice (w := 4) (flip := true) s22_B s22_L rfl,mkSlice (w := 0) s25_B s23_B s23_L rfl,mkSlice (w := 0) s25_B s24_B s24_L rfl,by simp⟩
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(2,0,2),(2,3,4)]))) (RL (0,[(1,1,2),(2,0,3)]))) (RN (RN (RL (1,[(3,1,3),(1,0,4)])) (RL (0,[(0,1,3),(2,0,4)]))) (RL (0,[(2,0,3),(1,1,4)])))) (RN (RN (RN (RL (0,[(0,0,3),(2,1,4)])) (RL (0,[(2,0,3),(2,1,4)]))) (RL (0,[(0,1,2),(1,1,3)]))) (RN (RN (RL (0,[(0,1,2),(1,1,3),(0,0,5)])) (RL (0,[(3,2,3)]))) (RL (3,[(2,0,3)]))))) (RN (RN (RN (RN (RL (0,[(0,0,1),(0,0,3)])) (RL (0,[(0,0,3),(3,2,3),(1,1,5)]))) (RL (2,[(2,0,3),(0,1,2),(3,3,5)]))) (RN (RN (RL (0,[(0,2,3),(1,1,4)])) (RL (0,[(3,1,3),(2,2,4)]))) (RL (0,[(3,2,3),(1,1,4)])))) (RN (RN (RN (RL (1,[(2,0,3),(1,2,4)])) (RL (0,[(1,1,2),(0,3,4)]))) (RL (0,[(0,0,3),(1,1,4),(2,1,3)]))) (RN (RN (RL (1,[(2,0,3),(1,1,4)])) (RL (3,[(2,0,3),(2,2,3)]))) (RL (0,[(2,0,1),(2,2,4)])))))) (RN (RN (RN (RN (RN (RL (2,[(0,1,2)])) (RL (0,[(2,0,3),(0,0,3),(2,1,5)]))) (RL (0,[(2,1,3),(1,2,4)]))) (RN (RN (RL (0,[(0,0,3),(1,1,4),(3,0,1)])) (RL (0,[(1,1,3),(0,2,4)]))) (RL (0,[(2,1,3),(3,1,2)])))) (RN (RN (RN (RL (1,[(3,0,3)])) (RL (0,[(0,1,2),(2,3,4)]))) (RL (0,[(0,0,1),(0,0,3),(3,1,2)]))) (RN (RN (RL (0,[(0,0,3),(2,1,2)])) (RL (2,[(2,0,3)]))) (RL (0,[(0,0,3),(1,1,3),(0,0,5)]))))) (RN (RN (RN (RN (RL (2,[(2,1,2)])) (RL (0,[(0,1,3),(2,0,3)]))) (RL (0,[(0,0,3),(2,1,3),(1,2,5)]))) (RN (RN (RL (1,[(3,1,3),(2,0,4)])) (RL (0,[(2,2,3),(1,1,4)]))) (RL (2,[(0,1,2),(1,3,4),(1,0,3)])))) (RN (RN (RN (RL (0,[(0,0,3),(2,1,4),(1,1,3),(0,0,6)])) (RL (0,[(3,1,2),(0,3,4)]))) (RL (0,[(0,0,3),(2,1,3)]))) (RN (RL (0,[(0,0,3),(2,2,4)])) (RL (0,[(0,0,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (0,[(2,1,3),(0,0,3),(3,0,1)]))) (RL (0,[(2,1,2),(2,0,3)]))) (RN (RN (RL (0,[(3,1,2),(2,0,4)])) (RL (0,[(0,1,3),(2,2,4)]))) (RL (0,[(2,0,3)])))) (RN (RN (RN (RL (1,[(2,0,3),(2,1,4)])) (RL (0,[(0,1,2),(2,0,4)]))) (RL (0,[(0,2,3)]))) (RN (RN (RL (0,[(0,1,3),(2,0,4),(0,0,3)])) (RL (2,[(2,1,3)]))) (RL (0,[(0,0,1)]))))) (RN (RN (RN (RN (RL (4,[(0,0,3)])) (RL (0,[(1,1,2),(0,0,4),(0,0,3)]))) (RL (0,[(1,1,3),(0,0,4),(3,0,1),(2,2,6)]))) (RN (RN (RL (1,[(2,0,1)])) (RL (0,[(2,0,2),(3,3,4)]))) (RL (2,[(3,1,2)])))) (RN (RN (RN (RL (0,[(2,0,1),(0,1,2)])) (RL (0,[(2,1,2)]))) (RL (0,[(0,0,3)]))) (RN (RN (RL (2,[(2,0,3),(0,1,2)])) (RL (3,[(2,2,3)]))) (RL (0,[(2,0,1),(0,3,4)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(0,0,3),(3,1,3)]))) (RL (1,[(1,1,3),(3,2,4)]))) (RN (RN (RL (0,[(0,1,2),(2,0,3)])) (RL (0,[(2,1,3)]))) (RL (0,[(1,2,3)])))) (RN (RN (RN (RL (1,[(1,0,1)])) (RL (0,[(1,1,2)]))) (RL (0,[(0,0,2),(0,3,4)]))) (RN (RN (RL (0,[(2,1,3),(2,2,4)])) (RL (2,[(1,0,3)]))) (RL (0,[(0,0,1),(3,1,2)]))))) (RN (RN (RN (RN (RL (0,[(2,0,3),(0,0,3),(1,1,5)])) (RL (0,[(2,0,3),(0,2,3)]))) (RL (0,[(0,2,3),(2,0,4),(0,0,3)]))) (RN (RN (RL (0,[(3,1,3),(2,0,4)])) (RL (0,[(3,2,3),(2,0,4)]))) (RL (2,[(2,0,3),(2,2,3)])))) (RN (RN (RN (RL (1,[(3,1,3)])) (RL (0,[(0,2,3),(3,1,2)]))) (RL (0,[(3,2,3),(2,0,4),(0,0,3)]))) (RN (RL (0,[(3,2,3),(2,1,4),(2,0,3)])) (RL (0,[(0,0,2),(3,1,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(3,1,2),(2,0,2)]))) (RL (0,[(0,0,3),(1,1,2)]))) (RN (RN (RL (3,[(0,1,2),(1,3,4)])) (RL (0,[(0,1,3)]))) (RL (0,[(2,0,3),(2,2,4)])))) (RN (RN (RN (RL (3,[(3,1,2)])) (RL (0,[(2,0,3),(0,1,2),(2,0,5)]))) (RL (0,[(3,1,3)]))) (RN (RN (RL (0,[(2,0,3),(0,0,3)])) (RL (1,[(0,1,3),(2,0,4)]))) (RL (4,[(1,1,2)]))))) (RN (RN (RN (RN (RL (1,[(1,0,3)])) (RL (0,[(0,0,3),(3,2,3),(2,1,5)]))) (RL (0,[(0,0,1),(2,2,4)]))) (RN (RN (RL (1,[(0,0,1)])) (RL (0,[(1,2,3),(3,1,4)]))) (RL (1,[(0,1,3),(1,2,4)])))) (RN (RN (RN (RL (3,[(0,1,2)])) (RL (0,[(2,1,2),(2,0,4)]))) (RL (0,[(0,0,3),(2,1,4),(3,0,1)]))) (RN (RN (RL (2,[(1,0,3),(0,1,2)])) (RL (3,[(1,2,3)]))) (RL (0,[(2,0,1)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(0,0,3),(1,1,3)]))) (RL (1,[(0,1,3),(1,0,4)]))) (RN (RN (RL (0,[(0,0,3),(1,2,3)])) (RL (0,[(2,1,3),(2,0,4)]))) (RL (0,[(1,1,3),(0,0,4)])))) (RN (RN (RN (RL (0,[(3,1,2),(1,1,3),(0,0,5)])) (RL (0,[(1,1,2),(0,0,4)]))) (RL (0,[(1,1,3),(1,0,1)]))) (RN (RN (RL (0,[(1,1,3),(3,1,2)])) (RL (2,[(1,2,3)]))) (RL (0,[(0,0,1),(0,0,3),(0,1,2)]))))) (RN (RN (RN (RN (RL (1,[(2,0,3)])) (RL (0,[(2,0,3),(3,1,3)]))) (RL (0,[(3,1,3),(2,0,4),(0,0,3)]))) (RN (RN (RL (3,[(1,0,1)])) (RL (0,[(2,2,3)]))) (RL (2,[(1,2,3),(0,1,4)])))) (RN (RN (RN (RL (1,[(0,0,3)])) (RL (0,[(3,1,2),(2,3,4)]))) (RL (0,[(0,0,3),(2,2,3)]))) (RN (RL (0,[(0,0,3),(2,1,3),(2,2,5)])) (RL (0,[(0,0,2),(2,3,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(1,1,3),(0,0,4),(3,0,1)]))) (RL (0,[(3,1,2),(2,0,3)]))) (RN (RN (RL (0,[(3,1,2),(2,0,1)])) (RL (0,[(1,1,3)]))) (RL (0,[(0,1,2)])))) (RN (RN (RN (RL (1,[(3,0,1)])) (RL (0,[(0,1,2),(1,1,2)]))) (RL (1,[(2,0,3),(1,0,3)]))) (RN (RN (RL (0,[(3,2,3),(1,1,4),(2,0,3)])) (RL (2,[(2,1,3),(2,0,3)]))) (RL (0,[(0,0,1),(2,3,4)]))))) (RN (RN (RN (RN (RL (0,[(0,0,3),(1,1,4)])) (RL (0,[(3,1,2),(2,0,4),(0,0,3)]))) (RL (0,[(2,0,2),(1,1,4)]))) (RN (RN (RL (1,[(2,1,3)])) (RL (0,[(2,2,3),(2,0,4)]))) (RL (2,[(0,1,2),(1,3,4)])))) (RN (RN (RN (RL (0,[(0,0,2),(1,1,4)])) (RL (0,[(2,1,2),(2,3,4)]))) (RL (0,[(0,1,3),(0,0,3)]))) (RN (RN (RL (6,[(2,2,3)])) (RL (4,[(2,1,2)]))) (RL (0,[(2,0,1),(2,3,4)])))))) (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(0,0,3),(0,2,3)]))) (RL (2,[(0,1,2),(3,3,4)]))) (RN (RN (RL (0,[(0,0,3),(0,1,2)])) (RL (0,[(2,1,3),(1,0,1)]))) (RL (0,[(1,2,3),(0,0,4)])))) (RN (RN (RN (RL (1,[(0,1,3)])) (RL (0,[(1,1,2),(0,2,3)]))) (RL (0,[(1,1,2),(0,0,2)]))) (RN (RN (RL (1,[(0,0,1),(1,2,4)])) (RL (3,[(3,0,1)]))) (RL (0,[(2,0,1),(0,2,4)]))))) (RN (RN (RN (RN (RL (4,[(3,0,3)])) (RL (0,[(2,0,3),(3,2,3)]))) (RL (0,[(3,1,2)]))) (RN (RN (RL (0,[(0,2,3),(2,0,4)])) (RL (0,[(3,2,3),(2,1,4)]))) (RL (2,[(2,2,3)])))) (RN (RN (RN (RL (1,[(1,1,3)])) (RL (0,[(3,1,2),(3,2,3)]))) (RL (0,[(0,0,3),(3,2,3)]))) (RN (RL (0,[(0,0,3),(3,1,2)])) (RL (0,[(2,0,2)])))))))))
def s25_t : Tabs := (188,77,s25_C.map (mkCut true s25_Z),(RN (RN (RN (RN (RN (RN (RN (RL (4,12)) (RL (7,13))) (RL (15,12))) (RN (RL (15,13)) (RL (4,2)))) (RN (RN (RN (RL (19,27)) (RL (19,6))) (RL (5,23))) (RN (RL (17,16)) (RL (4,23))))) (RN (RN (RN (RN (RL (7,6)) (RL (15,29))) (RL (15,27))) (RN (RL (11,9)) (RL (11,14)))) (RN (RN (RN (RL (4,22)) (RL (20,0))) (RL (5,6))) (RN (RL (17,18)) (RL (3,21)))))) (RN (RN (RN (RN (RN (RL (19,23)) (RL (11,12))) (RL (11,25))) (RN (RL (17,21)) (RL (4,8)))) (RN (RN (RN (RL (11,10)) (RL (3,10))) (RL (7,21))) (RN (RL (20,16)) (RL (11,8))))) (RN (RN (RN (RN (RL (17,25)) (RL (17,9))) (RL (7,1))) (RN (RL (11,13)) (RL (4,13)))) (RN (RN (RL (4,21)) (RL (17,0))) (RN (RL (15,14)) (RL (4,14))))))) (RN (RN (RN (RN (RN (RN (RL (11,27)) (RL (11,0))) (RL (3,18))) (RN (RL (7,23)) (RL (17,29)))) (RN (RN (RN (RL (20,22)) (RL (20,6))) (RL (3,9))) (RN (RL (4,6)) (RL (7,2))))) (RN (RN (RN (RN (RL (3,1)) (RL (17,8))) (RL (4,1))) (RN (RL (5,1)) (RL (3,8)))) (RN (RN (RL (20,21)) (RL (11,23))) (RN (RL (20,28)) (RL (3,27)))))) (RN (RN (RN (RN (RN (RL (4,0)) (RL (15,28))) (RL (11,31))) (RN (RL (5,13)) (RL (7,22)))) (RN (RN (RN (RL (19,18)) (RL (19,16))) (RL (3,2))) (RN (RL (17,2)) (RL (19,21))))) (RN (RN (RN (RN (RL (5,21)) (RL (19,1))) (RL (5,0))) (RN (RL (15,31)) (RL (4,16)))) (RN (RN (RL (17,1)) (RL (3,16))) (RN (RL (17,23)) (RL (5,12)))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s25_D1 : BTree StP := BL []
theorem s25_I1 : LevelNT true s25_T 1 s25_D1 := levelEmpty
noncomputable def s25_G2x0 : List StP := [([w14,w55,w43],[4,46,54,57]),([w2,w169,w56],[4,6,46,51]),([w76,0x44eecccc44eecccc,w2],[4,6,46,54,150]),([w41,w10,w99],[6,13,15,46,150]),([w141,w41,w15],[4,6,46,61,150])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G2x0_ok : K true s25_T s25_t 1 s25_D1 s25_G2x0 = true := by decide +kernel
noncomputable def s25_D2 : BTree StP := (BL s25_G2x0)
theorem s25_I2 : LevelNT true s25_T 2 s25_D2 := (LL s25_B s25_W s25_I1 s25_G2x0_ok)
noncomputable def s25_G3x0 : List StP := [([w10,w55,w1,w0],[1,6,7,13,15,19,35]),([w14,w5,w1,w100],[5,6,7,13,18,47]),([w14,w5,w56,w16],[4,6,7,15,28,44,46,54]),([w77,w21,w14,w5],[5,7,13,18,28,66]),([w7,w14,w5,w43],[3,4,7,28,46,51,67,0]),([w14,w48,w55,w0],[2,3,4,6,7,15,18,59,0]),([w170,w14,w5,w1],[2,5,6,9,13,15]),([w8,w9,w44,w0],[1,7,15,20,22,23,28]),([w89,w78,w5,w3],[2,13,15,20,42]),([w2,w169,w9,w0],[1,2,4,6,15,20,135,0]),([w68,w5,w30,w0],[2,3,4,7,20,28]),([w76,w78,w5,w3],[2,4,6,7,13,15,20,42]),([w2,w174,w3,w43],[2,4,5,11,13,23]),([w8,w39,w21,w119],[2,6,7,13,15,18]),([w8,w144,w41,w3],[2,3,8,13,15]),([w141,w41,w3,w4],[4,5,6,8,10,14,19,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G3x0_ok : K true s25_T s25_t 2 s25_D2 s25_G3x0 = true := by decide +kernel
noncomputable def s25_G3x1 : List StP := [([w8,w9,w1,w33],[2,5,7,15,20,42]),([w8,w57,w9,w1],[1,2,5,6,7,15]),([w10,w1,w100,w4],[1,2,5,7,18,25]),([w10,w56,w16,w4],[4,5,6,7,13,29,74]),([w77,w21,w10,w4],[2,3,4,18,29,66]),([w11,w2,w56,w16],[1,4,6,7,20,28,46,59,0]),([w77,w21,w11,w2],[2,3,4,5,11,18,28]),([w5,w10,w1,w100],[2,5,6,7,13,18,28]),([w5,w10,w56,w16],[4,6,7,28,106]),([w77,w21,w5,w10],[3,4,7,13,28]),([w171,w5,w30,w0],[4,7,8,20,23,28]),([w11,w2,w101,w118],[1,2,4,6,7,13,16]),([w142,w172,w11,w2],[2,3,4,13,15,18]),([w11,w2,w101,w173],[2,4,5,6,7,11,186]),([0x44eecccc44eecccc,w2,w30,w0],[1,4,6,7,15,18,20,149,0]),([w142,w76,w11,w2],[3,4,5,6,13,15,150,0]),([w11,w2,w56,w118],[1,2,4,5,7,13,20,186,0]),([w76,w11,w78,w5],[2,5,7,13,15,20,47]),([w5,w2,w169,w33],[1,3,4,6,8,15,0]),([0x44f4ccfc44f4ccfc,w5,w2,w33],[3,4,7,13,15]),([w2,w55,w3,w43],[1,2,3,4,5,6,0]),([w8,w39,w21,w143],[6,7,13,15,18,53]),([w41,w10,w22,w4],[1,2,4,5,7,14,19,0]),([w10,w1,w99,w22],[1,2,4,7,11,15,18,149,0]),([w41,w2,w99,w15],[4,6,7,10,14,19,188,0]),([w141,w1,w22,w15],[1,2,4,6,19,43,149,0]),([0xba00b800ba00b8,w10,w1,w4],[1,2,7,11,14,18]),([w7,w10,0xffa0ff80ffa0ff80,w4],[1,4,6,7,10,23,29])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G3x1_ok : K true s25_T s25_t 2 s25_D2 s25_G3x1 = true := by decide +kernel
noncomputable def s25_D3 : BTree StP := (BN (BL s25_G3x0) (BL s25_G3x1))
theorem s25_I3 : LevelNT true s25_T 3 s25_D3 := (LN (LL s25_B s25_W s25_I2 s25_G3x0_ok) (LL s25_B s25_W s25_I2 s25_G3x1_ok))
noncomputable def s25_G4x0 : List StP := [([w14,w5,w3,w1,w43],[1,2,4,5,6,9,11,13,24,47,0]),([w7,w5,0xb8b8b8b8b8b8b8b8,w1,w0],[1,3,5,6,7,13,15,23,28]),([w2,w3,0xd2d2d2d2d2d2d2d2,w0,w4],[1,3,4,9,12,13,20,38,61]),([w2,w3,0xdddd2222dddd2222,w1,w0],[1,3,4,6,7,9,12,13,15]),([w41,w20,w2,w22,w4],[1,2,3,4,5,6,7,8,12,14,19]),([w2,w3,w12,w43,w4],[2,3,6,7,11,16,25]),([0x3a003a003a003a,w7,w2,w3,w4],[1,2,5,6,7,8,14,21,23]),([w8,w5,w3,w1,w33],[2,3,5,9,15,20,22,42,102,0]),([w8,w5,w3,w1,w22],[2,5,6,7,11,12,15,17,19,20,82]),([w5,w2,w3,w34,w123],[1,2,3,4,7,8,13,15,20,23]),([w5,w2,w3,0xff88ff00ff88ff00,w16],[2,3,4,5,6,8,11,13,15,23]),([w5,w2,w3,w1,w100],[1,5,6,9,11,12,16,17,18,0]),([w172,w5,w2,w3,w0],[1,2,5,8,11,13,15,23]),([w5,w2,w3,w0,w173],[2,3,4,5,6,7,8,11,15,23,135]),([w76,w5,w2,w3,w0],[1,2,3,4,5,6,7,8,11,15,23,136]),([w78,w5,w3,w1,w33],[1,2,3,4,5,7,11,13,15,21,82,0]),([w5,w2,w3,w33,w118],[1,2,3,4,5,7,8,13,15,20,23,135]),([w76,w5,w2,w3,w33],[1,2,3,4,5,7,8,9,15,23,136,0]),([w5,w2,w3,w43,w16],[2,6,7,11,12,13,16,23,44]),([w21,w5,w2,w3,w43],[1,2,5,6,7,11,12,13,16,22,23,0]),([w5,w2,w3,w12,w43],[1,2,4,6,7,12,13,16,22,23]),([w7,w5,w2,w3,w43],[1,2,3,4,5,7,12,13,16,21,22,0]),([0x5000f0005000f0,w5,w2,w3,w43],[1,2,5,6,11,12,13,16,23,0]),([w120,w5,w104,w1,w0],[1,2,3,4,6,7,15]),([w41,w5,w2,w3,w22],[1,2,3,4,5,6,7,8,15,19,44,49,136]),([w8,w144,w3,w1,w22],[1,2,4,6,7,8,19,21,23,0]),([w8,w41,w2,w3,w22],[1,2,3,5,7,8,12,15,49,0]),([w41,0xaa80aa80aa80aa80,w2,w3,w4],[2,5,6,8,10,14,20,23,44]),([w144,w41,w2,w3,w4],[1,2,5,6,8,10,12,19,23,257,0]),([w89,w78,w2,w3,w4],[1,2,3,5,8,10,15,20,23,0]),([0xaa002200aa0022,w89,w2,w3,w4],[1,2,3,5,6,7,8,10,12,23,262]),([w91,w2,w34,w123,w4],[1,2,4,5,6,8,10,12,14,16,23])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G4x0_ok : K true s25_T s25_t 3 s25_D3 s25_G4x0 = true := by decide +kernel
noncomputable def s25_G4x1 : List StP := [([w78,w5,w3,w1,w34],[1,2,4,5,7,11,13,15,42,0]),([w89,w5,w2,w3,w34],[1,2,3,4,5,7,8,13,15,23,0]),([w90,w5,w30,w3,w0],[1,2,3,4,5,6,7,9,13,15,82]),([w2,w3,0xfaf0faf8faf0faf8,w34,w4],[1,2,3,4,5,7,10,12,16,23]),([0x50f0507050f05070,w2,w3,w34,w4],[1,3,4,7,10,11,12,23]),([w89,w2,w3,w123,w4],[4,5,6,7,8,10,12,14,16,23])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G4x1_ok : K true s25_T s25_t 3 s25_D3 s25_G4x1 = true := by decide +kernel
noncomputable def s25_G4x2 : List StP := [([w14,w5,w1,w0,w56],[1,2,3,4,5,6,7,11,15,28,0]),([w77,w14,w5,w1,w0],[1,2,3,4,5,7,11,28,0]),([w176,w14,w5,w1,w0],[1,2,3,9,15,19,33]),([w57,w14,w5,w3,w1],[1,2,3,6,9,15,19]),([w120,w5,w3,w1,w0],[1,2,3,4,5,6,9,13,15]),([w14,w5,w104,w1,w0],[1,2,3,4,5,6,7,11,15]),([w8,w57,w5,w3,w1],[2,3,5,6,7,11,13,15,20,73,0]),([w5,w3,w1,w179,w0],[1,3,7,12,13,21,22,47]),([w170,w2,w3,w1,w4],[2,3,4,7,8,9,11,14,19]),([0x88888a8a88888a8a,w5,w3,w1,w0],[1,2,3,4,6,9,13,15]),([w5,w2,w3,0xff22ff00ff22ff00,w16],[2,4,5,6,7,11,12,13,18,23,41]),([w21,w57,w5,w2,w3],[1,2,5,6,8,11,13,15]),([w21,w5,w2,w104,w0],[1,2,5,8,11,13,15,23]),([w170,w5,w2,w3,w1],[1,2,3,5,6,7,8,11,13,15,17,0]),([w8,w39,w119,w1,w0],[1,2,3,7,8,13,15,21,28,0]),([w8,w39,0xf000fa00f000fa,w3,w1],[1,2,4,8,9,13,15,21,92]),([w8,w21,w119,w2,w0],[1,2,5,7,8,13,15,23,28,0]),([w141,w3,w1,w22,w4],[1,4,5,6,8,14,17,19,30,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G4x2_ok : K true s25_T s25_t 3 s25_D3 s25_G4x2 = true := by decide +kernel
noncomputable def s25_G4x3 : List StP := [([w66,w14,w5,w1,w0],[1,2,3,9,15,19,48]),([w37,w14,w5,w3,w1],[1,2,3,6,9,15,19]),([w14,w5,w32,w1,w0],[1,2,3,4,5,6,7,11,15]),([0x6666444466664444,w5,w9,w1,w0],[1,3,4,5,7,11,13,24,28,57]),([w10,w3,w122,w1,w0],[3,4,7,10,12,15,30,35]),([w2,w55,w1,w0,w15],[1,2,5,6,7,8,10,11,0]),([w120,w5,w32,w1,w0],[1,2,3,4,6,7,15]),([w11,w2,w9,w0,w16],[1,2,3,4,5,6,7,8,11,18,28,106,0]),([w21,w11,w2,w9,w0],[1,2,3,4,5,6,7,8,11,18,28,106,0]),([w103,w5,w10,w1,w0],[1,2,3,4,5,6,7,17,18,28,0]),([w175,w5,w62,w1,w0],[1,3,4,6,9,16,24]),([w41,w2,w3,w99,w4],[1,2,3,5,6,7,8,14,19,26,30,0]),([w41,0x3f0000003f0000,w2,w3,w4],[1,2,3,5,6,7,8,14,19,26,188]),([w7,w10,w67,w1,w0],[1,2,4,7,12,13,15,18]),([0x3f0030003f0030,w7,w2,w3,w4],[1,2,3,5,7,8,14,23]),([w37,w2,0xcceecceccceeccec,w1,w4],[1,2,5,6,8,9,10,12]),([w37,w2,0xcc44cc4ccc44cc4c,w1,w4],[1,2,6,7,8,10,11,14]),([w37,0x88aa88a888aa88a8,w3,w1,w4],[1,2,3,5,6,8,9,12,26,27])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G4x3_ok : K true s25_T s25_t 3 s25_D3 s25_G4x3 = true := by decide +kernel
noncomputable def s25_G4x4 : List StP := [([w8,w9,w1,w63,w0],[1,4,5,6,7,11,15,17,28,0]),([w8,w5,w30,w3,w0],[2,3,5,6,7,9,15,20,22,28,96]),([w8,w11,w5,w44,w0],[3,6,7,8,13,20,22,23,0]),([w8,w3,w178,w1,w0],[2,3,6,9,11,12,15,20,22,82]),([w2,w55,w3,w19,w0],[2,3,4,5,8,9,14,18,30]),([w90,w5,w3,w1,w0],[1,2,5,6,7,9,11,13,15]),([w5,w2,w30,w12,w0],[1,2,3,4,5,6,7,13,15,16,0]),([w11,w2,w44,w0,w101],[1,2,3,4,5,7,11,13,23,0]),([w142,w11,w2,w44,w0],[1,2,3,4,7,13,15,18,20,23,0]),([w182,w5,w2,w0,w16],[2,6,7,11,13,15,16,23,44]),([w21,w182,w5,w2,w0],[1,2,5,6,7,8,11,13,15,23]),([w48,w2,w55,w3,w0],[1,2,3,4,5,6,8,9,15,18,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G4x4_ok : K true s25_T s25_t 3 s25_D3 s25_G4x4 = true := by decide +kernel
noncomputable def s25_G4x5 : List StP := [([w2,w9,w44,w0,w4],[1,3,4,5,7,10,18,23,0]),([w8,w11,w9,w1,w0],[2,3,5,6,7,20,22,28,47,91,0]),([w5,w2,w9,w177,w0],[1,3,4,7,8,13,23,29]),([w10,w102,w1,w0,w4],[1,2,3,5,7,10,11,18,28,0]),([w103,w10,w1,w0,w4],[1,2,4,5,7,10,14,18,26,29]),([w10,w9,w0,w16,w4],[1,3,4,6,7,10,11,26,29,30,0]),([w21,w10,w9,w0,w4],[1,2,3,4,6,7,11,13,18,26,29,0]),([w90,w5,w3,w79,w0],[1,2,3,7,13,15,21]),([w5,w2,w9,w44,w0],[1,3,4,7,8,13,23,0]),([w2,w55,w9,w1,w0],[1,2,5,6,7,8,11,18,28,0]),([w5,w10,w102,w1,w0],[1,2,3,5,7,11,13,18,28,0]),([w5,w10,w9,w0,w16],[1,2,3,4,5,6,7,11,13,18,28,106,0]),([w21,w5,w10,w9,w0],[1,2,3,4,5,6,7,11,13,18,28,106,0]),([w5,0xaaaa8a8aaaaa8a8a,w9,w1,w0],[1,3,4,7,13,16,21,28]),([w11,w171,w5,w1,w0],[3,4,5,7,8,13,16,17,20,28,0]),([w10,w3,w67,w1,w0],[1,2,3,4,7,9,12,13,15,69]),([w7,0xa0a08080a0a08080,w10,w0,w4],[1,2,3,4,5,6,7,10,18,23,28,152,0]),([w10,w62,w1,w0,w4],[1,3,4,6,9,10,11,12,26])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G4x5_ok : K true s25_T s25_t 3 s25_D3 s25_G4x5 = true := by decide +kernel
noncomputable def s25_G4x6 : List StP := [([w13,w7,w14,w5,w0],[1,3,6,7,11,15,19,23,29,36,82]),([w7,w14,w48,w5,w0],[1,2,3,4,6,7,11,15,23,28,32,96,0]),([w121,w7,w14,w5,w0],[1,2,3,6,7,11,15,19,23,24,82]),([w69,w20,w7,w0,w4],[1,3,5,7,10,14,21,22]),([0x2f2f22222f2f2222,w7,w2,w0,w4],[1,3,4,5,6,7,19,29]),([w7,0xa0a0ececa0a0ecec,w2,w0,w4],[3,7,10,11,20,21,23,29]),([w2,w30,w9,w0,w4],[1,2,3,4,5,6,7,8,29,82]),([w69,w5,w3,w12,w0],[1,2,3,4,5,6,7,13,16,22,23]),([w69,w7,w5,w3,w0],[1,2,3,4,6,7,9,13,15,22,32]),([w11,w2,w30,w0,w101],[1,2,3,4,5,6,7,11,13,185,0]),([w48,w2,w174,w3,w0],[1,2,3,5,7,8,11,13,15,23,24,0]),([w8,w39,w143,w1,w0],[1,4,6,7,16,17,19,24,0]),([w8,w39,w21,w3,w125],[2,4,6,8,9,13,15,24,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G4x6_ok : K true s25_T s25_t 3 s25_D3 s25_G4x6 = true := by decide +kernel
noncomputable def s25_G4x7 : List StP := [([w103,w14,w5,w1,w0],[1,4,5,7,11,15,18,28,33]),([w175,w5,w3,w1,w0],[1,2,3,4,5,6,9,13,47]),([w10,w98,w1,w0,w4],[1,3,4,6,7,10,14,26]),([w10,w1,w0,w56,w4],[1,2,3,4,6,7,10,18,26,29,33,0]),([w180,w5,w3,w1,w0],[1,3,5,6,7,9,12,13,15,22]),([0x8888a8a88888a8a8,w5,w3,w1,w0],[1,2,3,4,9,13,15,17]),([w124,w2,w3,w101,w16],[1,3,4,8,13,18,23,94,128]),([w11,w2,w1,w0,w56],[1,2,3,4,5,6,7,11,15,18,28,106,0]),([w11,w68,w5,w1,w0],[2,3,4,7,8,13,16,17,20,0]),([w11,w47,w5,w1,w0],[1,2,3,4,7,13,15,16,21]),([w11,w5,w2,w0,w118],[1,2,3,4,6,7,8,13,15,20,23,0]),([w11,w5,w2,w0,w173],[1,2,3,4,5,6,7,8,11,15,23,135,0]),([w11,w2,w1,w33,w56],[1,2,3,4,5,7,15,18,23,70,94,185,187,0]),([w11,w78,w5,w1,w33],[1,2,3,4,5,7,11,13,15,17,21,70,102,187,0]),([w11,w5,w2,w33,w118],[1,2,3,4,5,7,8,13,15,20,23,135,0]),([w10,w2,w1,w22,w4],[1,2,4,5,6,7,8,19,82,111]),([w10,0xbabab8b8babab8b8,w1,w0,w4],[1,2,3,6,7,10,14,17,18,23,26,152,0]),([w10,w3,w1,0xffa0ff80ffa0ff80,w4],[1,2,4,6,9,10,12,18,26,31,0]),([w10,w104,w1,w0,w4],[1,3,4,5,6,7,10,12,26])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G4x7_ok : K true s25_T s25_t 3 s25_D3 s25_G4x7 = true := by decide +kernel
noncomputable def s25_G4x8 : List StP := [([w7,w5,w10,w1,w0],[1,2,4,5,6,7,13,15,18,33,0]),([w14,w5,w102,w1,w0],[1,2,3,5,7,11,13,18,28,0]),([w14,w5,w9,w0,w16],[1,2,3,4,5,6,7,11,13,15,28,0]),([w14,w5,w62,w1,w0],[1,2,3,4,6,9,47]),([w14,w5,w55,w1,w0],[1,2,3,6,7,13,15,31,33,96,0]),([w7,w25,w10,w0,w4],[2,3,4,5,6,7,10,18,20,28,67,152]),([w36,w7,w10,w0,w4],[1,2,4,6,7,13,14,18,19]),([w5,w2,w9,w1,w34],[1,3,4,7,8,13,29,42]),([w57,w2,w9,w1,w4],[1,2,5,6,7,10,11,18,0]),([0xfe00fc00fe00fc,w2,w9,w1,w4],[1,2,5,7,10,18,21,29]),([w5,w2,w9,w1,w33],[1,3,4,5,7,8,42,82,0]),([w5,w2,w9,w1,w22],[1,4,5,6,7,8,19,28,82]),([w181,w2,w9,w1,w0],[1,2,5,7,11,13,16,18,28]),([w68,w5,w9,w1,w0],[3,4,7,8,13,17,20,24,28]),([w47,w5,w9,w1,w0],[1,2,3,4,5,7,13,15,21,28]),([w77,w5,w10,w1,w0],[1,2,3,4,5,7,11,18,28,0]),([w5,w2,w9,w1,w100],[1,2,5,6,7,11,16,17,18,28,0]),([w5,0xaaaaa8a8aaaaa8a8,w9,w1,w0],[1,3,4,7,8,13,17,28]),([w11,w171,w5,w44,w0],[3,7,8,13,16,18,20,23,0]),([w5,w2,w62,w0,w16],[2,3,4,5,7,11,12,13,16,23]),([w10,w3,w1,w59,w0],[1,2,3,4,5,9,10,12,35]),([0xa0a08080a0a0808,w7,w10,w0,w4],[1,2,4,5,6,7,13,14,18,19])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G4x8_ok : K true s25_T s25_t 3 s25_D3 s25_G4x8 = true := by decide +kernel
noncomputable def s25_G4x9 : List StP := [([w7,w14,w5,w19,w0],[2,3,4,6,7,10,11,14,23,30,32]),([w5,w2,w9,w79,w0],[1,3,4,6,7,8,13,28]),([w8,w5,w3,w44,w0],[3,7,13,15,18,20,22,23,0]),([w5,w2,w30,w0,w15],[1,3,4,5,6,7,8,28,82]),([w8,w11,w5,w30,w0],[3,5,6,7,8,13,20,21,22,28,96]),([w7,w75,w5,w3,w0],[3,4,6,7,8,9,12,13,20,22,82]),([w5,w2,w30,w9,w0],[1,3,4,5,6,7,8,28,82]),([w90,w11,w5,w1,w0],[1,2,5,7,11,13,15,16,21]),([w142,w11,w2,w30,w0],[1,2,3,4,5,6,7,11,13,15,149,0]),([w21,w5,w2,0xc4c4ccccc4c4cccc,w0],[1,5,8,11,13,15,23,24]),([w8,w21,w2,w143,w0],[1,5,7,8,13,15,23,24,28,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G4x9_ok : K true s25_T s25_t 3 s25_D3 s25_G4x9 = true := by decide +kernel
noncomputable def s25_G4x10 : List StP := [([w21,w14,w5,w9,w0],[1,2,3,4,6,7,9,13,15,28,0]),([w2,w62,w0,w16,w4],[2,3,4,7,10,11,12,16,23]),([w2,w9,w1,w33,w4],[1,2,3,4,5,7,8,42,82,0]),([w37,w5,w2,w9,w1],[1,3,6,7,8,13,29,56]),([w2,w9,w1,w22,w4],[1,2,4,5,6,7,8,19,29,126]),([w47,w9,w1,w0,w4],[1,3,4,5,7,10,21,29]),([w77,w10,w1,w0,w4],[1,2,3,4,5,7,11,18,29,0]),([w2,w9,w1,w100,w4],[1,2,5,6,7,16,17,18,29,0]),([w5,w2,w1,w33,w15],[1,3,4,5,7,8,14,42,82]),([w8,w11,w5,w1,w33],[3,5,6,7,8,17,20,22,42,102,0]),([w57,w11,w2,w1,w4],[1,3,6,7,8,10,11,14,137]),([w37,w11,w5,w2,w1],[1,2,3,6,7,13,15,56]),([w5,w2,w1,w22,w15],[1,4,5,6,7,8,19,28,82]),([w77,w11,w2,w1,w0],[1,2,3,4,5,7,11,18,28,0]),([w57,w5,w2,w9,w1],[1,2,5,6,7,8,11,13,18,0]),([w5,w10,w1,w0,w56],[1,2,3,4,5,6,7,11,18,28,106,0]),([0xfe00fc00fe00fc,w5,w2,w9,w1],[1,2,5,7,8,11,13,18,21,28]),([w5,w2,w30,w44,w0],[1,4,5,6,7,8,13,15,16,23,0]),([w172,w11,w5,w2,w0],[1,2,3,4,5,7,8,11,13,15,23,0]),([w90,w11,w5,w30,w0],[1,2,3,5,6,7,13,15,16,21,96]),([w76,w11,w5,w2,w0],[1,2,3,4,5,6,7,8,11,13,15,23,136,0]),([w76,w11,w5,w2,w33],[1,2,3,4,5,6,7,8,15,23,136,0]),([w57,w11,w5,w2,w1],[1,2,3,5,6,7,8,11,13,15,137]),([w21,w5,w2,w62,w0],[1,2,3,4,5,11,12,13,16,23]),([w8,0x2a2a0a0a2a2a0a0a,w3,w1,w0],[1,2,4,5,6,7,13,17,19]),([w10,w1,w22,w4],[1,2,4,5,7,12,18,19,82,111,126,0]),([w41,w2,w22,w4,w15],[1,2,4,5,6,7,8,12,19,23,0]),([w2,w1,w99,w22,w15],[1,2,4,5,6,7,18,19,43,189,0]),([w176,w10,w1,w0,w4],[1,2,3,4,6,9,10,14,18,26]),([0xfa00f800fa00f8,w10,w3,w1,w4],[1,2,3,9,10,11,14,18,19,26])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G4x10_ok : K true s25_T s25_t 3 s25_D3 s25_G4x10 = true := by decide +kernel
noncomputable def s25_D4 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s25_G4x0) (BL s25_G4x1)) (BL s25_G4x2)) (BL s25_G4x3)) (BL s25_G4x4)) (BL s25_G4x5)) (BN (BN (BL s25_G4x6) (BN (BL s25_G4x7) (BL s25_G4x8))) (BN (BL s25_G4x9) (BL s25_G4x10))))
theorem s25_I4 : LevelNT true s25_T 4 s25_D4 := (LN (LN (LN (LN (LN (LN (LL s25_B s25_W s25_I3 s25_G4x0_ok) (LL s25_B s25_W s25_I3 s25_G4x1_ok)) (LL s25_B s25_W s25_I3 s25_G4x2_ok)) (LL s25_B s25_W s25_I3 s25_G4x3_ok)) (LL s25_B s25_W s25_I3 s25_G4x4_ok)) (LL s25_B s25_W s25_I3 s25_G4x5_ok)) (LN (LN (LL s25_B s25_W s25_I3 s25_G4x6_ok) (LN (LL s25_B s25_W s25_I3 s25_G4x7_ok) (LL s25_B s25_W s25_I3 s25_G4x8_ok))) (LN (LL s25_B s25_W s25_I3 s25_G4x9_ok) (LL s25_B s25_W s25_I3 s25_G4x10_ok))))
noncomputable def s25_G5x0 : List StP := [([w7,w14,w5,w1,w0,w4],[1,2,3,4,6,7,10,14,17,26,29,31,48,82,99,0]),([w7,w14,w5,w1,w0],[1,2,3,4,5,9,11,13,15,17,82,100,162,195,0]),([w7,w2,0xb8b8b8b8b8b8b8b8,w1,w0,w4],[1,3,6,7,8,10,14,16,23,29,32,0]),([w20,w47,w3,w1,w0,w4],[2,3,4,5,6,8,9,10,14,20,33,40,85]),([w145,w2,w3,w140,w0,w4],[1,2,3,4,8,9,12,14,17,20,38,0]),([w20,w7,w2,w140,w0,w4],[2,4,6,8,9,12,14,19,20,26,31]),([w20,w68,w3,w1,w0,w4],[1,2,3,4,5,7,9,10,16,25,29,33,38,85]),([0x202020202020202,w2,w3,w88,w0,w4],[1,3,5,6,7,10,12,16,18,23,25,0]),([w20,w7,w2,w88,w0,w4],[1,5,7,8,12,18,19,26,29,32]),([w2,w3,w88,w12,w0,w4],[1,4,5,6,7,10,16,18,23,25]),([w20,w2,w1,w22,w4],[1,2,4,5,6,7,8,12,14,17,19,81,104,111,133,0]),([w20,w7,w47,w1,w0,w4],[1,2,4,5,7,8,11,14,21,33]),([w2,w3,w1,w43,w4],[1,9,10,16,21,22,24,25,27,31,80,84,164,183,0]),([w7,0x3a3a3a3a3a3a3a3a,w2,w3,w0,w4],[1,3,4,6,7,8,9,14,23,24,31,32,0]),([w5,w2,w3,w1,w33,w4],[1,2,3,4,5,6,7,14,17,34,81,82,102,0]),([w8,w5,w27,w3,w1,w0],[1,2,3,5,6,7,9,11,12,13,15,19,23,80,82,92,0]),([w8,w5,w3,w1,w12,w0],[2,3,4,5,6,7,11,12,13,15,17,20,23,25,79,0]),([w8,w61,w5,w3,w1,w0],[1,2,3,5,6,9,11,12,13,15,17,19,32]),([w8,w7,w5,w3,w1,w0],[2,3,4,5,6,7,9,11,12,13,15,20,32,79,82,0]),([w5,w2,w3,w1,w22,w4],[1,2,4,5,6,7,12,17,19,34,81,82,0]),([w68,w5,w3,w1,w0,w4],[1,2,3,4,5,9,10,17,25,29,34,79]),([w47,w5,w3,w1,w0,w4],[1,2,3,4,5,7,10,14,21,34,79,0]),([w5,w2,w3,w1,w0,0xff88ff00ff88ff00],[1,2,3,4,5,6,8,9,11,13,15,17,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x0_ok : K true s25_T s25_t 4 s25_D4 s25_G5x0 = true := by decide +kernel
noncomputable def s25_G5x1 : List StP := [([w5,w2,w3,w1,w33],[1,2,3,4,5,8,9,11,15,17,21,82,94,102,0]),([w5,w2,w3,w1,w0,w43],[1,3,4,5,6,11,12,13,16,17,24,86,0]),([w5,w2,w3,w1,w43],[1,4,5,6,9,11,12,13,16,17,22,24,80,183,0]),([w5,w2,w3,w1,w22],[1,2,4,5,6,8,9,15,17,19,34,82,116,117,133,0]),([w68,w5,w3,w1,w0],[1,2,3,4,5,8,9,11,13,16,17,78,79,88,216,0]),([w7,w47,w5,w3,w1,w0],[1,2,3,4,5,6,7,8,9,11,13,32,78,162]),([w47,w5,w3,w1,w0],[1,2,3,4,5,8,9,11,13,21,78,79,217,0]),([w8,w184,w3,w1,w0,w4],[1,2,4,5,6,9,10,12,15,19,20,22,80,81]),([w8,w2,w3,w1,w22,w4],[2,5,6,9,12,14,15,20,22,23,27,30,81,90,111,0]),([w8,w184,w3,w1,w0],[1,2,4,5,8,9,12,13,15,20,21,22,80,90,223]),([w8,w2,w3,w1,w22],[1,2,4,5,6,8,9,12,15,17,20,22,90,111,116,117,133,0]),([0xaa80aa80aa80aa80,w2,w3,w1,w22,w4],[1,2,4,5,6,7,8,14,17,44,75,84,104,0]),([w144,w2,w3,w1,w22,w4],[1,2,4,5,6,7,8,12,17,19,55,256,0]),([w41,w2,w3,w22,w4],[1,2,3,4,5,6,7,8,14,17,19,49,84,104,225,258,0]),([w2,w3,w1,w34,w123,w4],[1,3,5,7,10,12,16,21,24,51,81,178,0]),([w2,w3,w34,w123,w4],[2,3,4,5,7,10,12,14,16,17,20,30,132,146,154,260,263,0]),([0xf000f0c0f000f0c,w2,w3,w1,w34,w4],[1,2,3,7,8,10,11,14,21,50,146])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x1_ok : K true s25_T s25_t 4 s25_D4 s25_G5x1 = true := by decide +kernel
noncomputable def s25_G5x2 : List StP := [([w25,w2,w3,w1,w34,w4],[2,3,4,5,8,9,10,11,12,17,20,21,38]),([w36,w2,w3,w1,w34,w4],[1,2,3,4,5,7,8,10,11,14,21,40]),([w5,w2,w3,w1,w34],[1,2,3,4,5,8,9,11,13,15,21,79,82,102,0]),([w78,w2,w3,w1,w34,w4],[1,2,3,4,5,7,8,10,12,21,64,0]),([0xaa002200aa0022,w2,w3,w1,w34,w4],[1,2,3,4,5,7,8,10,12,17,55,81,190,245,0]),([w2,w3,0xf000f0c0f000f0c0,w1,w34,w4],[1,3,4,5,7,10,12,16,17,24,51,132]),([w89,w2,w3,w1,w34,w4],[1,2,3,7,8,10,11,14,21,50,0]),([w89,w2,w3,w34,w4],[1,2,3,4,5,7,8,9,10,14,17,132,139,146,264,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x2_ok : K true s25_T s25_t 4 s25_D4 s25_G5x2 = true := by decide +kernel
noncomputable def s25_G5x3 : List StP := [([w11,w5,w2,w1,w0,w15],[1,2,3,4,5,6,7,8,10,14,48,82,91,0]),([w5,w2,w3,w1,w0,0xff22ff00ff22ff00],[1,2,3,5,6,7,11,12,13,17,18,19,41,0]),([w57,w5,w2,w3,w1],[1,2,3,5,6,8,9,11,13,15,19,88,137,148,0]),([w5,w2,w3,w104,w1,w0],[1,2,3,4,5,6,7,8,9,15,78,110,0]),([w5,w2,w104,w1,w0],[1,2,3,4,5,6,7,8,11,13,15,17,80,88,110,0]),([w5,w2,w3,w1,w0,0xff0aff00ff0aff00],[1,2,3,4,5,6,7,8,11,13,15,17,86,88]),([w2,w3,w1,w179,w0,w4],[1,2,3,7,10,14,16,17,22,25,78,0]),([w8,w119,w2,w3,w1,w0],[1,2,3,5,6,7,8,9,12,15,22]),([w8,0xf000fa00f000fa,w2,w3,w1,w0],[1,2,3,5,6,7,8,12,15,17,22,92,93,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x3_ok : K true s25_T s25_t 4 s25_D4 s25_G5x3 = true := by decide +kernel
noncomputable def s25_G5x4 : List StP := [([0x2222202022222020,w2,w3,w1,w0,w4],[1,2,4,5,7,8,10,12,14,17,19,21]),([0x2020222220202222,w2,w3,w1,w0,w4],[2,3,6,8,9,12,14,20,22,25,31]),([w52,w5,w2,w9,w1,w0],[1,2,3,4,5,6,7,8,12,13,34,82,89,208,0]),([w57,w5,w2,w3,w1,w4],[1,2,3,5,6,7,10,11,14,34,83,88,137,0]),([w181,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,10,16,17,23,25,78,81,88]),([w176,w5,w2,w3,w1,w0],[1,2,3,5,6,8,9,11,13,15,19,78,0]),([w57,w5,w2,w3,w1,w0],[1,2,3,4,5,6,8,11,13,15,17,86,88,0]),([w181,w5,w2,w3,w1,w0],[1,2,3,4,5,6,7,11,13,16,17,23,25,78,79,80,88,134,0]),([w8,w119,w2,w1,w0],[1,2,3,5,6,7,8,12,13,15,17,20,22,93,95,110,0]),([w8,w2,w3,w1,w179,w0],[1,2,3,6,9,13,15,20,22,25,0]),([0x202aaaa0202aaaa,w2,w3,w1,w0,w4],[1,2,5,7,10,15,16,21,22,27,78,80]),([w2,w3,0xeeeeececeeeeecec,w1,w0,w4],[1,2,3,4,5,6,8,9,12,14,16,17,29,78,79]),([0x88888a8a88888a8a,w2,w3,w1,w0,w4],[1,2,3,4,5,6,8,9,10,14,0]),([w37,w2,w3,0xccffccfcccffccfc,w1,w4],[1,2,3,6,8,9,10,11,12,14,27,63,79,83,115,148,265,0]),([0x33003000330030,w37,w2,w3,w1,w4],[1,2,3,6,8,9,10,11,14,27,65,191]),([w2,w3,0xececeeeeececeeee,w1,w0,w4],[1,2,3,4,5,8,9,10,16,25,78]),([w120,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,14,45,83,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x4_ok : K true s25_T s25_t 4 s25_D4 s25_G5x4 = true := by decide +kernel
noncomputable def s25_G5x5 : List StP := [([0x7777707077777070,w2,w3,w1,w0,w4],[1,2,3,6,8,9,10,11,14,27]),([w66,w14,w2,w1,w0,w4],[1,2,3,5,8,9,10,14,17,27,29,0]),([w37,w14,w2,w3,w1,w4],[1,2,3,5,6,8,9,10,14,27,29,0]),([0x8f8f88888f8f8888,w2,w3,w1,w0,w4],[1,2,3,4,6,7,8,9,10,12,14,34,83]),([w14,w2,w32,w1,w0,w4],[1,2,3,4,5,6,7,8,9,14,29,0]),([w2,w3,w122,w1,w0,w15],[1,3,4,5,6,8,9,10,12,35,82,0]),([w37,w20,w2,w3,w1,w4],[2,3,6,8,9,10,12,14,19,20,31,33]),([w20,w2,w32,w1,w0,w4],[1,2,3,5,6,7,8,10,12,14,22,33,78]),([w103,w2,w9,w1,w0,w4],[1,2,3,4,5,6,7,10,12,16,18,39,80,87,123,0]),([w66,w5,w2,w3,w1,w0],[1,2,3,5,6,8,9,13,15,27,78,0]),([w11,w2,w9,w1,w0],[1,2,3,4,5,6,7,8,11,12,16,18,80,82,161,0]),([w5,w10,w3,w9,w1,w0],[1,2,3,4,5,7,9,12,13,35,78,82,87,114]),([w8,w2,w3,w1,w59,w0],[1,2,3,4,5,9,10,12,17,20,22,25]),([0xffc00000ffc0,w2,w3,w1,w22,w4],[1,2,3,4,5,6,8,14,17,19,30,62,84,104,111]),([0x3f0000003f0000,w2,w3,w1,w22,w4],[1,2,4,5,6,7,8,14,17,19,62,81,158,189,0]),([0xff003000ff0030,w7,w2,w3,w1,w4],[1,2,3,6,7,8,9,10,11,14,19,32]),([0xaa00a000aa00a0,w37,w2,w3,w1,w4],[1,2,3,5,6,7,8,10,11,27,55,181,190,0]),([w37,w2,0xcc00cc0ccc00cc0c,w3,w1,w4],[1,2,3,6,7,8,9,10,11,12,14,27,65,83,115])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x5_ok : K true s25_T s25_t 4 s25_D4 s25_G5x5 = true := by decide +kernel
noncomputable def s25_G5x6 : List StP := [([w20,w66,w2,w1,w0,w4],[2,3,6,8,9,10,12,14,19,20,31,33,78]),([w11,w2,w9,w1,w0,w4],[1,2,3,4,5,6,7,8,12,14,34,80,81,82,89,114,166,0]),([w10,w3,w9,w1,w0,w4],[1,2,3,4,5,7,9,10,12,14,29,35,79,82,87,114]),([w37,w5,w2,w3,w1],[1,2,3,5,6,8,9,11,13,15,27,79,88,115,148,0]),([w5,w2,w3,w32,w1,w0],[1,2,3,4,5,6,7,8,9,15,48,78,0]),([w5,w2,w32,w1,w0],[1,2,3,4,5,6,7,8,11,13,15,17,80,110,129,214,0]),([w8,w2,w3,w32,w1,w0],[1,2,3,4,5,6,7,8,9,12,15]),([w8,w2,w32,w1,w0],[1,2,3,4,5,6,7,8,12,13,15,17,20,22,80,129]),([w2,w3,w1,w99,w22,w4],[1,2,4,5,6,7,8,14,17,19,71,81,84,104,133,0]),([w2,w3,w1,w22,w4,0xffffffc0ffffffc0],[1,2,4,6,7,8,14,17,19,30,44,71,259]),([w37,0xaa00aa0aaa00aa0a,w2,w3,w1,w4],[1,2,3,5,6,7,8,10,11,25,64,83,115,248]),([0xcc00c000cc00c0,w37,w2,w3,w1,w4],[1,2,3,5,6,7,8,9,10,14,18,27,63]),([w120,w2,w32,w1,w0,w4],[1,2,3,4,5,6,7,8,10,14,45,0]),([0x2020222220202222,w2,w32,w1,w0,w4],[1,2,3,5,6,7,8,10,12,14,20,22,33])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x6_ok : K true s25_T s25_t 4 s25_D4 s25_G5x6 = true := by decide +kernel
noncomputable def s25_G5x7 : List StP := [([w2,w3,w1,0xf2f22222f2f22222,w0,w4],[2,4,5,8,9,10,14,19,26,30,32]),([0x2222f2f22222f2f2,w2,w3,w1,w0,w4],[1,2,3,5,8,9,10,12,17,19]),([w2,w9,w1,w63,w0,w4],[1,2,3,4,5,6,7,10,11,18,37,80,89,0]),([w70,w2,w9,w1,w0,w4],[1,2,3,4,5,6,7,10,11,12,18,36,80]),([w5,w2,w30,w3,w0,w4],[1,2,3,4,5,6,7,9,12,34,81,82,96,0]),([w2,w3,w178,w1,w0,w4],[1,2,3,4,5,6,7,9,10,11,18,78,80,82,0]),([0x7070f0f07070f0f0,w5,w2,w3,w1,w0],[1,2,4,5,6,7,8,9,11,13,15]),([w5,w2,w9,w1,w63,w0],[1,2,3,4,5,6,7,8,11,13,17,18,37,89,0]),([w5,w2,w30,w3,w1,w0],[1,2,3,5,6,7,8,9,11,13,15,39,78,80,82,0]),([w5,w2,w30,w3,w0],[1,2,3,4,5,6,8,9,11,15,21,82,96,0]),([w11,w5,w2,w1,w44,w0],[1,3,5,6,7,8,11,13,15,16,17,18,23,91,0]),([w11,w5,w2,w1,w63,w0],[1,3,4,5,6,7,8,11,13,15,16,17,18,80,94,0]),([w182,w5,w2,w1,w0],[1,2,4,5,6,8,9,11,13,15,17,19,80,82,255,0]),([w5,w2,w3,w178,w1,w0],[1,2,3,4,5,6,7,9,11,13,18,80,82,0]),([w2,0xc0c0eaeac0c0eaea,w3,w1,w0,w4],[1,2,5,6,9,10,14,18,20,22,23,27,41,78,81]),([w8,0x3030b0b03030b0b0,w2,w3,w1,w0],[1,2,4,6,7,8,11,12,15,17]),([w8,w2,0xc0c0eaeac0c0eaea,w3,w1,w0],[1,2,4,5,6,9,12,13,15,17,18,20,22,41,78,80,122]),([0x8080aaaa8080aaaa,w2,w3,w1,w0,w4],[1,2,5,7,10,15,18,20,21,22,27,78,80]),([0x8a8a0a0a8a8a0a0a,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,11,14]),([w90,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,14,40,81,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x7_ok : K true s25_T s25_t 4 s25_D4 s25_G5x7 = true := by decide +kernel
noncomputable def s25_G5x8 : List StP := [([w80,w2,w3,w1,w0,0xffff2222ffff2222],[1,4,5,7,9,12,14,19,26,72,161,0]),([0x222200002222,w2,w3,w122,w1,w0],[3,6,9,10,12,20,22,31,35,0]),([w2,0xb3b3a0a0b3b3a0a0,w3,w1,w0,w4],[1,2,4,6,7,8,11,14,17,19]),([w2,w3,0xcece0a0acece0a0a,w1,w0,w4],[1,2,3,4,6,7,8,12,14,17,31]),([0xa0acece0a0acece,w2,w3,w1,w0,w4],[1,2,3,4,7,8,10,11,14,21,81]),([w52,w2,w9,w1,w0],[1,2,3,4,5,6,7,11,12,13,16,18,80,82,161,166]),([w149,w5,w2,w3,w1,w0],[1,2,4,5,6,7,8,9,11,15,26]),([w5,w2,w3,w79,w0],[1,2,3,4,5,8,9,11,13,15,21,79,82,96,139,0]),([w11,w5,w2,w9,w1,w0],[1,3,4,5,7,82,89,114,167,0]),([w5,w10,w9,w1,w0],[1,2,3,4,5,6,7,11,12,13,18,82,87,114,0]),([w5,w2,w102,w9,w1,w0],[1,2,3,4,5,6,7,11,12,13,16,18,23,89,0]),([w103,w5,w2,w9,w1,w0],[1,2,3,4,5,6,7,11,12,13,16,18,39,87,0]),([w11,w5,w2,w44,w0],[1,3,4,5,6,7,8,11,13,15,16,18,23,82,96,134,0]),([w23,0x3333aaaa3333aaaa,w2,w3,w1,w0],[1,3,6,7,9,12,13,14,19,35,78]),([w2,w3,w19,0xf0f0aaaaf0f0aaaa,w1,w0],[4,7,10,12,14,21,22,26,30,36,78]),([0xc0cfcfc0c0cfcfc,w2,w3,w19,w0,w4],[1,2,3,5,7,10,14,16,17,30,77]),([w7,w2,w67,w1,w0,w15],[1,2,4,7,8,10,12,14,16,18,21,0]),([w2,w3,w67,w1,w0,w15],[1,2,3,4,6,7,8,9,10,12,14,16,69,0]),([w80,w148,w2,w3,w1,w0],[1,4,5,6,7,9,13,19,35,78,90]),([w80,w10,w3,w1,w0,w4],[1,2,3,4,6,7,9,10,12,14,19,26,31,87,0]),([0xa0a08080a0a08080,w10,w3,w1,w0,w4],[1,2,3,4,5,7,9,10,11,18,25,26,53,82,99,0]),([0x5050707050507070,w10,w3,w1,w0,w4],[1,2,3,4,5,7,9,10,11,18,19,25,26,58,79,87,0]),([w90,w2,w3,w79,w0,w4],[1,2,3,4,5,7,8,10,14,21,40,0]),([w48,w75,w2,w3,w1,w0],[1,2,4,5,6,7,8,13,16,17,22,24,36,78,93])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x8_ok : K true s25_T s25_t 4 s25_D4 s25_G5x8 = true := by decide +kernel
noncomputable def s25_G5x9 : List StP := [([w2,w3,0xdfdfccccdfdfcccc,w1,w0,w4],[1,2,3,4,5,6,8,9,14,25,78]),([0x5f5f4c4c5f5f4c4c,w2,w3,w1,w0,w4],[1,2,5,7,8,10,11,15,17,22,27,39,78]),([w36,w149,w2,w3,w0,w4],[1,2,4,5,6,7,8,11,14,17,19,40]),([w36,w2,w3,w79,w0,w4],[1,2,3,5,7,8,10,11,14,21]),([w5,w10,w9,w1,w0,w4],[1,2,3,4,5,6,7,10,12,26,34,82]),([w5,w2,w9,w1,w0,w29],[1,2,3,4,5,6,7,8,11,12,13,17,27,89,0]),([w51,w5,w2,w9,w1,w0],[1,3,4,5,7,10,11,12,16,17,18,27]),([w10,w9,w1,w0,w4],[1,2,3,4,5,6,7,10,11,12,18,26,82,87,114,209,0]),([w2,w102,w9,w1,w0,w4],[1,2,3,4,5,6,7,10,11,12,16,18,23,89,0]),([w11,w5,w2,w44,w0,w4],[1,3,4,5,6,7,8,10,14,23,34,0]),([w11,w2,w1,w63,w0,w4],[1,3,4,6,7,8,10,11,14,16,17,80,94,0]),([w11,w70,w2,w1,w0,w4],[1,3,4,5,6,7,8,10,11,16,17,25,80]),([w11,w5,w2,w1,w0,w29],[1,3,4,5,6,7,11,13,15,16,17,18,27,94,0]),([w51,w11,w5,w2,w1,w0],[1,2,3,4,5,6,7,8,10,11,14,17,27]),([w5,w2,w3,w79,w1,w0],[1,2,3,5,6,7,8,9,11,13,15,52,0]),([w70,w5,w2,w9,w1,w0],[1,2,3,4,5,6,7,11,12,13,16,18,36]),([w11,w70,w5,w2,w1,w0],[1,2,3,4,5,6,7,8,11,13,16,17,25,80]),([w8,0x3f3f00003f3f0000,w2,w3,w1,w0],[1,2,5,7,10,12,13,15,20,21,22,27,80,140]),([w8,w149,w2,w3,w1,w0],[1,2,4,5,6,7,8,12,15,17])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x9_ok : K true s25_T s25_t 4 s25_D4 s25_G5x9 = true := by decide +kernel
noncomputable def s25_G5x10 : List StP := [([w14,w5,w3,w19,w1,w0],[2,3,4,5,6,9,10,11,14,26,30,52,82,0]),([w14,w48,w5,w3,w1,w0],[1,2,3,4,5,6,9,11,13,15,16,37,82,86,0]),([w7,w14,w2,w19,w0,w4],[2,3,4,5,6,8,9,10,14,16,23,29,30,32,0]),([w14,w105,w3,w1,w0,w4],[1,3,4,5,6,8,9,10,14,24,29,78,79]),([w14,0xaaaa0a0aaaaa0a0a,w3,w1,w0,w4],[1,2,3,4,5,6,9,10,14,16,29,78,79]),([w20,w7,w2,w19,w0,w4],[2,3,5,6,7,8,10,12,14,16,22,30,32,0]),([w7,w147,w2,w3,w0,w4],[1,2,3,4,5,6,8,9,10,18,22,25,27,81]),([0xa0a0ececa0a0ecec,w2,w3,w1,w0,w4],[3,4,7,8,10,12,16,17,20,31,81,0]),([w8,w70,w5,w3,w1,w0],[1,2,3,4,5,6,7,9,11,12,13,15,25,80]),([w5,w2,w3,w19,w12,w0],[2,3,4,5,6,7,8,10,12,16,19,22,23,30,0]),([w2,0xaeae0c0caeae0c0c,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,10,12,17,78,80]),([w69,w5,w3,w1,w0],[1,2,4,5,6,9,11,13,15,17,22,78,80,82,156,0]),([w75,w5,w3,w1,w0],[4,5,6,9,11,13,17,20,22,24,25,78,80,82,88,172,0]),([w7,w48,w5,w2,w3,w0],[1,2,3,4,5,6,7,8,9,12,13,16,22,32,96,0]),([w21,w48,w5,w2,w3,w0],[1,2,3,4,5,6,7,8,9,11,12,13,16,50,86,156,0]),([w21,w121,w5,w2,w3,w0],[1,2,3,5,6,7,8,9,11,13,15,24,50,88,172,0]),([w8,w2,w3,w19,w12,w0],[2,5,6,7,8,10,14,16,19,23,25,30]),([w8,0xc0caeae0c0caeae,w2,w3,w1,w0],[1,4,6,7,8,9,11,12,13,15,20,22]),([w7,w75,w2,w3,w0,w4],[1,2,3,5,6,8,9,10,12,18,20,22,25,27,81,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x10_ok : K true s25_T s25_t 4 s25_D4 s25_G5x10 = true := by decide +kernel
noncomputable def s25_G5x11 : List StP := [([w14,w5,w3,w1,w0,w29],[1,2,3,4,5,6,9,11,13,18,19,25,82,86,0]),([w2,w3,0xececa0a0ececa0a0,w1,w0,w4],[1,3,4,9,11,12,16,17,24,26]),([w7,w2,w3,0xf5f50000f5f50000,w0,w4],[2,3,5,6,8,9,10,14,16,22,27,30,32]),([w5,w2,w3,w44,w0,w4],[1,3,4,5,7,8,10,14,23,34,81,0]),([w5,w2,w183,w1,w0],[1,4,5,6,7,11,13,15,16,17,19,24,80,82,122,140,215]),([w11,w5,w2,w30,w0],[1,2,3,4,5,6,7,8,11,13,15,16,21,82,96,134,0]),([w5,w2,0xc4c4ccccc4c4cccc,w1,w0],[1,4,5,6,7,11,13,15,16,17,19,24,80,82,88,122,0]),([w8,w13,w7,w2,w3,w0],[1,2,3,5,6,7,8,9,12,13,15,19,24,90]),([w8,w2,w183,w1,w0],[1,4,5,6,7,12,13,15,16,17,20,22,24,80,90,122,140]),([w8,w2,w143,w1,w0],[1,4,5,6,7,12,13,15,16,17,20,22,24,90,93,103,122,0]),([w8,w2,w3,w126,w12,w0],[1,2,4,6,7,8,11,13,15,16,17,25]),([w7,0x3f3f30303f3f3030,w2,w3,w0,w4],[1,3,4,5,6,7,8,9,14,24,60,81,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x11_ok : K true s25_T s25_t 4 s25_D4 s25_G5x11 = true := by decide +kernel
noncomputable def s25_G5x12 : List StP := [([w20,w146,w3,w1,w0,w4],[2,3,4,6,9,10,11,12,14,15,19,20,26,33,85]),([w20,w10,w3,w1,w0,w4],[2,3,5,9,10,12,14,20,22,26,33,45,79,85,0]),([w25,w10,w3,w1,w0,w4],[2,3,4,5,9,10,11,18,20,25,26,45,53,79,82,0]),([w36,w148,w3,w1,w0,w4],[1,2,3,4,6,7,8,9,10,12,14,16,40,81]),([w36,w10,w3,w1,w0,w4],[1,2,3,4,5,7,9,10,11,14,18,26,58,79,82,0]),([w2,w9,w1,w12,w0,w4],[1,2,3,4,5,6,7,10,12,17,18,23,29,35,84,87,123]),([w8,w11,w5,w3,w1,w0],[3,5,6,8,9,12,15,20,22,57,78,79,82,91,92,0]),([w148,w5,w3,w1,w0],[3,5,6,8,9,11,12,13,17,20,22,78,79,80,128]),([w146,w5,w3,w1,w0],[1,2,3,4,5,6,9,11,13,15,17,78,80,155]),([w21,w124,w5,w2,w3,w0],[1,2,3,4,5,6,7,8,9,11,13,15,35,94,128,137]),([w21,w80,w5,w2,w3,w0],[1,2,3,5,6,7,8,9,11,12,13,18,19,41,89,155]),([w7,w11,w5,w2,w1,w0],[1,2,3,4,5,6,7,8,11,13,15,16,21,82,88,91,0]),([w11,w5,w2,w1,w33],[1,2,3,4,5,6,7,8,11,15,16,17,21,82,94,102,0]),([w10,w27,w1,w0,w4],[1,2,3,4,5,7,10,11,12,18,19,26,82,87,99,126,0]),([w7,w10,w3,w1,w0,w4],[1,2,3,4,7,9,10,11,14,18,32,35,79,82,0]),([w7,w10,w2,w1,w0,w4],[1,2,3,4,5,6,7,8,10,17,18,26,39,45,87,95,0]),([w7,0xaaaa2222aaaa2222,w2,w1,w0,w4],[1,2,3,4,5,6,7,8,10,11,12,16,33,83,91,95])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x12_ok : K true s25_T s25_t 4 s25_D4 s25_G5x12 = true := by decide +kernel
noncomputable def s25_G5x13 : List StP := [([w2,w3,w1,0xf8f88888f8f88888,w0,w4],[1,2,3,4,9,10,14,16,25,26,29,52]),([w2,w9,w1,0xfefefcfcfefefcfc,w0,w4],[1,2,3,4,5,6,7,10,12,17,18,23,80,87,89,123,0]),([w2,w55,w3,w1,w0,w4],[1,2,3,4,6,8,9,10,11,14,19,78,81,85,0]),([w5,w2,w3,w1,w60,w0],[1,2,3,4,5,6,9,10,12,16,68,78,0]),([w8,w2,w3,w1,w60,w0],[1,3,4,5,6,9,12,16,24,25]),([w8,0x3030101030301010,w2,w3,w1,w0],[1,3,4,5,6,7,8,12,13,15,16,17,24]),([w8,w180,w2,w3,w1,w0],[1,2,3,6,8,9,12,13,15,20,22,43,110,0]),([0xa0a08080a0a0808,w10,w3,w1,w0,w4],[1,2,3,4,5,7,9,10,11,14,18,26,58,82,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x13_ok : K true s25_T s25_t 4 s25_D4 s25_G5x13 = true := by decide +kernel
noncomputable def s25_G5x14 : List StP := [([w14,w5,w9,w1,w0],[1,2,3,4,5,6,9,11,13,15,18,28,82,87,91,98,0]),([w52,w2,w92,w1,w0,w4],[1,2,3,4,6,8,9,10,12,14,16,17,31,84,105]),([w52,w7,w25,w2,w0,w4],[2,3,4,5,6,7,8,11,12,16,17,20,21,38,81,0]),([w52,w2,w98,w1,w0,w4],[1,2,3,4,6,7,8,10,11,13,14,17,21,83]),([w52,w36,w7,w2,w0,w4],[1,2,3,6,7,8,11,14,16,17,19,21,31,83]),([0x3b3b0a0a3b3b0a0a,w2,w3,w1,w0,w4],[1,2,4,5,6,9,13,14,18,19,26]),([w8,w5,w3,w9,w1,w0],[2,3,5,6,7,9,12,15,20,22,28,78,79,82,0]),([w8,w5,w9,w1,w0],[2,3,5,6,7,11,12,13,15,17,20,22,80,82,87,92,0]),([w52,w7,w5,w2,w1,w0],[1,2,3,4,5,6,7,8,11,13,15,16,17,21,82,88,91]),([w5,w2,w97,w3,w1,w0],[1,2,3,5,6,9,11,12,13,16,18]),([w5,w2,w27,w9,w1,w0],[1,2,3,4,5,6,7,8,11,12,13,18,23,82,89,0]),([w61,w5,w2,w9,w1,w0],[1,2,3,4,5,6,8,9,11,12,13,17,18,19]),([w7,w5,w2,w9,w1,w0],[1,2,3,4,5,6,7,8,11,12,13,18,39,43,80,87,0]),([w5,w2,w3,w102,w1,w0],[1,2,3,4,5,6,7,9,11,12,13,16,18,23,80,86,0]),([0xe0e0c0c0e0e0c0c,w5,w2,w9,w1,w0],[1,2,3,4,5,6,7,8,11,12,13,17,18,39]),([w5,w2,w3,0xd0d0f0f0d0d0f0f0,w1,w0],[1,2,3,5,6,7,9,11,12,13,16,18]),([w5,w2,w3,w62,w1,w0],[1,3,4,5,6,9,12,16,24,78,147,0]),([w5,w2,w62,w1,w0],[1,3,4,5,6,9,11,12,13,16,17,24,80,147,0]),([w5,w2,w3,0xdcdcfcfcdcdcfcfc,w1,w0],[1,3,5,6,7,11,12,13,16,17,19,24,78,0]),([w2,w3,w1,0xfcfcdcdcfcfcdcdc,w0,w4],[2,3,6,9,16,20,22,25,31]),([w8,w2,w97,w3,w1,w0],[1,2,3,5,6,9,12,13,14,15,18,0]),([w2,w3,w96,w12,w0,w4],[5,6,7,10,16,19,23,24,25,30])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x14_ok : K true s25_T s25_t 4 s25_D4 s25_G5x14 = true := by decide +kernel
noncomputable def s25_G5x15 : List StP := [([w14,w5,w3,w1,w63,w0],[1,2,3,4,5,6,9,11,13,15,18,19,37,82,86,0]),([w121,w14,w5,w3,w1,w0],[1,2,3,4,5,6,9,11,13,15,18,36,82,0]),([w70,w14,w5,w3,w1,w0],[1,2,3,4,5,6,9,11,13,15,16,19,36,82,0]),([w69,w20,w3,w1,w0,w4],[2,6,9,10,11,12,14,16,20,22,27,33,81,0]),([w2,w3,0xddddd0d0ddddd0d0,w1,w0,w4],[1,3,5,6,7,9,10,11,12,16,18,19]),([w48,w2,w3,w12,w0,w4],[2,3,6,7,8,9,10,11,14,16,19,25,81,0]),([w147,w2,w3,w12,w0,w4],[1,2,5,6,7,10,12,22,23,27]),([w8,w5,w3,w1,w63,w0],[1,3,4,5,6,7,8,9,11,12,13,15,73,92,0]),([w5,w2,w3,w177,w0],[1,3,4,5,9,11,13,15,16,23,24,79,82,88,134,154,0]),([w5,w2,w3,w44,w0],[1,3,4,5,9,11,13,15,16,23,24,82,88,134,0]),([w48,w5,w2,w3,w12,w0],[1,2,3,4,6,7,8,12,13,16,19,22,23,82,0]),([w48,w5,w2,w3,w0,w16],[1,2,3,6,7,8,11,12,13,16,23,34,86,156,0]),([w21,w5,w2,w3,w63,w0],[1,2,4,5,6,7,8,9,11,13,15,24,86,0]),([w121,w7,w5,w2,w3,w0],[1,2,3,4,5,6,7,8,9,13,15,19,22,24,82,0]),([0xc0caeae0c0caeae,w2,w3,w1,w0,w4],[1,2,8,9,10,11,14,19,21,22,78]),([w8,w2,w3,w1,0xf3f30000f3f30000,w0],[1,5,7,8,10,12,14,19,20,21,22]),([w8,w39,w3,w1,w125,w0],[1,2,3,6,7,8,12,15,17,22,24,36,92,0]),([w8,w7,w2,w3,w125,w0],[1,2,3,4,5,6,7,8,9,12,13,15,24,90]),([w8,w21,w2,w3,w125,w0],[1,2,3,5,7,8,12,13,15,17,24,50,93,0]),([w8,w7,w2,w3,w126,w0],[1,2,3,6,7,8,9,11,12,13,15,16,22,32,79]),([w69,w2,w3,w12,w0,w4],[1,2,3,5,6,7,8,10,14,17,22,27,0]),([0x808aaaa0808aaaa,w2,w3,w1,w0,w4],[1,2,5,8,9,10,15,21,22,27,78,80]),([w69,w7,w2,w3,w0,w4],[1,2,3,5,6,7,8,9,10,14,16,22,27,32,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x15_ok : K true s25_T s25_t 4 s25_D4 s25_G5x15 = true := by decide +kernel
noncomputable def s25_G5x16 : List StP := [([w13,0x7070707070707070,w2,w3,w0,w4],[1,2,3,4,5,6,7,8,9,10,11,12,18,19,81]),([w51,w14,w5,w3,w1,w0],[1,2,3,4,5,6,9,10,11,14,15,19,26]),([w13,w14,w5,w3,w1,w0],[1,3,4,5,6,9,11,13,24,25,34,82,0]),([w13,w7,w14,w2,w0,w4],[1,2,3,5,6,7,8,9,14,18,19,23,29,81,0]),([w13,w20,w7,w2,w0,w4],[1,2,3,4,5,6,7,8,12,14,18,19,22,0]),([0x2f2f22222f2f2222,w2,w3,w1,w0,w4],[1,4,5,6,9,10,12,16,18,19,33,81,0]),([w11,w5,w2,w30,w0,w4],[1,3,4,5,6,7,8,10,14,21,34,82,96,0]),([w7,w5,w2,w3,w19,w0],[2,3,4,5,6,7,8,9,10,12,16,22,30,32,79,0]),([w13,w7,w5,w2,w3,w0],[1,2,3,4,5,6,7,8,9,13,15,19,22,24,82,0]),([w11,w5,w2,w30,w1,w0],[1,2,3,5,6,7,8,11,13,15,16,21,39,82,91,0]),([w5,w2,0xaeae0c0caeae0c0c,w3,w1,w0],[1,2,3,4,5,6,7,8,11,12,13,17,80,82]),([w2,w3,w126,w12,w0,w4],[1,2,3,4,6,7,8,10,11,14,16,23,25]),([w8,w7,w2,w3,w19,w0],[2,3,4,5,6,7,8,9,10,12,14,16,22,30,32,79])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x16_ok : K true s25_T s25_t 4 s25_D4 s25_G5x16 = true := by decide +kernel
noncomputable def s25_G5x17 : List StP := [([w14,w5,w9,w1,w0,w4],[1,2,3,4,5,6,7,10,11,14,26,29,34,82,87]),([w5,w10,w3,w1,w0],[1,2,3,4,5,6,9,11,13,15,18,78,79,82,87,194,0]),([0x8888f8f88888f8f8,w2,w3,w1,w0,w4],[1,3,5,7,10,14,16,17,24,27]),([w2,w3,w62,w1,w0,w4],[1,3,4,5,6,9,16,24,25]),([w2,w62,w1,w0,w4],[1,3,4,9,10,16,21,24,25,31,80,84,147,0]),([w2,w3,w1,0xfdfdccccfdfdcccc,w0,w4],[1,2,3,4,5,6,9,14,16,25,78]),([w2,w3,w1,0xf5f5c4c4f5f5c4c4,w0,w4],[2,5,7,10,11,14,18,21,22,27,30,78]),([w2,w27,w9,w1,w0,w4],[1,2,3,4,5,6,7,8,10,11,12,18,23,89,126,0]),([w61,w2,w9,w1,w0,w4],[1,2,3,4,5,6,9,10,12,17,18,19]),([w7,w2,w9,w1,w0,w4],[1,2,3,4,5,6,7,8,10,12,18,39,43,83,87,99,123,0]),([0xe0e0c0c0e0e0c0c,w2,w9,w1,w0,w4],[1,2,3,4,5,6,7,10,11,12,17,18,39]),([w8,w11,w5,w1,w0],[3,5,6,7,8,11,12,13,15,17,20,22,25,80,91,167,210,0]),([w2,w3,0xdcdcfcfcdcdcfcfc,w1,w0,w4],[1,3,5,6,7,9,16,19,24,25]),([w5,w2,w9,w1,w12,w0],[1,2,3,4,5,6,7,8,11,12,13,17,18,23,35,80,87,0]),([w5,w2,w9,w1,0xfefefcfcfefefcfc,w0],[1,2,3,4,5,6,7,8,11,12,13,17,18,23,87,89,0]),([w5,w2,w55,w3,w1,w0],[1,2,3,4,5,6,7,8,9,11,13,15,19,78,79,80,86,96,0]),([w8,0x3030000030300000,w2,w3,w1,w0],[2,5,6,8,9,10,12,13,14,18,19,30]),([w8,w2,0xc0c0e0e0c0c0e0e0,w3,w1,w0],[1,2,3,5,6,7,12,15,16,17,18,20,78,0]),([w2,w3,w1,w59,w0,w15],[1,3,4,5,6,8,9,10,12,16,35,0]),([w2,w97,w3,w12,w0,w4],[1,4,5,6,7,16,17,18,25,60]),([w7,w10,w1,w0,w4],[1,2,3,4,7,10,11,14,18,26,82,95,99,126,0]),([w2,w3,0xceceeeeececeeeee,w1,w0,w4],[1,2,3,4,5,8,9,10,14,16,78]),([w2,w3,0xeeeececeeeeecece,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,12,14,16,29,78,79])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x17_ok : K true s25_T s25_t 4 s25_D4 s25_G5x17 = true := by decide +kernel
noncomputable def s25_G5x18 : List StP := [([w11,w5,w2,w1,w33,w4],[1,3,4,5,6,7,8,14,21,23,34,82,102,0]),([w124,w5,w2,w3,w0,w16],[1,2,3,4,7,8,13,15,20,23,35,86,94,128,0]),([w80,w5,w2,w3,w0,w16],[1,2,4,6,7,8,12,13,18,19,20,23,41,86,89,155,0]),([w11,w5,w2,w1,w12,w0],[1,2,3,4,5,6,7,8,11,13,15,16,17,91,0]),([w8,w2,w3,w1,0xfcfcdcdcfcfcdcdc,w0],[1,2,3,5,6,9,12,15,16,20,22,25]),([w10,w2,w27,w1,w0,w4],[1,2,3,4,5,6,7,8,10,18,19,45,82,87,103,0]),([w10,w3,w1,w12,w0,w4],[1,2,3,4,7,9,10,18,25,26,31,49,79,99,0]),([w7,0x3030fcfc3030fcfc,w2,w1,w0,w4],[1,3,6,7,8,10,11,12,14,16,23,81])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x18_ok : K true s25_T s25_t 4 s25_D4 s25_G5x18 = true := by decide +kernel
noncomputable def s25_G5x19 : List StP := [([0x202222202022222,w2,w3,w1,w0,w4],[2,3,6,9,11,14,16,20,22,25]),([0x2222020222220202,w2,w3,w1,w0,w4],[1,3,5,6,7,9,10,12,14,16,17,19,24]),([w2,w92,w1,w0,w4,w15],[1,2,3,4,5,8,9,10,12,14,17,35,45,84]),([w7,w25,w2,w0,w4,w15],[2,3,4,5,6,7,8,10,11,12,18,20,38,39,81,0]),([w2,w98,w1,w0,w4,w15],[1,2,3,4,5,6,7,8,10,14,43,83,0]),([w36,w7,w2,w0,w4,w15],[1,2,3,4,5,6,7,8,10,11,14,18,19,39,0]),([w5,w2,w27,w1,w0,w15],[1,2,3,4,5,6,7,8,10,11,12,13,18,23,82,0]),([w7,w5,w2,w1,w0,w15],[1,2,3,4,5,6,7,8,10,11,12,18,39,68,80,0]),([w5,w2,w3,w96,w1,w0],[2,3,5,6,7,9,10,11,12,16,18,30]),([w5,w2,w3,w139,w1,w0],[1,3,5,6,7,12,13,16,17,24,27,78,0]),([w124,w2,w3,w1,w0,w101],[1,3,4,5,6,7,9,11,13,17,18,94,128,0]),([w103,w5,w2,w3,w1,w0],[1,3,4,5,6,7,8,9,11,12,13,16,19,24,78,79,0]),([w180,w2,w3,w1,w0,w4],[1,2,3,6,7,8,9,10,12,14,22,43,78,83,0]),([w8,w2,w3,w67,w1,w0],[1,2,3,5,6,9,12,13,15,20,22,26,129]),([w2,w1,w22,w4,w15],[1,2,4,5,6,7,8,12,17,18,19,81,111,158,0]),([0x8a8aaaaa8a8aaaaa,w2,w3,w1,w0,w4],[1,2,3,4,5,7,8,10,14,17,78,80]),([0x2020aaaa2020aaaa,w2,w3,w1,w0,w4],[2,5,7,8,10,12,20,21,22,27,30,78,80]),([w10,w3,w1,0xfafaf8f8fafaf8f8,w0,w4],[1,2,3,4,5,9,10,11,14,18,19,26,53,79,87,99,0]),([0xa0a2a2a0a0a2a2a,w2,w3,w1,w0,w4],[1,2,4,5,6,7,9,10,11,14,18,22]),([0x2a2a0a0a2a2a0a0a,w2,w3,w1,w0,w4],[1,2,4,5,6,7,9,10,11,18,19,0]),([w175,w2,w3,w1,w0,w4],[1,3,4,5,6,9,10,16,24,25,29,84,0]),([0x8888a8a88888a8a8,w2,w3,w1,w0,w4],[1,3,4,5,9,10,15,16,17,24,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x19_ok : K true s25_T s25_t 4 s25_D4 s25_G5x19 = true := by decide +kernel
noncomputable def s25_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL (s25_G5x0 ++ s25_G5x1)) (BL s25_G5x2)) (BN (BL s25_G5x3) (BL s25_G5x4))) (BN (BL s25_G5x5) (BL s25_G5x6))) (BL s25_G5x7)) (BN (BL s25_G5x8) (BL s25_G5x9))) (BN (BN (BN (BL s25_G5x10) (BL s25_G5x11)) (BN (BN (BL s25_G5x12) (BL s25_G5x13)) (BL s25_G5x14))) (BN (BN (BL s25_G5x15) (BL s25_G5x16)) (BN (BL s25_G5x17) (BN (BL s25_G5x18) (BL s25_G5x19))))))
theorem s25_I5 : LevelNT true s25_T 5 s25_D5 := (LN (LN (LN (LN (LN (LN (LA (LL s25_B s25_W s25_I4 s25_G5x0_ok) (LL s25_B s25_W s25_I4 s25_G5x1_ok)) (LL s25_B s25_W s25_I4 s25_G5x2_ok)) (LN (LL s25_B s25_W s25_I4 s25_G5x3_ok) (LL s25_B s25_W s25_I4 s25_G5x4_ok))) (LN (LL s25_B s25_W s25_I4 s25_G5x5_ok) (LL s25_B s25_W s25_I4 s25_G5x6_ok))) (LL s25_B s25_W s25_I4 s25_G5x7_ok)) (LN (LL s25_B s25_W s25_I4 s25_G5x8_ok) (LL s25_B s25_W s25_I4 s25_G5x9_ok))) (LN (LN (LN (LL s25_B s25_W s25_I4 s25_G5x10_ok) (LL s25_B s25_W s25_I4 s25_G5x11_ok)) (LN (LN (LL s25_B s25_W s25_I4 s25_G5x12_ok) (LL s25_B s25_W s25_I4 s25_G5x13_ok)) (LL s25_B s25_W s25_I4 s25_G5x14_ok))) (LN (LN (LL s25_B s25_W s25_I4 s25_G5x15_ok) (LL s25_B s25_W s25_I4 s25_G5x16_ok)) (LN (LL s25_B s25_W s25_I4 s25_G5x17_ok) (LN (LL s25_B s25_W s25_I4 s25_G5x18_ok) (LL s25_B s25_W s25_I4 s25_G5x19_ok))))))
noncomputable def s25_G6x0 : List StP := [([0x7070707070707070,w2,w3,w1,w0,w4],[1,2,3,4,8,9,10,11,14,21,78,79,80,81,84,85,97,112,151,0]),([w14,w5,w3,w1,w0,w4],[1,2,3,4,5,6,9,10,11,14,25,26,29,34,78,79,82,86,0]),([w14,w5,w3,w1,w0],[1,2,3,4,5,6,8,9,11,13,78,79,82,86,0]),([w7,w14,w2,w1,w0,w4],[1,2,3,4,5,6,8,9,10,14,17,21,25,26,32,78,81,83,95,97,113,196,0]),([w145,w20,w2,w3,w1,w0,w4],[2,3,4,6,8,9,10,11,12,19,20,25,33,83,84,100,0]),([w145,w2,w3,w1,w0,w4],[1,2,3,4,8,9,10,14,17,19,20,21,25,31,79,80,84,85,97,105,112,197]),([w20,w2,w3,w1,w140,w0,w4],[1,2,3,5,8,9,10,12,14,17,19,20,33,78,81,83,84,0]),([0x202020202020202,w20,w2,w3,w1,w0,w4],[1,3,4,5,7,9,10,12,14,16,17,19,24,33,83,84,97,0]),([w20,w2,w3,w88,w1,w0,w4],[1,3,5,6,9,10,12,16,18,19,20,25,33,78,81,83,84,0]),([w2,w3,w88,w1,w0,w4],[1,2,3,8,9,10,18,19,21,22,25,31,78,79,80,81,84,85,119,198,0]),([w20,w2,w27,w1,w0,w4],[1,2,3,4,5,6,7,8,10,11,12,14,17,18,19,21,26,78,81,83,103,104,113,119,120,0]),([w20,w2,w3,w1,w12,w0,w4],[1,3,4,5,7,9,10,12,14,16,17,24,33,49,78,83,84,113,0]),([w20,w7,w2,w3,w1,w0,w4],[2,3,4,6,8,9,10,12,14,20,31,59,78,81,83,84,0]),([w20,w7,w2,w1,w0,w4],[1,2,3,4,5,6,7,8,10,11,12,14,21,26,32,33,78,81,83,95,97,113,0]),([w25,w2,w3,w92,w1,w0,w4],[1,3,4,5,6,9,11,16,17,18,20,25,38,78,81,83,84]),([w2,w3,w92,w1,w0,w4],[1,3,4,6,9,16,17,24,25,31,78,79,80,81,83,84,85,100,105,0]),([0x4c4c4c4c4c4c4c4c,w25,w2,w3,w1,w0,w4],[2,4,6,8,9,11,14,17,19,20,25,38,78,81,83,84,105]),([w25,w2,w3,w12,w0,w4],[1,3,4,5,6,7,9,10,11,16,17,19,20,24,25,27,78,81,83,84,100,120,165,0]),([w7,w25,w2,w3,w0,w4],[1,2,3,4,5,6,8,9,10,11,20,21,25,27,32,38,78,81,83,84,97,204,0]),([w2,w3,w98,w1,w0,w4],[1,2,3,4,6,8,9,10,11,14,21,78,79,80,81,83,84,85,97,112,153,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x0_ok : K true s25_T s25_t 5 s25_D5 s25_G6x0 = true := by decide +kernel
noncomputable def s25_G6x1 : List StP := [([w36,w7,w2,w3,w0,w4],[1,2,3,4,6,8,9,10,11,14,19,21,27,31,32,78,81,83,84,97,207,0]),([w8,w5,w3,w1,w0],[2,3,5,6,9,10,11,12,15,17,20,22,78,79,80,82,92,127,0]),([w5,w2,w27,w3,w1,w0,w4],[1,2,3,4,5,6,7,9,10,11,12,19,23,34,79,80,81,82,86,0]),([w5,w2,w3,w1,w12,w0,w4],[1,2,3,4,5,6,7,10,11,12,17,23,34,78,79,80,81,83,88,0]),([w61,w5,w2,w3,w1,w0,w4],[1,2,3,4,5,6,9,10,11,12,17,19,32,34,79,80,81,0]),([w7,w5,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,9,10,11,12,32,34,78,79,80,81,83,84,0]),([w5,w2,w27,w3,w1,w0],[1,2,3,4,5,6,8,9,10,11,12,18,19,21,23,78,80,82,86,88,116,117,119,130,141,0]),([w5,w2,w3,w1,w12,w0],[1,3,4,5,6,7,9,10,11,12,16,17,23,24,78,80,82,86,88,100,130,141,142,143,0]),([w61,w5,w2,w3,w1,w0],[1,2,3,4,5,6,8,9,10,11,12,17,19,32,78,80,82,86,88,117,120,130,143,144,0]),([w7,w5,w2,w3,w1,w0],[1,2,3,4,5,6,8,9,10,11,12,21,32,78,80,82,86,88,97,117,141,143,145,0]),([w8,w2,w27,w3,w1,w0,w4],[1,2,3,5,6,9,10,12,14,15,20,22,23,27,78,79,81,90,103,127,0]),([w8,w2,w3,w1,w12,w0,w4],[1,2,3,4,5,6,7,10,14,15,17,20,23,25,79,83,93,0]),([w8,w61,w2,w3,w1,w0,w4],[1,2,3,5,6,9,10,12,14,15,17,19,20,22,32,79,81,90,0]),([w8,w7,w2,w3,w1,w0,w4],[1,2,3,4,5,6,9,10,12,14,15,20,32,79,81,83,84,95,0]),([w8,w2,w27,w3,w1,w0],[1,2,3,4,5,6,8,9,10,12,15,18,20,21,22,23,78,79,90,92,93,103,116,117,119,127,144,145,0]),([w8,w2,w3,w1,w12,w0],[1,3,4,5,6,7,9,10,12,15,16,17,20,23,24,25,78,79,90,92,93,100,142,143,144,145,0]),([w8,w61,w2,w3,w1,w0],[1,2,3,4,5,6,8,9,10,12,15,17,20,22,32,78,79,90,92,93,116,120,130,142,144,0]),([w8,w7,w2,w3,w1,w0],[1,2,3,4,5,6,8,9,10,12,15,20,21,32,78,79,90,92,93,95,97,116,141,142,145,0]),([w184,w2,w3,w1,w0,w4],[1,2,5,8,9,10,11,18,21,22,27,31,78,79,80,81,84,85,119,224,0]),([w2,w3,w1,w22,w4],[1,2,4,6,8,9,11,14,17,19,81,84,104,133,177,191,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x1_ok : K true s25_T s25_t 5 s25_D5 s25_G6x1 = true := by decide +kernel
noncomputable def s25_G6x2 : List StP := [([w68,w2,w3,w1,w0,w4],[1,3,4,5,9,10,16,17,24,25,78,79,80,81,83,84,85,100,105,227,0]),([0xa2a2a2a2a2a2a2a2,w2,w3,w1,w0,w4],[1,2,5,7,8,9,10,11,12,17,22,27,32,78,79,80,81,83,85,120,231]),([w7,w47,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,14,32,78,81,83,84,0]),([w47,w2,w3,w1,w0,w4],[1,2,3,4,5,8,9,10,14,21,78,79,80,81,83,84,85,97,112,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x2_ok : K true s25_T s25_t 5 s25_D5 s25_G6x2 = true := by decide +kernel
noncomputable def s25_G6x3 : List StP := [([w2,w3,w1,w34,w4],[1,2,3,4,8,9,10,11,14,21,79,81,102,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x3_ok : K true s25_T s25_t 5 s25_D5 s25_G6x3 = true := by decide +kernel
noncomputable def s25_G6x4 : List StP := [([w23,w2,w97,w3,w1,w0,w4],[1,2,3,5,6,7,9,13,16,18,19,25,26,80,83,84,103])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x4_ok : K true s25_T s25_t 5 s25_D5 s25_G6x4 = true := by decide +kernel
noncomputable def s25_G6x5 : List StP := [([w2,w3,w1,w59,w0,w4],[1,2,3,4,9,10,11,14,16,21,78,79,80,81,83,84,85,118,230,0]),([w23,w146,w2,w3,w1,w0,w4],[2,3,5,6,9,10,13,14,18,26,27,30,78,79,80,81,90]),([w66,w2,w3,w1,w0,w4],[1,2,3,6,8,9,10,11,14,21,27,78,79,81,83,85,247,0]),([w37,w2,w3,w1,w4],[1,2,3,6,8,9,10,11,14,27,79,83,148,180,0]),([w2,w3,w32,w1,w0,w4],[1,2,3,4,6,8,9,11,14,78,79,80,81,83,84,85,95,110,129,182,0]),([w2,w32,w1,w0,w4],[1,2,3,4,7,8,10,11,14,21,80,83,95,110,129,182,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x5_ok : K true s25_T s25_t 5 s25_D5 s25_G6x5 = true := by decide +kernel
noncomputable def s25_G6x6 : List StP := [([0x3f3f00003f3f0000,w2,w3,w1,w0,w4],[1,2,4,9,10,11,13,14,18,19,21,24,26,78,79,80,81,84,85,226,0]),([w149,w2,w3,w1,w0,w4],[1,2,3,4,8,9,11,14,21,26,78,79,80,81,84,85,95,240,0]),([w2,w3,w79,w1,w0,w4],[1,2,3,8,9,10,11,14,21,78,79,81,84,85,96,132,139,0]),([w2,w3,w79,w0,w4],[1,2,3,4,8,9,10,11,14,21,79,81,84,96,132,139,0]),([w69,w2,w3,w19,w1,w0,w4],[1,2,4,5,6,9,10,14,22,27,30,37,78,79,80,83,84,93]),([w2,w3,w19,w1,w60,w0,w4],[1,2,3,4,5,6,9,10,14,16,18,25,30,37,79,81,83,84])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x6_ok : K true s25_T s25_t 5 s25_D5 s25_G6x6 = true := by decide +kernel
noncomputable def s25_G6x7 : List StP := [([w51,w14,w2,w3,w1,w0,w4],[1,2,3,4,5,6,8,9,10,14,16,26,27,29,36,78,79,81,0]),([w13,w14,w2,w3,w1,w0,w4],[1,2,3,4,5,6,8,9,10,14,24,25,29,36,81,83,0]),([w51,w20,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,12,14,16,19,26,33,36,79,0]),([w13,w20,w2,w3,w1,w0,w4],[2,3,4,6,8,9,10,11,12,14,20,22,24,33,36,81,83,0]),([w25,w2,w3,w1,w0,w4,0xffffa0a0ffffa0a0],[1,2,3,4,6,7,8,10,11,14,17,20,25,27,38,79,80,84]),([w5,w2,w3,w19,w1,w0],[2,3,4,5,8,9,10,11,12,16,21,22,30,37,52,78,79,80,82,83,86,101,213,0]),([w8,w2,w3,w19,w1,w0],[2,3,4,5,8,9,10,12,14,16,20,21,22,30,78,79,80,83,90,92,101,220,0]),([w7,w2,w3,w19,w0,w4],[1,2,3,4,6,8,9,10,11,14,16,21,22,30,32,56,79,81,83,84,95,236,0]),([0xc0ccccc0c0ccccc,w2,w3,w19,w1,w0,w4],[2,4,6,8,9,10,11,14,16,19,30,37,79,81,83,84,118])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x7_ok : K true s25_T s25_t 5 s25_D5 s25_G6x7 = true := by decide +kernel
noncomputable def s25_G6x8 : List StP := [([w14,w2,w3,w1,w0,w4,w29],[1,2,3,4,5,6,8,9,10,14,24,27,29,37,78,79,81,151,0]),([w20,w2,w3,w1,w0,w4,w29],[2,3,4,5,6,8,9,10,11,12,14,19,20,24,33,37,79,81,113,0]),([w147,w25,w2,w3,w1,w0,w4],[2,4,5,6,7,8,10,11,12,17,20,22,27,38,79,84]),([w2,w3,w1,0xf5f50000f5f50000,w0,w4],[1,2,8,9,10,11,14,16,21,22,27,30,78,79,80,81,83,84,85,101,125,206,0]),([w5,w2,w3,w1,w63,w0,w4],[1,3,4,5,6,7,8,9,10,11,14,34,78,79,80,83,84,86,0]),([w70,w5,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,9,10,11,12,34,78,79,80,83,84,0]),([w5,w2,w3,w1,w0,w29],[1,2,3,4,5,6,8,9,10,11,12,17,24,27,78,79,80,82,84,86,109,115,121,0]),([w8,w13,w2,w3,w1,w0],[1,2,3,4,5,6,8,9,10,12,15,17,20,22,24,78,79,80,84,90,92,93,108,221,0]),([w8,w2,w3,w126,w1,w0],[1,2,3,6,8,9,10,11,12,15,16,17,20,22,37,78,79,90,92,93,101,175,0]),([w2,w3,w1,0xf3f30000f3f30000,w0,w4],[1,2,4,7,8,9,10,11,14,19,21,78,79,80,81,83,85,233,0]),([w2,w3,w177,w0,w4],[1,3,4,9,10,11,12,14,16,17,24,79,81,83,146,154,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x8_ok : K true s25_T s25_t 5 s25_D5 s25_G6x8 = true := by decide +kernel
noncomputable def s25_G6x9 : List StP := [([w20,w2,w3,w1,w0,w4,0xffff2222ffff2222],[1,2,3,4,5,7,8,9,10,12,14,19,26,33,79,80,91,0]),([w11,w2,w1,w0,w4],[1,3,4,7,8,10,11,14,16,21,80,81,91,94,261]),([w5,w2,w127,w3,w1,w0],[1,2,3,4,5,6,8,9,10,11,12,16,17,26,34,35,78,79,80,82,86,88,107,169,0]),([w11,w5,w2,w1,w0],[1,2,3,4,5,6,7,8,10,11,15,16,17,80,82,89,91,94,0]),([w8,w2,w127,w3,w1,w0],[1,2,3,4,5,6,8,9,10,12,15,16,17,20,22,26,78,79,80,90,92,93,107,218,0]),([0x3030000030300000,w2,w3,w1,w0,w4],[1,3,4,8,9,10,11,14,16,19,21,24,26,30,78,80,84,85,118,234,0]),([w10,w3,w1,w0,w4],[1,2,3,4,9,10,11,14,18,26,79,82,87,99,179,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x9_ok : K true s25_T s25_t 5 s25_D5 s25_G6x9 = true := by decide +kernel
noncomputable def s25_G6x10 : List StP := [([w80,w20,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,12,19,26,33,79,80,82,87,0]),([0x222200002222,w20,w2,w3,w1,w0,w4],[2,3,8,9,10,12,14,20,22,26,31,33,79,80,87,98,0]),([w20,w23,w2,w3,w1,w0,w4],[2,3,5,6,8,9,10,12,13,14,20,22,26,27,30,33,78,79,80,0]),([w36,w23,w2,w3,w1,w0,w4],[1,2,3,4,6,7,8,10,11,13,14,17,18,27,31,40,80,83,0]),([w11,w5,w2,w3,w1,w0,w4],[1,3,4,5,6,7,8,9,14,34,78,79,80,81,82,86,89,91,0]),([w52,w5,w2,w3,w1,w0],[1,2,3,4,5,6,8,9,10,11,12,16,34,78,79,80,82,86,87,88,91,170,0]),([w23,w5,w2,w3,w1,w0],[2,3,5,8,9,10,11,12,13,18,21,27,30,41,78,79,80,81,82,86,88,98,212,0]),([w5,w2,w3,w9,w1,w0],[1,2,3,4,5,6,8,9,11,12,18,35,78,79,80,82,86,87,88,89,94,0]),([w5,w2,w9,w1,w0],[1,2,3,4,5,6,7,8,10,11,12,17,18,80,87,89,94,0]),([w8,w2,w3,0xcccceeeecccceeee,w1,w0],[1,2,3,4,5,6,8,9,10,12,15,17,18,20,22,41,78,79,90,92,93,98,174,0]),([w7,w2,w3,w67,w1,w0,w4],[1,2,3,4,5,6,7,8,9,12,14,17,32,79,81,83,84,0]),([w2,w3,w67,w1,w0,w4],[1,2,3,4,5,8,9,10,11,21,25,26,43,78,79,80,81,83,84,85,235,0]),([w52,w7,w2,w1,w0,w4],[1,2,3,4,6,7,8,10,11,14,16,17,21,80,81,83,91,95,131,178,0]),([w7,w23,w2,w3,w1,w0,w4],[1,2,3,4,6,7,8,9,11,14,17,18,39,72,79,80,83,84,131]),([w2,w3,w96,w1,w0,w4],[1,3,4,9,10,11,14,16,21,22,24,30,78,79,81,84,85,118,242,0]),([w2,w3,w139,w1,w0,w4],[1,3,6,7,9,11,14,16,17,24,26,27,78,79,81,84,85,250,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x10_ok : K true s25_T s25_t 5 s25_D5 s25_G6x10 = true := by decide +kernel
noncomputable def s25_G6x11 : List StP := [([w14,w2,w3,w19,w1,w0,w4],[2,3,4,5,6,8,9,10,14,16,25,26,29,30,37,81,83,84,0]),([w20,w2,w3,w19,w1,w0,w4],[2,3,4,5,6,7,8,9,10,12,14,16,22,26,30,33,37,78,84,0]),([w48,w2,w3,w1,w0,w4],[1,2,3,8,9,10,14,16,21,22,25,27,31,80,81,84,85,101,125,164,0]),([w147,w2,w3,w1,w0,w4],[1,2,8,9,10,21,22,24,25,27,31,78,79,80,81,83,84,85,108,203,0]),([w70,w2,w3,w1,w0,w4],[1,2,3,4,8,9,10,16,19,21,25,31,36,78,79,80,81,84,85,121,138,0]),([w51,w5,w2,w3,w1,w0],[1,2,3,4,5,6,8,9,11,12,16,17,26,27,78,79,80,82,83,86,109,121,171,0]),([w13,w5,w2,w3,w1,w0],[1,2,3,4,5,6,8,9,10,11,12,17,22,24,34,36,78,79,80,82,84,86,88,108,173,0]),([w48,w5,w2,w3,w1,w0],[1,2,3,4,5,6,8,9,10,11,12,16,17,22,37,80,82,86,88,101,138,0]),([w5,w2,w3,w1,w63,w0],[1,2,3,4,5,6,8,9,10,11,15,17,19,24,37,78,79,80,82,86,88,109,138,0]),([w121,w5,w2,w3,w1,w0],[1,2,3,4,5,6,8,9,10,11,15,17,22,24,36,80,82,86,88,108,109,0]),([w70,w5,w2,w3,w1,w0],[1,2,3,4,5,6,8,9,10,11,12,16,17,19,36,78,79,80,82,86,88,109,121,138,0]),([w2,w3,w126,w1,w0,w4],[1,2,3,8,9,10,11,14,16,21,22,37,78,79,81,84,85,101,125,175,0]),([w8,w2,w3,w1,w125,w0],[1,2,3,5,6,8,9,10,12,15,17,20,22,24,36,78,79,90,92,93,108,0]),([w2,w3,w19,w12,w0,w4],[1,2,3,4,6,7,8,9,10,11,14,16,17,19,22,25,30,79,81,83,84,229,0]),([w13,w7,w2,w3,w0,w4],[1,2,3,4,6,8,9,10,11,12,14,19,21,22,24,79,81,83,84,95,237,0]),([w69,w2,w3,w1,w0,w4],[1,2,5,8,9,10,14,16,21,22,27,78,79,80,81,83,84,85,93,101,125,0]),([w105,w2,w3,w1,w0,w4],[1,2,3,4,5,6,8,9,10,11,17,24,44,78,79,81,83,85,109,181,0]),([0xaaaa0a0aaaaa0a0a,w2,w3,w1,w0,w4],[1,2,3,4,5,8,9,10,11,16,21,31,78,79,81,84,85,88,121,249,0]),([w75,w2,w3,w1,w0,w4],[1,2,5,8,9,10,12,20,21,22,24,25,27,78,79,80,81,83,84,85,108,252,0]),([w2,w183,w1,w0,w4],[1,4,7,10,11,14,16,19,21,24,80,81,83,103,122,140,253,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x11_ok : K true s25_T s25_t 5 s25_D5 s25_G6x11 = true := by decide +kernel
noncomputable def s25_G6x12 : List StP := [([w20,w2,w3,w122,w1,w0,w4],[2,3,6,8,9,10,12,20,22,26,31,33,79,80,184,0]),([w2,w3,w122,w1,w0,w4],[1,2,3,4,8,9,10,12,16,21,31,78,80,81,83,84,85,107,184,201,0]),([w52,w25,w2,w3,w1,w0,w4],[2,3,4,5,6,8,9,10,11,13,16,20,25,38,81,83,84,105,0]),([w23,w25,w2,w3,w1,w0,w4],[2,3,4,5,6,7,8,10,11,13,17,18,20,25,27,38,80,84,0]),([w52,w36,w2,w3,w1,w0,w4],[1,2,3,4,6,7,8,9,10,11,13,14,16,31,40,81,83,153,0]),([w5,w2,w3,w9,w1,w0,w4],[1,2,3,4,5,6,7,9,12,34,78,79,80,81,87,0]),([w5,w2,w9,w1,w0,w4],[1,2,3,4,5,7,10,11,12,21,34,80,81,87,89,0]),([w2,w3,w9,w1,w0,w4],[1,2,3,4,6,8,9,12,14,18,29,31,35,78,79,80,81,82,83,84,85,87,89,123,0]),([w2,w9,w1,w0,w4],[1,2,3,4,5,7,10,11,12,18,21,80,87,89,123,0]),([w2,w3,0xcccceeeecccceeee,w1,w0,w4],[1,2,3,4,6,8,9,10,11,14,17,18,41,78,79,80,81,83,84,85,90,98,124,174]),([w8,w2,0xcccc4444cccc4444,w3,w1,w0],[1,2,3,4,6,8,9,10,12,15,16,17,20,22,35,78,79,82,90,92,93,107,222,0]),([w23,w2,w3,w1,w12,w0,w4],[1,2,3,4,5,6,7,8,9,10,13,17,18,23,25,79,80,83,84,0]),([w7,w2,w3,w1,w0,w4,0xffff3030ffff3030],[1,2,3,6,7,8,9,10,11,14,19,32,79,80,81,83,84,95,112,0]),([w2,w97,w3,w1,w0,w4],[1,3,5,9,11,14,16,19,21,24,26,27,78,79,80,81,84,85,103,246,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x12_ok : K true s25_T s25_t 5 s25_D5 s25_G6x12 = true := by decide +kernel
noncomputable def s25_G6x13 : List StP := [([0x7777000077770000,w2,w3,w1,w0,w4],[1,2,3,4,7,8,9,10,11,14,18,19,21,78,80,81,83,84,85,98,124,193]),([w80,w2,w3,w1,w0,w4],[1,2,3,4,7,8,9,10,12,14,18,19,21,31,80,82,83,84,85,89,98,124,200]),([w25,w2,w127,w3,w1,w0,w4],[2,3,4,5,6,8,9,10,11,12,16,17,20,25,35,38,81,83,84,0]),([w36,w2,w127,w3,w1,w0,w4],[1,2,3,4,5,6,8,9,10,11,15,16,26,35,40,78,81,83,0]),([w11,w5,w2,w1,w0,w4],[1,3,4,5,7,8,10,11,14,21,34,80,82,89,91,94,0]),([w124,w5,w2,w3,w1,w0],[1,2,3,4,5,6,8,9,10,11,15,16,17,35,80,82,86,88,94,107,0]),([w80,w5,w2,w3,w1,w0],[1,2,3,4,5,6,7,8,9,10,11,12,17,18,19,41,80,82,86,88,89,98,0]),([w11,w5,w2,w3,w1,w0],[1,2,3,4,5,6,8,9,11,15,16,41,78,79,80,82,86,88,89,91,94,0]),([w8,w23,w2,w3,w1,w0],[2,3,5,8,9,10,12,13,14,18,20,21,22,27,30,78,79,80,81,92,93,98,219,0]),([w148,w2,w3,w1,w0,w4],[1,2,3,4,5,7,8,9,10,12,16,19,21,78,80,81,83,84,85,107,238,0]),([w10,w2,w3,w1,w0,w4],[1,2,3,4,5,6,8,9,10,18,26,45,78,79,80,81,82,83,84,85,87,89,99,179,0]),([0xaaaa2222aaaa2222,w2,w3,w1,w0,w4],[1,2,3,4,5,6,8,9,10,11,12,16,26,33,78,79,81,83,84,85,91,243,0]),([w146,w2,w3,w1,w0,w4],[1,2,3,4,5,8,9,10,14,18,21,25,78,79,80,81,83,84,85,90,98,124,0]),([w23,w2,w3,w1,w110,w0,w4],[2,3,6,8,9,10,11,13,14,18,19,26,30,80,83,84])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x13_ok : K true s25_T s25_t 5 s25_D5 s25_G6x13 = true := by decide +kernel
noncomputable def s25_G6x14 : List StP := [([w20,w2,w3,w1,w0,w4,w15],[1,2,3,4,5,7,8,9,10,12,14,19,26,74,76,78,79,80,163,0]),([w25,w2,w3,w1,w0,w4,w15],[2,3,4,5,6,8,9,10,11,18,20,25,27,35,38,78,79,81,84,0]),([w36,w2,w3,w1,w0,w4,w15],[1,2,3,4,6,8,9,10,11,14,18,27,31,35,40,78,79,81,83,0]),([w5,w2,w3,w1,w0,w15],[1,2,3,4,5,6,8,9,10,11,12,18,48,78,79,80,81,82,86,87,88,91,211,0]),([w2,w27,w1,w0,w4,w15],[1,2,3,4,5,6,7,8,10,11,12,17,18,19,21,80,81,83,87,103,131,158,0]),([w2,w3,w1,w12,w0,w4,w15],[1,2,3,4,5,7,8,9,10,17,18,25,43,60,79,83,100,118,131,0]),([w7,w2,w3,w1,w0,w4,w15],[1,2,3,4,6,8,9,10,11,14,18,32,35,79,81,83,84,97,0]),([w7,w2,w1,w0,w4,w15],[1,2,3,4,6,7,8,10,11,14,18,21,39,43,80,81,83,87,95,131,0]),([w2,w3,w1,w60,w0,w4],[1,3,4,6,9,10,16,24,25,31,78,79,80,81,83,84,85,118,147,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x14_ok : K true s25_T s25_t 5 s25_D5 s25_G6x14 = true := by decide +kernel
noncomputable def s25_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL (s25_G6x0 ++ (s25_G6x1 ++ s25_G6x2))) (BL s25_G6x3)) (BL s25_G6x4)) (BL s25_G6x5)) (BL [])) (BL s25_G6x6)) (BN (BN (BN (BL s25_G6x7) (BL s25_G6x8)) (BN (BL s25_G6x9) (BL s25_G6x10))) (BN (BL s25_G6x11) (BN (BL s25_G6x12) (BN (BL s25_G6x13) (BL s25_G6x14))))))
theorem s25_I6 : LevelNT true s25_T 6 s25_D6 := (LN (LN (LN (LN (LN (LN (LA (LL s25_B s25_W s25_I5 s25_G6x0_ok) (LA (LL s25_B s25_W s25_I5 s25_G6x1_ok) (LL s25_B s25_W s25_I5 s25_G6x2_ok))) (LL s25_B s25_W s25_I5 s25_G6x3_ok)) (LL s25_B s25_W s25_I5 s25_G6x4_ok)) (LL s25_B s25_W s25_I5 s25_G6x5_ok)) levelEmpty) (LL s25_B s25_W s25_I5 s25_G6x6_ok)) (LN (LN (LN (LL s25_B s25_W s25_I5 s25_G6x7_ok) (LL s25_B s25_W s25_I5 s25_G6x8_ok)) (LN (LL s25_B s25_W s25_I5 s25_G6x9_ok) (LL s25_B s25_W s25_I5 s25_G6x10_ok))) (LN (LL s25_B s25_W s25_I5 s25_G6x11_ok) (LN (LL s25_B s25_W s25_I5 s25_G6x12_ok) (LN (LL s25_B s25_W s25_I5 s25_G6x13_ok) (LL s25_B s25_W s25_I5 s25_G6x14_ok))))))
noncomputable def s25_G7x0 : List StP := [([w14,w2,w3,w1,w0,w4],[1,2,3,4,5,6,8,9,10,14,25,26,29,78,79,81,83,85,151,192,0]),([w20,w2,w3,w1,w0,w4],[1,2,3,4,6,7,8,9,10,12,14,19,26,31,33,78,79,81,83,85,113,199,0]),([w25,w2,w3,w1,w0,w4],[1,2,3,4,5,6,8,9,10,11,17,20,25,27,38,78,79,81,83,84,85,105,202,0]),([w36,w2,w3,w1,w0,w4],[1,2,3,4,8,9,10,11,14,21,27,31,40,78,79,81,83,85,153,205,0]),([w5,w2,w3,w1,w0,w4],[1,2,3,4,5,9,10,11,12,21,34,78,79,80,81,83,85,86,168,0]),([w5,w2,w3,w1,w0],[1,2,3,4,5,6,8,9,10,11,12,17,78,86,168,0]),([w8,w2,w3,w1,w0,w4],[1,2,3,4,5,9,10,12,14,15,20,21,22,78,79,81,83,85,127,176,0]),([w8,w2,w3,w1,w0],[1,2,3,4,5,6,8,9,10,12,14,17,20,22,78,79,127,176,0]),([w2,w27,w3,w1,w0,w4],[1,2,3,4,5,6,8,9,10,11,14,18,19,21,23,78,79,81,83,84,85,104,119,157,177,0]),([w2,w3,w1,w12,w0,w4],[1,3,4,6,7,9,10,16,17,23,24,25,31,78,79,81,83,85,100,157,165,228,0]),([w61,w2,w3,w1,w0,w4],[1,2,3,4,6,8,9,10,11,14,17,19,32,78,79,81,83,85,120,130,232,0]),([w7,w2,w3,w1,w0,w4],[1,2,3,4,6,8,9,10,11,14,21,32,78,79,81,83,84,85,97,112,157,0]),([w2,w127,w3,w1,w0,w4],[1,2,3,4,8,9,10,12,14,16,21,26,31,35,78,79,80,81,83,85,107,159,169,239,0]),([w2,w3,w1,w0,w4,w15],[1,2,3,4,6,8,9,10,11,14,18,35,78,79,81,83,85,87,159,163,241,0]),([w52,w2,w3,w1,w0,w4],[1,2,3,4,6,8,9,10,11,13,14,16,78,79,81,83,85,91,170,244,0]),([w23,w2,w3,w1,w0,w4],[1,2,3,4,7,8,9,10,11,13,14,18,19,21,26,78,79,80,81,83,85,98,124,159,0]),([w2,w3,w19,w1,w0,w4],[1,2,3,4,8,9,10,11,14,16,21,22,30,37,78,79,80,81,83,84,85,101,125,160,0]),([w2,w3,w1,w0,w4,w29],[1,2,3,4,8,9,10,11,14,21,24,27,37,78,79,81,83,85,109,115,180,0]),([w51,w2,w3,w1,w0,w4],[1,2,3,4,5,8,9,10,11,14,16,17,21,27,36,78,79,81,83,84,85,121,160,171,251,0]),([w13,w2,w3,w1,w0,w4],[1,2,3,4,5,8,9,10,11,21,22,24,25,36,78,79,80,81,83,85,108,160,173,254,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G7x0_ok : K true s25_T s25_t 6 s25_D6 s25_G7x0 = true := by decide +kernel
noncomputable def s25_D7 : BTree StP := (BL s25_G7x0)
theorem s25_I7 : LevelNT true s25_T 7 s25_D7 := (LL s25_B s25_W s25_I6 s25_G7x0_ok)
noncomputable def s25_G8x0 : List StP := [([w2,w3,w1,w0,w4],[1,2,3,4,8,9,10,11,14,21,78,85,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G8x0_ok : K true s25_T s25_t 7 s25_D7 s25_G8x0 = true := by decide +kernel
noncomputable def s25_D8 : BTree StP := (BL s25_G8x0)
theorem s25_I8 : LevelNT true s25_T 8 s25_D8 := (LL s25_B s25_W s25_I7 s25_G8x0_ok)
theorem s25_L : LowN true s25_R s25_T 9 := lowSearchT s25_B s25_I8 0 rfl
def s26_T : Nat := 0x7aaafa007aaafa0
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,25,27),(2,1,5),(3,0,8),(4,1,17)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_slice : SliceN true s26_R s26_T (0xcccccccccccccccc,7,[0,2,3,4]) := mkSlice (w := 2) s26_B s19_B s19_L rfl
theorem s26_L : LowN true s26_R s26_T 8 := lowProjected (k := 7) s26_B s26_slice (by decide)
def s27_T : Nat := 0x2aec2aec2aec2aec
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_slice : SliceN true s27_R s27_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3]) := mkSlice (w := 1) s27_B s0_B s0_L rfl
theorem s27_L : LowN true s27_R s27_T 6 := lowProjected (k := 5) s27_B s27_slice (by decide)
def s28_T : Nat := 0xaee0aee0aee0aee
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_Y : ∀ q ∈ s28_Z, SliceN true s28_R s28_T q := by
  intro q h; cases h
def s28_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s28_t : Tabs := (0,6,s28_C.map (mkCut true s28_Z),(RN (RN (RN (RL (2,4)) (RL (6,0))) (RL (5,4))) (RN (RN (RL (2,10)) (RL (11,10))) (RL (5,13)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_W : TabsP true s28_R s28_T s28_t := ⟨cutsGoodT s28_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s28_D2 : BTree StP := BL []
theorem s28_I2 : LevelNT true s28_T 2 s28_D2 := levelEmpty
noncomputable def s28_G3x0 : List StP := [([w2,w3,w1,w0],[1,2,3,4,5,6])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_G3x0_ok : K true s28_T s28_t 2 s28_D2 s28_G3x0 = true := by decide +kernel
noncomputable def s28_D3 : BTree StP := (BL s28_G3x0)
theorem s28_I3 : LevelNT true s28_T 3 s28_D3 := (LL s28_B s28_W s28_I2 s28_G3x0_ok)
theorem s28_L : LowN true s28_R s28_T 4 := lowSearchT s28_B s28_I3 0 rfl
def s29_T : Nat := 0xefe0efe0efe0efe
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_slice : SliceN true s29_R s29_T (0x5555555555555555,3,[1,2,3]) := mkSlice (w := 0) s29_B s6_B s6_L rfl
theorem s29_L : LowN true s29_R s29_T 4 := lowProjected (k := 3) s29_B s29_slice (by decide)
def s30_T : Nat := 0xaeeffec0aeeffec
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,1,17)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4]),(0x3333333333333333,6,[0,3,2,4]),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4]),(0xffff0000ffff0000,4,[0,1,2,3]),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4]),(0x505050505050505,3,[1,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_Y : ∀ q ∈ s30_Z, SliceN true s30_R s30_T q := by
  unfold s30_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s30_B s2_B s2_L rfl,mkSlice (w := 0) s30_B s27_B s27_L rfl,mkSlice (w := 0) s30_B s22_B s22_L rfl,mkSlice (w := 16) s30_B s28_B s28_L rfl,mkSlice (w := 4) s30_B s29_B s29_L rfl,mkSlice (w := 0) s30_B s6_B s6_L rfl,by simp⟩
def s30_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (1,[(3,1,3),(1,2,4)]))) (RL (0,[(3,1,2),(1,0,4)]))) (RN (RL (0,[(1,0,2)])) (RL (1,[(2,1,2)])))) (RN (RN (RL (0,[])) (RL (0,[(2,2,3)]))) (RN (RL (1,[(2,1,3)])) (RL (1,[(3,2,3),(1,1,4)]))))) (RN (RN (RN (RL (2,[])) (RL (0,[(1,2,3)]))) (RN (RL (0,[(0,2,3)])) (RL (1,[(1,2,3)])))) (RN (RN (RL (0,[(0,2,3),(1,0,2)])) (RL (1,[(3,1,2)]))) (RN (RL (1,[(3,1,3)])) (RL (1,[(2,1,3),(2,0,4)])))))) (RN (RN (RN (RN (RL (4,[])) (RL (0,[(0,2,3),(1,0,4)]))) (RN (RL (0,[(1,0,2),(3,2,3)])) (RL (1,[(1,2,3),(0,0,4)])))) (RN (RN (RL (3,[])) (RL (1,[(0,1,2)]))) (RN (RL (1,[(0,1,3)])) (RL (1,[(3,2,3),(2,1,4)]))))) (RN (RN (RN (RL (5,[])) (RL (0,[(2,2,3),(1,0,4)]))) (RN (RL (0,[(3,2,3)])) (RL (1,[(3,2,3)])))) (RN (RN (RL (2,[(1,1,2)])) (RL (1,[(1,1,2)]))) (RN (RL (1,[(1,1,3)])) (RL (1,[(2,1,3),(1,2,4)])))))))
def s30_t : Tabs := (33,44,s30_C.map (mkCut true s30_Z),(RN (RN (RN (RN (RN (RN (RL (5,4)) (RL (9,1))) (RL (15,31))) (RN (RN (RL (18,16)) (RL (12,20))) (RL (23,29)))) (RN (RN (RN (RL (25,24)) (RL (12,0))) (RL (12,4))) (RN (RL (27,26)) (RL (6,28))))) (RN (RN (RN (RN (RL (17,1)) (RL (6,0))) (RL (8,24))) (RN (RN (RL (21,29)) (RL (22,24))) (RL (23,31)))) (RN (RN (RN (RL (8,0)) (RL (22,26))) (RL (14,30))) (RN (RL (5,29)) (RL (2,16)))))) (RN (RN (RN (RN (RN (RL (5,1)) (RL (2,4))) (RL (17,16))) (RN (RN (RL (3,1)) (RL (18,28))) (RL (8,16)))) (RN (RN (RN (RL (6,4)) (RL (18,0))) (RL (18,26))) (RN (RL (22,20)) (RL (12,24))))) (RN (RN (RN (RN (RL (25,29)) (RL (10,26))) (RL (2,24))) (RN (RN (RL (18,24)) (RL (27,29))) (RL (2,26)))) (RN (RN (RN (RL (12,28)) (RL (7,29))) (RL (22,28))) (RN (RL (27,31)) (RL (8,28))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_W : TabsP true s30_R s30_T s30_t := ⟨cutsGoodT s30_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s30_D2 : BTree StP := BL []
theorem s30_I2 : LevelNT true s30_T 2 s30_D2 := levelEmpty
noncomputable def s30_G3x0 : List StP := [([w105,w1,w26,w18],[1,5,15,20,29,34,35]),([w2,w71,w26,w18],[1,2,4,5,15]),([0xffffcc00ffffcc,w2,w1,w18],[1,15,18,20,29,31]),([w2,0xf0f3f0f0f0f3f0f0,w26,w18],[1,2,4,5,15])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_G3x0_ok : K true s30_T s30_t 2 s30_D2 s30_G3x0 = true := by decide +kernel
noncomputable def s30_D3 : BTree StP := (BL s30_G3x0)
theorem s30_I3 : LevelNT true s30_T 3 s30_D3 := (LL s30_B s30_W s30_I2 s30_G3x0_ok)
noncomputable def s30_G4x0 : List StP := [([w105,w1,w0,w18,w4],[1,5,6,7,8,9,12,19,24,0]),([w2,w1,w26,w18,w29],[1,2,3,5,6,7,12,15,20,29,0]),([w2,w1,0xff00f000ff00f000,w18,w4],[1,2,3,4,5,8,21]),([w37,w2,w1,w18,w4],[1,3,5,6,8,9,10,12,20,25]),([w13,w2,w1,w26,w18],[1,4,5,6,9,12,15,29]),([w2,w1,w26,w18,w151],[1,2,4,5,6,9,11,20]),([w31,w2,w1,w26,w18],[1,2,3,4,5,6,9,12,15,18,0]),([0xccffcc00ccffcc,w2,w1,w26,w4],[1,2,4,5,10,12,14,15]),([w2,w1,w26,w18,0xffffffccffffffcc],[1,2,4,5,6,11,0]),([0x33000000330000,w2,w1,w26,w18],[1,2,3,4,5,9,15,18,45,0]),([0xaaaa00aaaaaa00aa,w1,w0,w18,w4],[1,2,3,4,5,7,8]),([w2,0xf0f0fff0f0f0fff0,w0,w18,w4],[1,2,3,4,5,8,11]),([w2,w71,w0,w18,w4],[1,2,4,5,6,7,8,9,20,0]),([w31,w2,w71,w18,w4],[1,2,4,5,7,9,12,18,0]),([w31,w2,0xf000f0f0f000f0f0,w18,w4],[1,2,3,4,5,6,9,18,24]),([w31,w2,w1,0xffcc0000ffcc0000,w18],[1,2,3,4,5,15,24]),([0xffcc0000ffcc,w31,w2,w1,w18],[1,2,3,4,5,6,20,24,40,0]),([0xaaaa0022aaaa0022,w1,w0,w18,w4],[1,2,3,4,5,7,8]),([w2,0xf0f0fffcf0f0fffc,w0,w18,w4],[1,2,3,4,5,8,11]),([w2,0xf0f3f0f0f0f3f0f0,w0,w18,w4],[1,2,4,5,6,7,8,14,20,0]),([w105,w3,w1,w26,w0],[1,5,6,7,9,13,15,17,19,21,0]),([w2,w1,w0,0xffccfcccffccfccc,w4],[1,2,3,4,5,6,7,9,12]),([w2,w1,0xfcccffccfcccffcc,w0,w4],[1,2,3,6,7,8,13,24,44]),([w2,w3,w71,w26,w0],[1,2,4,5,6,7,8,10,15,36,0]),([0xffff0000ffff00,w2,w3,w1,w0],[1,3,8,10,13,14,28,41]),([w93,w2,w3,w71,w0],[1,4,5,6,7,10,15,17,19,28])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_G4x0_ok : K true s30_T s30_t 3 s30_D3 s30_G4x0 = true := by decide +kernel
noncomputable def s30_D4 : BTree StP := (BL s30_G4x0)
theorem s30_I4 : LevelNT true s30_T 4 s30_D4 := (LL s30_B s30_W s30_I3 s30_G4x0_ok)
noncomputable def s30_G5x0 : List StP := [([w2,w1,w0,w18,w16,w4],[1,2,3,4,5,6,8,9,11,12,18,24,43]),([w150,w2,w1,w0,w18,w4],[1,2,3,4,5,6,8,9,11,12,19,24,42,66]),([w2,w1,w0,w18,0xfffcfffcfffcfffc,w4],[1,2,3,4,5,6,8,9,11,12,18,24,34,67]),([0xf0c0f0c0f0c0f0c,w2,w1,w0,w18,w4],[1,2,3,4,5,6,8,9,11,12,19,25,35]),([w2,w1,w26,w0,w18,w4],[1,2,3,4,5,6,7,8,9,12,57,0]),([w2,w1,w26,w18,w4],[1,2,3,4,5,6,8,9,10,11,12,25,51,54,57,0]),([w2,w1,w0,w18,w4,w151],[1,2,3,4,5,6,8,9,11,12,54,0]),([w93,w2,w1,w0,w18,w4],[1,2,3,4,5,8,9,10,11,12,20,51,52,53,58,0]),([w31,w2,w1,w0,w18,w4],[1,2,3,4,5,6,7,8,9,12,18,20,52,0]),([w31,w2,w1,w18,w4],[1,2,3,4,5,6,9,10,12,17,18,20,25,45,51,54,0]),([w2,w1,w0,0xffcc0000ffcc0000,w18,w4],[1,2,3,4,5,6,7,8,9,12,31,45,51,0]),([w2,w1,w0,w18,w4,0xffffffccffffffcc],[1,2,3,4,5,6,8,9,11,12,31,59,0]),([0xffcc0000ffcc,w2,w1,w0,w18,w4],[1,2,3,4,5,6,8,9,11,12,38,45,51,52,53,0]),([0x33000000330000,w2,w1,w0,w18,w4],[1,2,3,4,5,6,7,8,9,12,18,38,52,60,0]),([w2,w3,w1,w0,w64,w4],[1,2,6,7,8,13,14,16,27]),([w2,w186,w1,w0,w4],[1,2,3,5,10,11,12,14,16,21,23,45,46,61]),([w37,w2,w3,w1,w0,w4],[1,2,3,4,5,7,8,10,11,14,19,28,37,46,47,0]),([w2,w3,w1,w0,w187,w4],[1,2,3,6,7,8,9,13,16,22,26,47,73]),([w31,w2,w3,w1,w26,w0],[1,2,3,6,7,8,9,13,15,16,17,18,26,49,0]),([w2,w3,w1,w26,w0,w151],[1,2,6,7,8,9,11,13,16,17,26,0]),([0xaaaa00aaaaaa00aa,w3,w1,w0,w4],[1,2,3,7,10,11,13,14,16,22,23,48,75,0]),([w93,w31,w2,w3,w1,w0],[1,2,3,6,7,9,10,11,15,17,18,19,28,0]),([w31,w2,w3,w71,w0,w4],[1,2,6,7,8,9,11,13,15,16,18,47,0]),([w2,w3,w71,w0,w4],[1,2,7,9,10,13,16,17,19,27,46,48,77,0]),([w31,w2,w3,0xf000f0f0f000f0f0,w0,w4],[1,2,3,4,6,7,8,9,13,15,18,22,46,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_G5x0_ok : K true s30_T s30_t 4 s30_D4 s30_G5x0 = true := by decide +kernel
noncomputable def s30_G5x1 : List StP := [([w2,w1,w0,w18,w4,w29],[1,2,3,4,5,7,8,10,12,14,25,30,53,0]),([w13,w2,w1,w0,w18,w4],[1,2,3,4,5,6,7,8,9,12,25,32,0]),([w2,w3,w1,0xf0ff0000f0ff0000,w0,w4],[1,2,3,4,6,7,9,10,18,19,27,30,46]),([w105,w3,w1,w0,w4],[1,4,6,7,9,11,13,16,17,19,22,46,48,50,70,0]),([w2,w3,w1,w26,w0,w29],[1,2,3,4,5,6,7,8,10,11,17,19,21,30,0]),([w2,w3,w1,0xff00f000ff00f000,w0,w4],[1,2,3,5,6,7,10,11,16,17,45,0]),([w2,w3,0xf000ff00f000ff00,w1,w0,w4],[1,2,3,4,6,7,9,13,22,23,39,45,48,49,50,74,0]),([w13,w2,w3,w1,w26,w0],[1,2,3,4,5,6,8,9,10,11,17,21,26,32,33,47,0]),([w93,w13,w2,w3,w1,w0],[1,2,4,5,6,7,8,9,10,11,17,19,22,47]),([w2,w1,w26,w0,0xffccccccffcccccc,w4],[1,2,3,4,5,6,7,9,12,17,26,45,51]),([w2,w1,w0,0xffccccccffcccccc,w4],[1,2,3,4,5,7,10,14,23,25,45,62]),([w2,0xccccffccccccffcc,w1,w0,w4],[1,2,3,10,11,13,14,16,22,23,45,50,64]),([w2,w3,0xf0f0fff0f0f0fff0,w0,w4],[1,2,3,10,11,13,14,16,21,22,23,46,48,76,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_G5x1_ok : K true s30_T s30_t 4 s30_D4 s30_G5x1 = true := by decide +kernel
noncomputable def s30_D5 : BTree StP := (BN (BL s30_G5x0) (BL s30_G5x1))
theorem s30_I5 : LevelNT true s30_T 5 s30_D5 := (LN (LL s30_B s30_W s30_I4 s30_G5x0_ok) (LL s30_B s30_W s30_I4 s30_G5x1_ok))
noncomputable def s30_G6x0 : List StP := [([w2,w1,w0,w18,w4],[1,2,3,4,5,7,8,10,12,14,25,45,52,53,0]),([w2,w3,w1,w0,w16,w4],[1,2,3,4,7,10,13,14,16,18,21,23,27,39,45,46,47,48,49,50,68,0]),([w150,w2,w3,w1,w0,w4],[1,2,3,4,7,8,10,13,14,21,27,36,37,45,46,47,48,49,50,69,0]),([w2,w3,w1,w0,w4,w29],[1,2,3,4,7,8,10,13,14,16,17,27,30,45,46,47,48,49,50,71,0]),([w13,w2,w3,w1,w0,w4],[1,2,3,4,6,8,9,10,11,13,17,21,22,32,45,46,47,48,49,50,72,0]),([w2,w3,w1,w26,w0,w4],[1,2,3,8,10,11,13,14,16,21,26,33,45,46,47,48,49,50,55,56,58,0]),([w2,w3,w1,w0,w4,w151],[1,2,3,7,10,11,13,14,16,17,19,22,26,45,46,47,48,49,50,56,60,63,0]),([w93,w2,w3,w1,w0,w4],[1,2,3,7,8,10,11,13,14,15,16,22,45,46,47,48,49,50,55,57,65,0]),([w31,w2,w3,w1,w0,w4],[1,2,3,10,11,13,14,15,16,17,18,19,21,33,45,46,47,48,49,50,55,56,59,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_G6x0_ok : K true s30_T s30_t 5 s30_D5 s30_G6x0 = true := by decide +kernel
noncomputable def s30_D6 : BTree StP := (BL s30_G6x0)
theorem s30_I6 : LevelNT true s30_T 6 s30_D6 := (LL s30_B s30_W s30_I5 s30_G6x0_ok)
noncomputable def s30_G7x0 : List StP := [([w2,w3,w1,w0,w4],[1,2,3,7,10,13,14,16,23,27,45,47,49,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_G7x0_ok : K true s30_T s30_t 6 s30_D6 s30_G7x0 = true := by decide +kernel
noncomputable def s30_D7 : BTree StP := (BL s30_G7x0)
theorem s30_I7 : LevelNT true s30_T 7 s30_D7 := (LL s30_B s30_W s30_I6 s30_G7x0_ok)
theorem s30_L : LowN true s30_R s30_T 8 := lowSearchT s30_B s30_I7 0 rfl
def s31_T : Nat := 0x24e024e024e024e
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3]),(0xff00ff00ff00ff,3,[1,0,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_Y : ∀ q ∈ s31_Z, SliceN true s31_R s31_T q := by
  unfold s31_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s31_B s6_B s6_L rfl,mkSlice (w := 0) s31_B s6_B s6_L rfl,by simp⟩
def s31_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s31_t : Tabs := (2,12,s31_C.map (mkCut true s31_Z),(RN (RN (RN (RN (RL (1,0)) (RL (6,4))) (RL (6,7))) (RN (RN (RL (3,7)) (RL (9,8))) (RL (1,5)))) (RN (RN (RN (RL (2,0)) (RL (6,14))) (RL (9,11))) (RN (RN (RL (3,11)) (RL (9,13))) (RL (2,10))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_W : TabsP true s31_R s31_T s31_t := ⟨cutsGoodT s31_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s31_D2 : BTree StP := BL []
theorem s31_I2 : LevelNT true s31_T 2 s31_D2 := levelEmpty
noncomputable def s31_G3x0 : List StP := [([w36,w2,w3,w0],[1,2,4,6,8]),([w40,w2,w3,w1],[1,2,3,5,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_G3x0_ok : K true s31_T s31_t 2 s31_D2 s31_G3x0 = true := by decide +kernel
noncomputable def s31_D3 : BTree StP := (BL s31_G3x0)
theorem s31_I3 : LevelNT true s31_T 3 s31_D3 := (LL s31_B s31_W s31_I2 s31_G3x0_ok)
noncomputable def s31_G4x0 : List StP := [([w2,w3,w1,w0],[3,4,5,6,9,10,11,12,13,14,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_G4x0_ok : K true s31_T s31_t 3 s31_D3 s31_G4x0 = true := by decide +kernel
noncomputable def s31_D4 : BTree StP := (BL s31_G4x0)
theorem s31_I4 : LevelNT true s31_T 4 s31_D4 := (LL s31_B s31_W s31_I3 s31_G4x0_ok)
theorem s31_L : LowN true s31_R s31_T 5 := lowSearchT s31_B s31_I4 0 rfl
def s32_T : Nat := 0x7aa07aa07aa07aa
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_slice : SliceN true s32_R s32_T (0xcccccccccccccccc,4,[0,2,3]) := mkSlice (w := 2) s32_B s18_B s18_L rfl
theorem s32_L : LowN true s32_R s32_T 5 := lowProjected (k := 4) s32_B s32_slice (by decide)
def s33_T : Nat := 0x2e002e002e002e
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_slice : SliceN true s33_R s33_T (0xff00ff00ff00ff,3,[0,1,2]) := mkSlice (w := 0) s33_B s6_B s6_L rfl
theorem s33_L : LowN true s33_R s33_T 4 := lowProjected (k := 3) s33_B s33_slice (by decide)
def s34_T : Nat := 0x1a3f3a001a3f3a
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,5,21)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
def s34_Z : List SliceD := [(0x3333333333333333,6,[0,2,3,4]),(0x5555555555555555,5,[2,3,1,4]),(0xff00ff00ff00ff,5,[0,4,1,2]),(0xffff0000ffff0000,5,[0,1,2,3]),(0xaaaaaaaaaaaaaaaa,4,[2,4,3,1]),(0xcccccccccccccccc,4,[0,3,4,2]),(0xffff0000ffff,4,[0,3,2,1]),(0x303030303030303,3,[0,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_Y : ∀ q ∈ s34_Z, SliceN true s34_R s34_T q := by
  unfold s34_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s34_B s7_B s7_L rfl,mkSlice (w := 0) s34_B s31_B s31_L rfl,mkSlice (w := 0) s34_B s32_B s32_L rfl,mkSlice (w := 16) s34_B s21_B s21_L rfl,phaseSlice (w := 1) (flip := true) s15_B s15_L rfl,mkSlice (w := 2) s34_B s33_B s33_L rfl,mkSlice (w := 0) s34_B s29_B s29_L rfl,mkSlice (w := 0) s34_B s6_B s6_L rfl,by simp⟩
def s34_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(1,0,2),(3,3,4)]))) (RL (6,[(1,0,1)]))) (RN (RN (RL (7,[])) (RL (0,[(3,1,3)]))) (RL (2,[(0,0,1),(1,2,4)])))) (RN (RN (RN (RL (5,[])) (RL (0,[(1,1,2)]))) (RL (0,[(1,0,2),(0,3,4),(1,1,2)]))) (RN (RN (RL (0,[(2,0,2)])) (RL (3,[(1,2,3)]))) (RL (0,[(1,0,2),(3,1,2)]))))) (RN (RN (RN (RN (RL (0,[])) (RL (0,[(3,1,2)]))) (RL (2,[(3,2,3)]))) (RN (RN (RL (1,[(2,0,2)])) (RL (2,[(2,0,1)]))) (RL (0,[(1,0,1)])))) (RN (RN (RN (RL (6,[])) (RL (0,[(1,1,2),(3,3,4)]))) (RL (0,[(1,1,2),(0,3,4)]))) (RN (RL (1,[(0,1,3)])) (RL (0,[(1,1,2),(3,3,4),(1,0,2)])))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(3,0,3)]))) (RL (2,[(0,0,1)]))) (RN (RN (RL (0,[(1,0,2)])) (RL (0,[(3,2,3)]))) (RL (3,[(1,0,3),(1,2,3)])))) (RN (RN (RN (RL (3,[])) (RL (0,[(3,2,3),(1,1,2)]))) (RL (0,[(1,0,2),(0,3,4)]))) (RN (RN (RL (0,[(1,0,2),(1,1,2),(0,3,5)])) (RL (3,[(2,2,3)]))) (RL (0,[(1,0,2),(3,3,4),(1,1,2)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (0,[(1,1,3)]))) (RL (2,[(0,1,3)]))) (RN (RN (RL (3,[(1,0,3)])) (RL (3,[(2,0,3)]))) (RL (0,[(2,0,1)])))) (RN (RN (RN (RL (0,[(1,0,2),(1,1,2)])) (RL (0,[(2,1,2)]))) (RL (1,[(2,1,3)]))) (RN (RL (3,[(3,1,2)])) (RL (0,[(3,2,3),(1,0,2)])))))))
def s34_t : Tabs := (46,55,s34_C.map (mkCut true s34_Z),(RN (RN (RN (RN (RN (RN (RL (5,21)) (RL (19,23))) (RN (RL (17,23)) (RL (8,24)))) (RN (RN (RL (20,22)) (RL (1,6))) (RL (19,27)))) (RN (RN (RN (RL (1,0)) (RL (1,23))) (RN (RL (19,18)) (RL (13,29)))) (RN (RN (RL (19,26)) (RL (3,15))) (RL (17,0))))) (RN (RN (RN (RN (RL (20,21)) (RL (5,0))) (RN (RL (10,2)) (RL (12,21)))) (RN (RN (RL (17,21)) (RL (1,25))) (RL (20,16)))) (RN (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (11,15)) (RL (20,24)))) (RN (RN (RL (5,7)) (RL (4,14))) (RL (4,28)))))) (RN (RN (RN (RN (RN (RL (10,26)) (RL (4,16))) (RN (RL (13,15)) (RL (11,27)))) (RN (RN (RL (10,14)) (RL (1,16))) (RL (1,24)))) (RN (RN (RN (RL (20,28)) (RL (3,6))) (RN (RL (8,14)) (RL (20,6)))) (RN (RN (RL (17,25)) (RL (4,7))) (RL (1,21))))) (RN (RN (RN (RN (RL (4,0)) (RL (10,6))) (RN (RL (11,7)) (RL (13,21)))) (RN (RN (RL (12,14)) (RL (1,26))) (RL (12,28)))) (RN (RN (RN (RL (8,0)) (RL (5,28))) (RL (1,7))) (RN (RN (RL (3,2)) (RL (4,21))) (RL (9,25))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_W : TabsP true s34_R s34_T s34_t := ⟨cutsGoodT s34_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s34_D0 : BTree StP := BL []
theorem s34_I0 : LevelNT true s34_T 0 s34_D0 := levelEmpty
noncomputable def s34_G1x0 : List StP := [([0xffeac0caffeac0ca,w16],[5,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_G1x0_ok : K true s34_T s34_t 0 s34_D0 s34_G1x0 = true := by decide +kernel
noncomputable def s34_D1 : BTree StP := (BL s34_G1x0)
theorem s34_I1 : LevelNT true s34_T 1 s34_D1 := (LL s34_B s34_W s34_I0 s34_G1x0_ok)
noncomputable def s34_G2x0 : List StP := [([w27,w17,0xfff00050fff00050],[4,7,24,30]),([w27,0xffaa000affaa000a,w16],[5,7,37,48,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_G2x0_ok : K true s34_T s34_t 1 s34_D1 s34_G2x0 = true := by decide +kernel
noncomputable def s34_D2 : BTree StP := (BL s34_G2x0)
theorem s34_I2 : LevelNT true s34_T 2 s34_D2 := (LL s34_B s34_W s34_I1 s34_G2x0_ok)
noncomputable def s34_G3x0 : List StP := [([w7,w1,0xff300000ff300000,w17],[1,3,4,5,26]),([w7,w1,w17,w64],[1,3,4,5,26]),([w81,w7,w0,w54],[1,4,5,11,12,22,49]),([w91,w1,w17,w64],[1,3,4,5,7,24,44]),([w81,w3,w54,w16],[1,2,4,5,13,16]),([w3,w1,w17,0xfff00050fff00050],[1,2,3,7,16,24,0]),([w3,w1,0xffaa000affaa000a,w16],[1,2,4,5,7,13,26,36,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_G3x0_ok : K true s34_T s34_t 2 s34_D2 s34_G3x0 = true := by decide +kernel
noncomputable def s34_D3 : BTree StP := (BL s34_G3x0)
theorem s34_I3 : LevelNT true s34_T 3 s34_D3 := (LL s34_B s34_W s34_I2 s34_G3x0_ok)
noncomputable def s34_G4x0 : List StP := [([w81,w7,w2,w0,w4],[1,2,3,4,5,6,11,14,15,24]),([w7,w2,w1,w0,w54],[1,2,4,8,12,14,15,22,24]),([w2,w3,w1,w54,w16],[1,2,4,7,8,15,20,25,36,76]),([w2,w3,w1,w17,w64],[1,2,4,5,6,7,15,19,20]),([w7,w1,w73,w17,w4],[1,2,3,5,7,17,22,26,63,0]),([w7,w1,w17,w16,w4],[1,2,3,5,24,26,63,84,0]),([w7,w188,w0,w17,w4],[1,2,3,5,8,12,15,17,22,27,29]),([w81,w7,w0,w17,w4],[1,2,3,5,6,11,12,17,22,27,0]),([w31,w7,w1,w17,w4],[1,3,4,5,9,15,17,24]),([w7,w1,w0,w54,w17],[1,2,3,4,5,7,8,12,17,22,0]),([w189,w7,w1,w0,w17],[1,2,3,4,5,6,7,12,17,22,29]),([w91,w1,w17,w16,w4],[1,2,3,5,7,13,14,20,24,63,0]),([w3,w188,w17,w16,w4],[1,2,3,4,5,7,11,13,15,21]),([w81,w3,w17,w16,w4],[1,2,3,4,5,7,13,15,20,63,0]),([w3,w1,w54,w17,w16],[1,2,3,4,5,7,8,13,14,15,20,70,76,0]),([w189,w3,w1,w17,w16],[1,2,3,4,5,7,13,14,15,20,29,85,0]),([w3,w1,w17,w64,w16],[1,2,3,4,9,13,16,20,69,0]),([w3,w1,w17,w64],[1,2,3,4,9,15,16,20,69,70,75,79,81,0]),([w190,w3,w1,w17,w16],[1,2,3,7,11,13,16,20,26,69,86,0]),([0xcfcecfcecfcecfce,w1,w0,w17,w4],[1,2,3,4,6,7,12,16,22]),([w81,w3,w1,w0,w54],[1,2,4,5,7,8,11,12,13,16,0]),([w3,w1,w17,0xfff0ff00fff0ff00,w4],[1,2,3,4,5,7,10,12,51,69]),([w32,w1,w0,w17,w4],[1,2,3,4,5,7,8,10,12]),([w3,w1,w71,w17,w4],[1,2,3,4,11,13,14,16,33]),([w39,w32,w1,w0,w4],[1,2,4,6,7,13,15,17,19]),([w39,w3,w1,w187,w4],[1,2,4,5,6,8,9,12,13,39]),([w7,w2,w113,w0,w4],[1,3,4,5,6,14,32]),([w7,w2,w1,w0,0xff300000ff300000],[1,2,3,4,5,6,8,0]),([w7,w2,w1,w0,w64],[1,2,3,4,5,6,8,0]),([w91,w2,w1,w0,w64],[1,2,3,4,6,7,10,18,24,0]),([w190,w91,w2,w1,w0],[1,2,3,5,6,7,11,17,25])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_G4x0_ok : K true s34_T s34_t 3 s34_D3 s34_G4x0 = true := by decide +kernel
noncomputable def s34_G4x1 : List StP := [([w1,w0,w17,0xffeeccccffeecccc,w4],[1,2,4,5,7,8,10,11,12,13,21,80]),([w1,w0,w54,w17,0xffeeccccffeecccc],[1,2,4,7,8,10,11,12,13,21,80])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_G4x1_ok : K true s34_T s34_t 3 s34_D3 s34_G4x1 = true := by decide +kernel
noncomputable def s34_D4 : BTree StP := (BN (BL s34_G4x0) (BL s34_G4x1))
theorem s34_I4 : LevelNT true s34_T 4 s34_D4 := (LN (LL s34_B s34_W s34_I3 s34_G4x0_ok) (LL s34_B s34_W s34_I3 s34_G4x1_ok))
noncomputable def s34_G5x0 : List StP := [([w7,w2,w1,w46,w0,w4],[1,2,3,5,6,8,9,11,14,15,22,24,41,83]),([w111,w2,w1,w0,w4],[1,2,3,6,8,9,11,16,18,22,25,58,59,66]),([0xfa00fa00fa00fa,w2,w3,w1,w0,w4],[1,2,3,5,6,8,10,11,12,15,56,59]),([w2,w3,w1,w0,0xff50ff50ff50ff50,w4],[1,2,3,5,6,8,10,11,12,15,56,59]),([w7,w2,w1,w0,w17,w4],[1,2,4,5,7,8,13,14,17,18,22,64,66,71,0]),([w2,w3,w1,w17,w16,w4],[1,2,4,5,6,7,10,13,14,15,20,25,36,56,63,0]),([w81,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,11,15,25,35,57,58,60,0]),([w7,w1,w0,w17,w4],[1,2,3,4,5,8,9,12,13,17,22,65,66,68,74,0]),([w3,w1,w17,w16,w4],[1,2,3,4,5,9,13,14,15,20,21,56,57,63,72,81,0]),([w3,w188,w1,w0,w17,w4],[1,2,3,4,5,7,8,11,12,13,21,38,56,57,0]),([w81,w3,w1,w0,w17,w4],[1,2,3,4,5,6,7,11,12,13,35,56,57,65,0]),([w39,w7,w1,w0,w4],[1,2,3,4,5,6,8,9,10,12,13,15,17,65,66,68]),([w7,w28,w2,w1,w0,w4],[1,2,3,4,5,6,8,9,10,14,17,18,29,64,0]),([w7,w2,w115,w1,w0,w4],[1,2,3,5,6,7,8,10,11,14,15,17,46]),([w7,w2,w1,w0,w73,w4],[1,2,3,5,6,7,8,10,12,17,47,63,71,0]),([w7,w2,w1,w0,w16,w4],[1,2,3,5,6,8,10,12,15,17,20,63,71,90,0]),([w91,w2,w1,w0,w16,w4],[1,2,3,5,6,10,12,15,17,20,25,58,63,0]),([w91,w2,w1,w0,w4],[1,2,3,4,5,6,9,10,17,18,19,25,58,60,74]),([w2,w3,w1,w0,0xfff0ff00fff0ff00,w4],[1,2,3,4,5,6,7,8,18,23,28,52,62,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_G5x0_ok : K true s34_T s34_t 4 s34_D4 s34_G5x0 = true := by decide +kernel
noncomputable def s34_G5x1 : List StP := [([w31,w2,w3,w1,w17,w4],[1,2,4,5,8,9,13,14,15,31,32,33,56]),([w2,w3,w1,w0,w54],[1,2,5,10,11,12,14,15,16,19,59,62,70,73,77,0]),([w31,w3,w1,w17,w4],[1,2,3,9,10,12,13,14,16,27,40,56,57,67,72,87,0]),([w3,w1,w0,w54,w17,w4],[1,3,4,5,8,9,10,11,12,13,42,56,57,65,67,72,73,0]),([w3,w1,w0,w54,w17],[1,2,3,4,5,7,8,10,11,12,13,14,16,59,67,70,73,77,0]),([w189,w3,w1,w0,w17],[1,2,3,4,5,6,7,10,12,13,14,21,59,67,79,88,98,0]),([w2,w3,w1,w113,w0,w4],[1,3,4,6,7,9,16,25,27,32,58,60,0]),([w2,w3,w1,w0,0xff55ff00ff55ff00,w4],[1,2,3,5,6,7,8,10,11,18,56,59]),([w31,w7,w2,w1,w0,w4],[1,2,3,4,5,6,8,9,10,17,18,31,0]),([w31,w2,w3,w1,w16,w4],[1,2,3,4,6,7,8,9,10,16,19,31,43,55,61,93]),([w2,w3,w1,w0,w64,w16],[1,2,3,4,5,6,8,10,12,15,20,61,78,0]),([w2,w3,w1,w0,w64],[1,2,3,4,6,9,16,18,19,23,62,75,78,0]),([w190,w2,w3,w1,w0,w16],[1,2,3,5,6,10,11,12,14,15,20,62,94,0]),([w2,w32,w1,w0,w4],[1,2,3,4,6,9,14,16,17,18,19,23,58,0]),([w2,w3,w1,w0,w187,w4],[1,2,4,5,6,9,12,14,21,23,0]),([w2,w3,w1,w71,w0,w4],[1,2,3,4,5,6,7,11,15,19,33,58,60,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_G5x1_ok : K true s34_T s34_t 4 s34_D4 s34_G5x1 = true := by decide +kernel
noncomputable def s34_G5x2 : List StP := [([w3,w19,w1,w0,w17,w4],[1,2,3,4,8,9,10,11,12,13,16,34,57,75,0]),([w13,w3,w1,w0,w17,w4],[1,2,4,5,8,9,10,11,12,13,21,30,40,57,65,72,0]),([w39,w3,w19,w1,w0,w4],[1,2,3,4,6,7,9,10,11,13,16,19,34]),([w39,w13,w3,w1,w0,w4],[1,2,4,5,6,8,9,11,12,13,21,30,39,57,68,0]),([w7,w2,w67,w1,w0,w4],[1,2,3,4,6,7,9,10,14,17,21,28,54]),([w13,w7,w2,w1,w0,w4],[1,2,3,4,6,7,9,10,14,17,21,28,37,91])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_G5x2_ok : K true s34_T s34_t 4 s34_D4 s34_G5x2 = true := by decide +kernel
noncomputable def s34_D5 : BTree StP := (BN (BN (BN (BN (BL s34_G5x0) (BL s34_G5x1)) (BL [])) (BL [])) (BL s34_G5x2))
theorem s34_I5 : LevelNT true s34_T 5 s34_D5 := (LN (LN (LN (LN (LL s34_B s34_W s34_I4 s34_G5x0_ok) (LL s34_B s34_W s34_I4 s34_G5x1_ok)) levelEmpty) levelEmpty) (LL s34_B s34_W s34_I4 s34_G5x2_ok))
noncomputable def s34_G6x0 : List StP := [([w2,w3,w1,w46,w0,w4],[1,2,3,4,5,6,9,11,14,18,19,23,38,56,57,58,59,60,61,62,82,0]),([w50,w2,w3,w1,w0,w4],[1,2,3,4,5,6,9,11,14,18,19,21,23,28,35,56,57,58,59,60,61,62,64,0]),([w2,w3,w1,w0,w17,w4],[1,2,3,6,9,10,11,13,14,18,25,27,56,57,58,59,60,61,62,64,65,0]),([w3,w1,w0,w17,w4],[1,2,3,4,6,9,10,12,13,14,16,33,56,57,59,65,67,0]),([w39,w3,w1,w0,w4],[1,2,3,6,9,10,11,12,13,15,16,19,56,57,68,99,0]),([w28,w2,w3,w1,w0,w4],[1,2,3,5,6,9,14,16,18,19,23,27,29,50,56,57,58,59,60,61,64,89,0]),([w7,w2,w1,w0,w4],[1,2,3,4,5,6,8,9,10,14,17,18,58,60,64,66,71,74,0]),([w2,w3,w1,w0,w16,w4],[1,2,3,4,6,8,9,10,16,18,20,23,56,57,58,59,60,61,62,63,64,92,100,0]),([w21,w2,w3,w1,w0,w4],[1,2,3,4,6,8,9,10,16,18,23,25,45,56,57,58,59,60,61,62,64,95,101]),([w2,w3,w19,w1,w0,w4],[1,2,3,4,6,9,11,14,16,18,19,23,32,34,56,57,58,59,60,61,62,64,0]),([w13,w2,w3,w1,w0,w4],[1,2,3,4,6,9,11,14,16,18,19,21,23,28,30,56,57,58,59,60,61,62,96,0]),([w31,w2,w3,w1,w0,w4],[1,2,3,6,8,9,10,11,16,18,19,31,53,56,57,58,59,60,61,62,64,97,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_G6x0_ok : K true s34_T s34_t 5 s34_D5 s34_G6x0 = true := by decide +kernel
noncomputable def s34_D6 : BTree StP := (BL s34_G6x0)
theorem s34_I6 : LevelNT true s34_T 6 s34_D6 := (LL s34_B s34_W s34_I5 s34_G6x0_ok)
noncomputable def s34_G7x0 : List StP := [([w2,w3,w1,w0,w4],[1,2,3,6,9,10,11,14,16,18,19,56,57,58,61,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_G7x0_ok : K true s34_T s34_t 6 s34_D6 s34_G7x0 = true := by decide +kernel
noncomputable def s34_D7 : BTree StP := (BL s34_G7x0)
theorem s34_I7 : LevelNT true s34_T 7 s34_D7 := (LL s34_B s34_W s34_I6 s34_G7x0_ok)
theorem s34_L : LowN true s34_R s34_T 8 := lowSearchT s34_B s34_I7 0 rfl
def s35_T : Nat := 0x6affea006affea
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,7,23)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s35_slice : SliceN true s35_R s35_T (0xcccccccccccccccc,6,[0,2,3,4]) := mkSlice (w := 2) s35_B s7_B s7_L rfl
theorem s35_L : LowN true s35_R s35_T 7 := lowProjected (k := 6) s35_B s35_slice (by decide)
def s36_T : Nat := 0x8f808f808f808f8
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s36_slice : SliceN true s36_R s36_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3]) := mkSlice (w := 1) s36_B s6_B s6_L rfl
theorem s36_L : LowN true s36_R s36_T 4 := lowProjected (k := 3) s36_B s36_slice (by decide)
def s37_T : Nat := 0xacfcacfcacfcacfc
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s37_slice : SliceN true s37_R s37_T (0x5555555555555555,3,[1,2,3]) := mkSlice (w := 0) s37_B s6_B s6_L rfl
theorem s37_L : LowN true s37_R s37_T 4 := lowProjected (k := 3) s37_B s37_slice (by decide)
def s38_T : Nat := 0xaac8ffc0aac8ffc0
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,18,19),(1,4,6),(2,2,6),(3,0,8),(4,3,19)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
def s38_Z : List SliceD := [(0xcccccccccccccccc,5,[0,2,3,4]),(0xf0f0f0f0f0f0f0f,4,[0,3,1,4]),(0xffff0000ffff0000,4,[0,1,2,3]),(0x5555555555555555,4,[1,2,3,4]),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s38_Y : ∀ q ∈ s38_Z, SliceN true s38_R s38_T q := by
  unfold s38_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s38_B s22_B s22_L rfl,mkSlice (w := 0) s38_B s12_B s12_L rfl,mkSlice (w := 16) s38_B s13_B s13_L rfl,mkSlice (w := 0) s38_B s36_B s36_L rfl,mkSlice (w := 4) s38_B s37_B s37_L rfl,by simp⟩
def s38_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (1,[])) (RL (0,[(3,0,3)]))) (RL (3,[]))) (RN (RL (0,[])) (RL (0,[(2,1,2)])))) (RN (RN (RN (RL (4,[])) (RL (4,[(3,0,3)]))) (RL (0,[(1,1,2)]))) (RN (RL (2,[])) (RL (0,[(0,0,3)])))))
def s38_t : Tabs := (10,28,s38_C.map (mkCut true s38_Z),(RN (RN (RN (RN (RN (RL (6,4)) (RL (8,24))) (RN (RL (25,24)) (RL (8,16)))) (RN (RN (RL (10,2)) (RL (29,21))) (RL (22,26)))) (RN (RN (RN (RL (7,3)) (RL (22,20))) (RN (RL (25,17)) (RL (9,1)))) (RN (RN (RL (12,28)) (RL (6,2))) (RL (11,3))))) (RN (RN (RN (RN (RL (19,17)) (RL (14,30))) (RN (RL (12,4)) (RL (9,0)))) (RN (RN (RL (22,18)) (RL (31,30))) (RL (29,28)))) (RN (RN (RN (RL (19,3)) (RL (22,30))) (RN (RL (13,5)) (RL (19,2)))) (RN (RN (RL (19,18)) (RL (6,30))) (RL (8,1)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s38_W : TabsP true s38_R s38_T s38_t := ⟨cutsGoodT s38_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s38_D2 : BTree StP := BL []
theorem s38_I2 : LevelNT true s38_T 2 s38_D2 := levelEmpty
noncomputable def s38_G3x0 : List StP := [([w174,w3,w0,w4],[1,2,5,9,11,23])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s38_G3x0_ok : K true s38_T s38_t 2 s38_D2 s38_G3x0 = true := by decide +kernel
noncomputable def s38_D3 : BTree StP := (BL s38_G3x0)
theorem s38_I3 : LevelNT true s38_T 3 s38_D3 := (LL s38_B s38_W s38_I2 s38_G3x0_ok)
noncomputable def s38_G4x0 : List StP := [([w2,w3,w1,w0,w54],[1,2,3,4,5,7,9,12,22]),([0x88cc88cc88cc88cc,w2,w1,w0,w4],[1,2,3,4,6,7,9,10,15]),([w40,w5,w1,w0,w4],[1,2,3,4,5,6,7,8,10,11,22]),([w5,w3,w0,w16,w4],[1,2,3,4,5,6,8,9,10,13]),([w21,w5,w3,w0,w4],[1,2,3,4,5,6,9,10,11,0]),([w5,w3,w1,w26,w0],[1,2,4,5,10,11,14,17,18]),([w40,w28,w1,w0,w4],[1,2,3,4,5,6,7,8,9,10,11]),([w28,w3,w0,w16,w4],[1,2,3,5,6,7,8,9,10,13]),([w21,w28,w3,w0,w4],[1,2,3,5,6,7,8,9,10,11]),([w31,w28,w3,w1,w0],[1,2,3,5,6,8,9,10,11]),([0xc000c000c000c0,w40,w2,w0,w4],[1,3,4,5,6,7,8,9,34]),([0xc000c000c000c,w40,w2,w0,w4],[2,4,7,8,9,13,35]),([w40,w2,w0,w16,w4],[1,2,4,7,8,9,11,13]),([w40,w21,w2,w0,w4],[1,2,3,4,5,6,7,8,9,10]),([0xcccccc00cccccc,w2,w1,w0,w4],[1,2,3,4,5,6,7,12])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s38_G4x0_ok : K true s38_T s38_t 3 s38_D3 s38_G4x0 = true := by decide +kernel
noncomputable def s38_D4 : BTree StP := (BL s38_G4x0)
theorem s38_I4 : LevelNT true s38_T 4 s38_D4 := (LL s38_B s38_W s38_I3 s38_G4x0_ok)
noncomputable def s38_G5x0 : List StP := [([w2,w3,w1,w0,w17,w4],[1,2,3,4,5,6,7,8,9,15,16,21,32,0]),([0x5500550055005500,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,12,15,26,29,30,31,0]),([w5,w3,w1,w0,w4],[1,2,3,4,5,6,8,10,11,14,17,18,32,33,36,0]),([w28,w2,w3,w1,w0,w4],[1,2,3,4,6,7,9,19,20,27,28,33]),([w28,w3,w1,w0,w4],[1,2,3,4,6,7,8,14,16,19,20,32,33,37,38,0]),([w40,w2,w1,w0,w4],[1,2,3,4,5,6,7,8,10,11,14,31,0]),([w2,w3,w0,w16,w4],[1,2,3,4,5,6,7,8,9,12,13,29,30,34,0]),([w21,w2,w3,w0,w4],[1,2,3,4,5,6,7,8,9,10,11,29,30,35,0]),([w2,w3,w1,w26,w0,w4],[1,2,3,4,5,6,7,8,9,11,12,25,29,30,31,0]),([w31,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,11,12,24,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s38_G5x0_ok : K true s38_T s38_t 4 s38_D4 s38_G5x0 = true := by decide +kernel
noncomputable def s38_D5 : BTree StP := (BL s38_G5x0)
theorem s38_I5 : LevelNT true s38_T 5 s38_D5 := (LL s38_B s38_W s38_I4 s38_G5x0_ok)
noncomputable def s38_G6x0 : List StP := [([w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,14,21,29,30,31,32,33,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s38_G6x0_ok : K true s38_T s38_t 5 s38_D5 s38_G6x0 = true := by decide +kernel
noncomputable def s38_D6 : BTree StP := (BL s38_G6x0)
theorem s38_I6 : LevelNT true s38_T 6 s38_D6 := (LL s38_B s38_W s38_I5 s38_G6x0_ok)
theorem s38_L : LowN true s38_R s38_T 7 := lowSearchT s38_B s38_I6 0 rfl
def s39_T : Nat := 0xaea0aea0aea0aea
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s39_slice : SliceN true s39_R s39_T (0xcccccccccccccccc,3,[0,2,3]) := mkSlice (w := 2) s39_B s6_B s6_L rfl
theorem s39_L : LowN true s39_R s39_T 4 := lowProjected (k := 3) s39_B s39_slice (by decide)
def s40_T : Nat := 0x88b8bfb888b8bfb8
def s40_R : List Nat := [0,1,2,3,4]
def s40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,8,24)]
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
def s40_Z : List SliceD := [(0x5555555555555555,5,[2,3,1,4]),(0xffff0000ffff,5,[0,3,2,1]),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4]),(0xff00ff00ff00ff00,4,[4,2,1,0]),(0xf0f0f0f0f0f0f0f0,4,[3,4,1,0]),(0x1111111111111111,3,[2,3,4]),(0xff000000ff,3,[0,2,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s40_Y : ∀ q ∈ s40_Z, SliceN true s40_R s40_T q := by
  unfold s40_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s40_B s31_B s31_L rfl,mkSlice (w := 0) s40_B s22_B s22_L rfl,mkSlice (w := 1) s40_B s14_B s14_L rfl,phaseSlice (w := 8) (flip := true) s39_B s39_L rfl,phaseSlice (w := 4) (flip := true) s36_B s36_L rfl,mkSlice (w := 0) s40_B s6_B s6_L rfl,mkSlice (w := 0) s40_B s11_B s11_L rfl,by simp⟩
def s40_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RL (0,[(2,0,2)]))) (RN (RL (3,[])) (RL (1,[(3,0,3)])))) (RN (RN (RN (RL (1,[])) (RL (5,[]))) (RL (0,[(2,1,3)]))) (RN (RL (6,[])) (RL (2,[])))))
def s40_t : Tabs := (10,23,s40_C.map (mkCut true s40_Z),(RN (RN (RN (RN (RN (RL (3,2)) (RL (7,1))) (RL (3,0))) (RN (RN (RL (10,2)) (RL (21,17))) (RL (15,14)))) (RN (RN (RN (RL (10,26)) (RL (12,14))) (RL (4,0))) (RN (RN (RL (20,28)) (RL (27,25))) (RL (5,1))))) (RN (RN (RN (RN (RL (10,14)) (RL (8,0))) (RL (3,1))) (RN (RN (RL (12,28)) (RL (21,29))) (RL (31,28)))) (RN (RN (RN (RL (4,6)) (RL (20,16))) (RL (13,29))) (RN (RL (31,30)) (RL (5,29)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s40_W : TabsP true s40_R s40_T s40_t := ⟨cutsGoodT s40_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s40_D3 : BTree StP := BL []
theorem s40_I3 : LevelNT true s40_T 3 s40_D3 := levelEmpty
noncomputable def s40_G4x0 : List StP := [([w93,w130,w3,w1,w0],[1,2,3,4,6,9,11,13,14,18])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s40_G4x0_ok : K true s40_T s40_t 3 s40_D3 s40_G4x0 = true := by decide +kernel
noncomputable def s40_D4 : BTree StP := (BL s40_G4x0)
theorem s40_I4 : LevelNT true s40_T 4 s40_D4 := (LL s40_B s40_W s40_I3 s40_G4x0_ok)
noncomputable def s40_G5x0 : List StP := [([w130,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,14,20,24,30,0]),([w7,w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,10,11,17,24,28,31]),([w93,w2,w3,w1,w0],[1,2,3,5,7,10,12,13,15,16,19,25,26,27,29,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s40_G5x0_ok : K true s40_T s40_t 4 s40_D4 s40_G5x0 = true := by decide +kernel
noncomputable def s40_D5 : BTree StP := (BL s40_G5x0)
theorem s40_I5 : LevelNT true s40_T 5 s40_D5 := (LL s40_B s40_W s40_I4 s40_G5x0_ok)
noncomputable def s40_G6x0 : List StP := [([w2,w3,w1,w0,w4],[1,2,3,4,5,8,12,21,22,23,24,25,26,27,32,33,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s40_G6x0_ok : K true s40_T s40_t 5 s40_D5 s40_G6x0 = true := by decide +kernel
noncomputable def s40_D6 : BTree StP := (BL s40_G6x0)
theorem s40_I6 : LevelNT true s40_T 6 s40_D6 := (LL s40_B s40_W s40_I5 s40_G6x0_ok)
theorem s40_L : LowN true s40_R s40_T 7 := lowSearchT s40_B s40_I6 0 rfl
def s41_T : Nat := 0x8a8ffa808a8ffa8
def s41_R : List Nat := [0,1,2,3,4]
def s41_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,8,24)]
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s41_slice : SliceN true s41_R s41_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4]) := mkSlice (w := 1) s41_B s10_B s10_L rfl
theorem s41_L : LowN true s41_R s41_T 6 := lowProjected (k := 5) s41_B s41_slice (by decide)
def s42_T : Nat := 0x2aee2aee2aee2aee
def s42_R : List Nat := [0,1,2,3]
def s42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s42_slice : SliceN true s42_R s42_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3]) := mkSlice (w := 4) s42_B s6_B s6_L rfl
theorem s42_L : LowN true s42_R s42_T 4 := lowProjected (k := 3) s42_B s42_slice (by decide)
def s43_T : Nat := 0x2eaaae002eaaae
def s43_R : List Nat := [0,1,2,3,4]
def s43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10),(4,7,23)]
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
def s43_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,4,3]),(0xff00ff00ff00ff,4,[0,1,4,2]),(0xffff0000ffff0000,4,[0,1,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s43_Y : ∀ q ∈ s43_Z, SliceN true s43_R s43_T q := by
  unfold s43_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s43_B s28_B s28_L rfl,mkSlice (w := 0) s43_B s42_B s42_L rfl,mkSlice (w := 16) s43_B s33_B s33_L rfl,by simp⟩
def s43_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s43_t : Tabs := (3,13,s43_C.map (mkCut true s43_Z),(RN (RN (RN (RN (RL (2,0)) (RL (7,23))) (RN (RL (9,25)) (RL (17,0)))) (RN (RN (RL (21,29)) (RL (11,27))) (RL (19,23)))) (RN (RN (RN (RL (2,10)) (RL (11,10))) (RL (17,16))) (RN (RN (RL (2,6)) (RL (15,14))) (RL (21,23))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s43_W : TabsP true s43_R s43_T s43_t := ⟨cutsGoodT s43_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s43_D3 : BTree StP := BL []
theorem s43_I3 : LevelNT true s43_T 3 s43_D3 := levelEmpty
noncomputable def s43_G4x0 : List StP := [([w5,w2,w3,w1,w0],[1,2,3,4,7,8,13]),([w61,w2,w3,w0,w4],[1,2,3,5,6,10,11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s43_G4x0_ok : K true s43_T s43_t 3 s43_D3 s43_G4x0 = true := by decide +kernel
noncomputable def s43_D4 : BTree StP := (BL s43_G4x0)
theorem s43_I4 : LevelNT true s43_T 4 s43_D4 := (LL s43_B s43_W s43_I3 s43_G4x0_ok)
noncomputable def s43_G5x0 : List StP := [([w2,w3,w1,w0,w4],[1,2,3,4,5,6,7,8,9,12,14,15,16,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s43_G5x0_ok : K true s43_T s43_t 4 s43_D4 s43_G5x0 = true := by decide +kernel
noncomputable def s43_D5 : BTree StP := (BL s43_G5x0)
theorem s43_I5 : LevelNT true s43_T 5 s43_D5 := (LL s43_B s43_W s43_I4 s43_G5x0_ok)
theorem s43_L : LowN true s43_R s43_T 6 := lowSearchT s43_B s43_I5 0 rfl
def s44_T : Nat := 0xa8ccfccca8ccfccc
def s44_R : List Nat := [0,1,2,3,4]
def s44_E : List (Nat × Nat × Nat) := [(0,26,27),(1,0,2),(2,8,12),(3,4,12),(4,10,26)]
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s44_slice : SliceN true s44_R s44_T (0x5555555555555555,4,[1,2,3,4]) := mkSlice (w := 0) s44_B s39_B s39_L rfl
theorem s44_L : LowN true s44_R s44_T 5 := lowProjected (k := 4) s44_B s44_slice (by decide)
def stop_T : Nat := 0x1f5511553f7c00cc
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,22,23),(1,0,2),(2,16,20),(3,2,10),(4,4,20),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
def stop_Z : List SliceD := [(0xffff0000ffff0000,9,[3,5,1,0,2]),(0xaaaaaaaaaaaaaaaa,9,[4,3,1,5,2]),(0xffffffff,8,[4,0,3,1,2]),(0x5555555555555555,8,[4,5,2,1,3]),(0xf0f0f0f0f0f0f0f0,8,[4,3,1,5,0]),(0xff00ff00ff00ff,7,[1,2,4,5,0]),(0xcccccccccccccccc,7,[2,0,5,3,4]),(0xf0f0f0f0f0f0f0f,7,[4,3,1,5,0]),(0x3333333333333333,6,[4,3,2,5,0]),(0xff00ff00ff00ff00,6,[4,5,0,1,2]),(0xffffffff00000000,5,[2,0,1,3,4]),(0xf0f00000f0f,5,[1,5,3,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 16) stop_B s16_B s16_L rfl,mkSlice (w := 1) stop_B s25_B s25_L rfl,mkSlice (w := 0) stop_B s26_B s26_L rfl,mkSlice (w := 0) stop_B s30_B s30_L rfl,mkSlice (w := 4) stop_B s34_B s34_L rfl,mkSlice (w := 0) stop_B s35_B s35_L rfl,phaseSlice (w := 2) (flip := true) s38_B s38_L rfl,mkSlice (w := 0) stop_B s40_B s40_L rfl,mkSlice (w := 0) stop_B s41_B s41_L rfl,mkSlice (w := 8) stop_B s43_B s43_L rfl,phaseSlice (w := 32) (flip := true) s44_B s44_L rfl,mkSlice (w := 0) stop_B s31_B s31_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (2,[(1,2,4)]))) (RL (2,[(3,2,3),(2,4,5)]))) (RN (RL (4,[(2,1,3)])) (RL (0,[(1,1,2),(3,0,5)])))) (RN (RN (RN (RL (2,[(0,3,4),(1,2,5)])) (RL (6,[(1,0,3)]))) (RL (0,[(2,0,1),(3,2,4),(1,0,6)]))) (RN (RL (4,[(2,2,3)])) (RL (1,[(0,0,4)]))))) (RN (RN (RN (RN (RL (2,[(3,2,3)])) (RL (3,[(3,1,4),(2,2,5)]))) (RL (4,[(2,2,3),(2,1,5)]))) (RN (RL (1,[(3,1,2),(1,3,5)])) (RL (0,[(3,1,4)])))) (RN (RN (RL (2,[(0,2,4)])) (RL (0,[(1,0,1),(2,2,5)]))) (RN (RL (0,[(1,0,1),(0,4,5)])) (RL (1,[(3,1,4)])))))) (RN (RN (RN (RN (RN (RL (9,[])) (RL (3,[(3,1,2)]))) (RL (4,[(0,1,2),(3,3,5)]))) (RN (RL (0,[(1,0,2),(3,1,4)])) (RL (0,[(0,0,4),(2,2,5)])))) (RN (RN (RL (0,[(0,0,2),(1,1,5),(3,1,4)])) (RL (0,[(3,1,4),(1,0,5),(0,0,2),(1,1,7)]))) (RN (RL (0,[(2,0,1),(2,2,5),(3,2,4)])) (RL (1,[(2,2,3),(2,4,5)]))))) (RN (RN (RN (RN (RL (0,[(0,2,4),(1,1,5),(1,0,1)])) (RL (4,[(2,1,2),(2,3,5)]))) (RL (7,[(2,1,2)]))) (RN (RL (2,[(3,2,4)])) (RL (1,[(3,2,4),(2,1,5)])))) (RN (RN (RL (0,[(0,0,2),(1,1,2)])) (RL (0,[(1,1,2)]))) (RN (RL (1,[(2,0,4)])) (RL (1,[(2,1,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (3,[(1,1,2),(0,3,5)]))) (RL (2,[(2,1,2),(0,4,5)]))) (RN (RL (0,[(0,2,4),(1,1,5),(3,0,1)])) (RL (0,[(0,0,4),(0,1,2)])))) (RN (RN (RL (7,[(2,1,3)])) (RL (0,[(1,0,1),(1,2,4)]))) (RN (RL (5,[(0,1,2),(3,3,5)])) (RL (1,[(2,2,3),(2,1,2)]))))) (RN (RN (RN (RN (RL (1,[(3,2,4),(1,1,5)])) (RL (4,[(0,1,2),(2,3,5)]))) (RL (6,[(2,2,3)]))) (RN (RL (1,[(1,1,3),(0,2,5),(1,2,3)])) (RL (1,[(0,2,4),(1,1,5)])))) (RN (RN (RL (9,[(1,1,3)])) (RL (0,[(2,0,2),(1,1,5)]))) (RN (RL (1,[(0,1,2),(3,3,4)])) (RL (1,[(1,1,3)])))))) (RN (RN (RN (RN (RN (RL (6,[(1,2,3)])) (RL (3,[(3,1,4),(2,3,5)]))) (RL (4,[(1,1,2)]))) (RN (RL (0,[(3,0,4),(3,1,2)])) (RL (0,[(3,0,4)])))) (RN (RN (RL (1,[(0,1,2),(1,2,3)])) (RL (0,[(1,0,2),(0,1,4)]))) (RN (RL (0,[(1,0,2)])) (RL (1,[(0,1,4)]))))) (RN (RN (RN (RN (RL (6,[(3,2,3)])) (RL (5,[(2,0,1)]))) (RL (0,[(0,2,4),(1,0,5)]))) (RN (RL (4,[(1,2,3),(0,4,5)])) (RL (1,[(3,2,4),(2,1,3)])))) (RN (RN (RL (0,[(0,0,4),(1,1,5),(2,1,2)])) (RL (0,[(3,0,4),(2,1,2)]))) (RN (RL (1,[(2,2,3),(1,1,5)])) (RL (2,[(3,2,3),(0,4,5)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (2,[(1,3,4),(0,2,5)]))) (RL (2,[(0,2,4),(2,3,5)]))) (RN (RL (8,[(0,3,4)])) (RL (0,[(3,1,2),(2,0,5)])))) (RN (RN (RN (RL (4,[(0,1,2),(1,3,5)])) (RL (8,[(1,1,2)]))) (RL (0,[(3,2,4)]))) (RN (RL (5,[(0,0,1)])) (RL (1,[(3,1,2),(3,3,4)]))))) (RN (RN (RN (RN (RL (5,[(1,0,3)])) (RL (4,[(2,1,3),(2,2,5)]))) (RL (5,[(3,0,3)]))) (RN (RL (1,[(0,1,4),(1,2,3)])) (RL (0,[(2,0,1),(2,2,5)])))) (RN (RN (RL (5,[(3,0,1)])) (RL (0,[(3,0,2),(1,1,4)]))) (RN (RL (1,[(1,1,3),(0,2,4)])) (RL (1,[(3,3,4),(1,1,5)])))))) (RN (RN (RN (RN (RN (RL (0,[])) (RL (3,[(2,3,4)]))) (RL (4,[(0,1,2)]))) (RN (RL (0,[(1,1,2),(0,0,4)])) (RL (0,[(0,0,4),(1,1,5)])))) (RN (RN (RL (1,[(0,1,2),(1,3,5)])) (RL (0,[(0,0,2),(0,1,4)]))) (RN (RL (0,[(0,0,2),(1,1,5),(0,1,4)])) (RL (1,[(0,1,4),(2,2,3)]))))) (RN (RN (RN (RN (RL (2,[(3,2,4),(2,3,5)])) (RL (4,[(1,2,3),(1,1,3)]))) (RL (10,[(3,0,4)]))) (RN (RL (3,[(1,1,4)])) (RL (1,[(3,2,4)])))) (RN (RN (RL (0,[(3,1,4),(2,0,2)])) (RL (0,[(1,1,2),(0,0,4),(1,1,6)]))) (RN (RL (1,[(3,1,4),(2,2,5),(1,2,3)])) (RL (2,[(3,3,4),(1,2,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (3,[(0,2,3)]))) (RL (3,[(0,3,4),(1,1,5)]))) (RN (RL (0,[(2,0,1),(3,2,4)])) (RL (0,[(3,0,4),(0,1,2)])))) (RN (RN (RL (7,[(0,1,2),(1,3,5)])) (RL (0,[(3,2,4),(0,0,1)]))) (RN (RL (0,[(0,2,4),(1,1,5)])) (RL (1,[(1,2,3)]))))) (RN (RN (RN (RN (RL (4,[(1,1,3)])) (RL (4,[(3,1,2),(2,3,5)]))) (RL (7,[(0,1,2)]))) (RN (RL (2,[(0,2,3),(1,2,4)])) (RL (1,[(3,1,3),(1,4,5)])))) (RN (RN (RL (0,[(0,2,4),(2,0,1)])) (RL (0,[(2,0,2),(0,1,4)]))) (RN (RL (1,[(1,1,2)])) (RL (1,[(1,1,3),(0,4,5)])))))) (RN (RN (RN (RN (RN (RL (5,[(2,0,3)])) (RL (3,[(0,2,4)]))) (RL (4,[(2,1,2)]))) (RN (RL (1,[(0,2,4)])) (RL (0,[(3,1,4),(2,2,5)])))) (RN (RN (RL (2,[(1,2,3),(2,4,5)])) (RL (0,[(1,0,2),(3,1,5)]))) (RN (RL (0,[(3,1,2),(1,0,5)])) (RL (1,[(0,1,4),(1,3,5)]))))) (RN (RN (RN (RN (RL (0,[(3,0,2)])) (RL (5,[(1,1,3)]))) (RL (0,[(0,2,4),(0,0,1)]))) (RN (RL (4,[(1,1,3),(0,2,5)])) (RL (1,[(1,1,2),(3,3,4)])))) (RN (RN (RL (2,[(0,3,4)])) (RL (0,[(1,1,2),(1,0,1),(0,0,2)]))) (RN (RL (1,[(1,1,3),(0,2,5)])) (RL (2,[(0,2,4),(1,3,5)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (2,[(1,2,4),(0,0,5)]))) (RL (2,[(2,1,2),(0,3,5)]))) (RN (RL (7,[(3,1,2)])) (RL (0,[(3,1,2),(2,4,5)])))) (RN (RN (RN (RL (2,[(2,2,3)])) (RL (6,[(1,0,2)]))) (RL (0,[(3,2,4),(2,0,5)]))) (RN (RL (4,[(2,2,3),(1,1,5)])) (RL (1,[(3,1,2),(3,3,5)]))))) (RN (RN (RN (RN (RL (5,[(2,1,3)])) (RL (3,[(1,1,2),(3,4,5)]))) (RL (5,[(1,0,3),(0,4,5)]))) (RN (RL (1,[(2,1,2),(1,3,5)])) (RL (0,[(1,0,1)])))) (RN (RN (RL (4,[(3,1,2),(1,3,5)])) (RL (0,[(3,0,2),(0,1,4)]))) (RN (RL (1,[(0,2,4),(1,3,5)])) (RL (1,[(3,3,4),(2,2,5)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (3,[(2,3,4),(2,2,5)]))) (RL (4,[(0,1,2),(1,2,3)]))) (RN (RL (0,[(0,0,4),(2,1,2)])) (RL (0,[(0,0,4)])))) (RN (RN (RL (0,[(3,0,2),(1,1,5)])) (RL (0,[(0,0,2),(1,1,5),(2,1,4)]))) (RN (RL (0,[(0,0,2)])) (RL (1,[(2,2,3),(2,1,5)]))))) (RN (RN (RN (RN (RL (0,[(3,1,2),(0,0,2)])) (RL (4,[(1,2,3),(0,1,5)]))) (RL (9,[(0,1,2)]))) (RN (RL (3,[(2,2,3),(1,4,5)])) (RL (1,[(3,2,4),(1,3,5)])))) (RN (RN (RL (0,[(0,0,2),(3,1,4)])) (RL (0,[(1,1,2),(2,0,4)]))) (RN (RL (1,[(1,2,3),(0,1,4),(1,3,6)])) (RL (2,[(0,2,3),(1,4,5)]))))))) (RN (RN (RN (RN (RN (RN (RL (8,[])) (RL (3,[(1,1,3),(0,2,5)]))) (RL (2,[(2,3,4),(2,2,5)]))) (RN (RL (0,[(1,0,1),(0,2,4)])) (RL (0,[(3,1,2),(2,0,4)])))) (RN (RN (RL (7,[(1,1,3)])) (RL (0,[(3,2,4),(3,0,1)]))) (RN (RL (6,[(2,0,3)])) (RL (1,[(2,1,2),(3,3,4)]))))) (RN (RN (RN (RN (RL (1,[(2,2,3)])) (RL (4,[(1,1,2),(0,3,5)]))) (RL (6,[(0,0,3),(2,2,5)]))) (RN (RL (2,[(0,1,3),(0,4,5)])) (RL (1,[(3,1,3),(1,2,5)])))) (RN (RN (RL (0,[(1,0,1),(3,2,4)])) (RL (0,[(3,1,2),(2,0,2)]))) (RN (RL (1,[(0,1,2),(3,3,4),(1,1,6)])) (RL (1,[(1,1,3),(3,2,5)])))))) (RN (RN (RN (RN (RN (RL (2,[(0,2,3)])) (RL (3,[(1,1,3),(3,4,5)]))) (RL (4,[(2,1,2),(1,3,5)]))) (RN (RL (0,[(1,0,1),(0,2,5)])) (RL (0,[(3,0,4),(1,1,5)])))) (RN (RN (RL (1,[(3,1,2)])) (RL (0,[(1,0,2),(1,1,4)]))) (RN (RL (0,[(3,0,4),(2,2,5),(1,1,2)])) (RL (1,[(0,1,4),(2,2,5)]))))) (RN (RN (RN (RN (RL (7,[(0,3,4)])) (RL (5,[(1,1,3),(0,4,5)]))) (RL (0,[(0,2,4),(3,0,1)]))) (RN (RL (4,[(2,1,3),(1,2,5)])) (RL (1,[(2,2,3),(0,1,2)])))) (RN (RN (RL (0,[(1,0,1),(0,2,5),(1,1,2)])) (RL (0,[(1,1,2),(1,0,1)]))) (RN (RL (1,[(3,1,4),(1,3,5)])) (RL (2,[(2,2,4),(1,3,5)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (3,[(0,2,3),(1,1,5)]))) (RL (2,[(1,2,4),(3,3,5)]))) (RN (RL (0,[(0,2,4)])) (RL (0,[(3,1,2)])))) (RN (RN (RN (RL (6,[(2,0,2)])) (RL (9,[(2,1,3)]))) (RL (0,[(3,2,4),(1,1,5)]))) (RN (RL (5,[(0,1,3)])) (RL (1,[(2,1,2)]))))) (RN (RN (RN (RN (RL (0,[(0,0,2),(1,1,5)])) (RL (4,[(3,1,3),(0,1,2),(1,3,6)]))) (RL (6,[(0,0,3)]))) (RN (RL (1,[(1,2,3),(3,1,4)])) (RL (0,[(2,0,1)])))) (RN (RN (RL (7,[(1,2,3)])) (RL (0,[(2,0,2)]))) (RN (RL (1,[(0,1,2)])) (RL (1,[(3,3,4)])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (3,[(2,3,4),(1,1,5)]))) (RL (4,[(0,1,2),(3,1,3),(2,0,6)]))) (RN (RL (0,[(0,0,4),(3,1,2)])) (RL (0,[(3,0,4),(2,2,5)])))) (RN (RN (RL (1,[(0,1,2),(1,3,5),(3,3,4)])) (RL (0,[(0,0,2),(1,1,4)]))) (RN (RL (0,[(0,0,2),(3,1,4),(1,0,6)])) (RL (1,[(3,1,4),(2,2,3)]))))) (RN (RN (RN (RN (RL (4,[(3,1,2)])) (RL (5,[(0,1,3),(2,2,5)]))) (RL (11,[(0,1,3)]))) (RN (RL (4,[(1,1,2),(3,3,5)])) (RL (1,[(1,1,3),(3,2,4)])))) (RN (RN (RL (0,[(1,1,2),(3,0,4)])) (RL (0,[(1,1,2),(1,0,4)]))) (RN (RL (1,[(1,2,3),(1,1,3)])) (RL (2,[(2,2,3),(1,4,5)]))))))) (RN (RN (RN (RN (RN (RN (RL (11,[])) (RL (3,[(2,2,3)]))) (RL (4,[(1,1,3),(3,2,5)]))) (RN (RL (0,[(3,1,4),(3,0,2)])) (RL (0,[(3,1,2),(1,0,4)])))) (RN (RN (RL (7,[(2,2,3)])) (RL (0,[(2,0,1),(1,2,4)]))) (RN (RL (0,[(1,0,1),(2,2,4)])) (RL (1,[(1,2,3),(3,1,5)]))))) (RN (RN (RN (RN (RL (4,[(2,2,3),(0,1,2)])) (RL (4,[(2,2,3),(2,1,2)]))) (RL (7,[(1,1,2)]))) (RN (RL (2,[(0,2,3),(1,2,4),(0,0,6)])) (RL (1,[(3,2,4),(1,1,5),(2,1,3)])))) (RN (RN (RL (0,[(3,2,4),(1,0,5)])) (RL (0,[(2,0,2),(1,1,4)]))) (RN (RL (1,[(3,1,2),(2,4,5)])) (RL (1,[(2,1,3),(2,2,5)])))))) (RN (RN (RN (RN (RN (RL (2,[(3,3,4),(1,2,5)])) (RL (3,[(2,2,4)]))) (RL (4,[(1,2,3),(3,1,5)]))) (RN (RL (1,[(0,2,4),(2,1,3)])) (RL (0,[(3,1,4),(1,0,5)])))) (RN (RN (RL (2,[(1,2,3)])) (RL (0,[(3,0,2),(2,4,5)]))) (RN (RL (0,[(1,0,1),(3,2,5)])) (RL (1,[(3,1,4),(2,2,5)]))))) (RN (RN (RN (RN (RL (1,[(0,2,4),(1,3,5),(1,1,3)])) (RL (5,[(0,0,3)]))) (RL (0,[(2,0,1),(2,2,4)]))) (RN (RL (4,[(1,2,3)])) (RL (1,[(1,1,2),(3,3,5)])))) (RN (RN (RL (2,[(3,3,4)])) (RL (0,[(1,1,2),(1,0,1),(2,0,2)]))) (RN (RL (2,[(3,3,4),(2,2,5)])) (RL (2,[(2,3,4)]))))))))))
def stop_t : Tabs := (292,97,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (22,23)) (RL (27,11))) (RN (RL (57,41)) (RL (59,31)))) (RN (RN (RL (26,30)) (RL (7,37))) (RL (2,42)))) (RN (RN (RN (RL (7,39)) (RL (3,35))) (RL (20,30))) (RN (RN (RL (20,4)) (RL (28,8))) (RL (21,5))))) (RN (RN (RN (RN (RL (24,16)) (RL (32,33))) (RL (19,17))) (RN (RN (RL (7,15)) (RL (21,16))) (RL (6,4)))) (RN (RN (RN (RL (19,51)) (RL (2,35))) (RL (6,14))) (RN (RN (RL (29,61)) (RL (38,39))) (RL (38,42)))))) (RN (RN (RN (RN (RN (RL (40,42)) (RL (7,4))) (RL (7,5))) (RN (RN (RL (21,23)) (RL (19,16))) (RL (32,0)))) (RN (RN (RN (RL (20,16)) (RL (40,12))) (RL (34,35))) (RN (RN (RL (59,51)) (RL (28,62))) (RL (28,61))))) (RN (RN (RN (RN (RL (24,8)) (RL (2,0))) (RL (28,12))) (RN (RN (RL (28,30)) (RL (24,49))) (RL (44,45)))) (RN (RN (RN (RL (18,16)) (RL (6,39))) (RL (2,8))) (RN (RN (RL (3,1)) (RL (57,33))) (RL (2,14))))))) (RN (RN (RN (RN (RN (RN (RL (40,41)) (RL (48,49))) (RL (34,10))) (RN (RN (RL (19,23)) (RL (18,35))) (RL (3,39)))) (RN (RN (RN (RL (58,42)) (RL (21,17))) (RL (21,55))) (RN (RN (RL (36,37)) (RL (28,31))) (RL (25,17))))) (RN (RN (RN (RN (RL (38,46)) (RL (54,62))) (RL (27,31))) (RN (RN (RL (59,63)) (RL (21,61))) (RL (34,42)))) (RN (RN (RN (RL (44,12)) (RL (6,10))) (RL (22,30))) (RN (RN (RL (58,62)) (RL (50,51))) (RL (59,43)))))) (RN (RN (RN (RN (RN (RL (7,23)) (RL (25,49))) (RL (48,16))) (RN (RN (RL (21,53)) (RL (19,49))) (RL (2,4)))) (RN (RN (RN (RL (57,49)) (RL (54,55))) (RL (60,30))) (RN (RN (RL (60,62)) (RL (38,14))) (RL (36,4))))) (RN (RN (RN (RN (RL (57,61)) (RL (2,1))) (RL (44,46))) (RN (RN (RL (29,31)) (RL (25,9))) (RL (3,33)))) (RN (RN (RN (RL (40,8)) (RL (7,35))) (RL (2,10))) (RN (RN (RL (3,11)) (RL (58,30))) (RL (6,0)))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D4 : BTree StP := BL []
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := levelEmpty
noncomputable def stop_G5x0 : List StP := [([w82,w3,w1,w0,0xffff00ffffff0000,w72],[1,3,4,7,8,11,44,48,69,71,82,95]),([w13,w128,w2,w3,w0,w45],[2,5,7,13,15,31,34,51,66]),([w58,w3,0xf0f0fffff0f0f0fc,w0,w4,w6],[3,4,5,7,13,15,27,43,63,66,75]),([w58,w3,0xf0f00000f0f0f030,w0,w4,w6],[1,2,3,5,8,10,15,18,25,27]),([w2,w3,w1,w83,w0,0xffffffff44444444],[2,10,13,14,21,31,44,48,57,79])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x0_ok : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := by decide +kernel
noncomputable def stop_D5 : BTree StP := (BL stop_G5x0)
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LL stop_B stop_W stop_I4 stop_G5x0_ok)
noncomputable def stop_G6x0 : List StP := [([0xff00ff00000000,w82,w3,w1,w0,w4,w72],[2,3,4,5,7,9,11,14,15,21,27,51,59,76,96,127,164,0]),([w153,w82,w3,w1,w0,w4,w6],[1,2,3,4,5,8,9,11,15,16,27,33,52,53,127,183]),([0x5555555540404040,w3,w1,w152,w0,w4,w6],[1,2,3,4,5,8,9,10,15,18,27,59,87,104]),([w128,w2,w3,w1,w0,w4,w45],[1,2,4,5,6,8,11,13,14,15,53,117,136,0]),([w128,w2,w3,w1,w0,w45],[1,2,3,4,5,6,7,10,11,13,14,15,18,27,35,136,252,381,0]),([w2,w94,w3,w1,w83,w6],[1,2,3,6,8,10,13,14,15,17,19,32,46,57,86,106,185,198,237]),([0xf0f0f0f000c000c,w58,w3,w1,w0,w4,w6],[1,2,3,4,5,6,8,10,13,14,23,27]),([0x5555555500440044,w3,w155,w1,w0,w4,w6],[1,2,4,5,6,7,8,9,13,40,83]),([w158,w107,w3,w1,w0,w4,w6],[1,2,3,8,9,10,12,17,20,25,46]),([0x5555555500500050,w157,w3,w1,w0,w4,w6],[1,2,3,4,5,6,7,9,30,59,85]),([w14,w2,w3,w1,w83,w0,w6],[1,2,3,4,7,8,9,10,14,15,17,21,31,38,54,72]),([w2,w3,w24,w1,w83,w0,w6],[1,2,3,4,7,8,9,10,16,17,21,24,31,48,72,105,106,198,237]),([w20,w2,w3,w1,w83,w0,w6],[1,2,3,8,10,15,17,21,29,31,48,51,57,67,106,198]),([w130,w2,w3,w1,w83,w0,w6],[1,2,3,4,8,9,10,14,17,21,24,31,54,67,185,0]),([0xc0c0c0c0ccc0ccc,w159,w2,w1,w0,w4,w6],[1,2,3,4,6,7,8,11,12,13,14,15,23,27,35])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := by decide +kernel
noncomputable def stop_G6x1 : List StP := [([w82,w3,w1,w152,w0,w4,w6],[1,2,3,4,5,8,10,11,14,15,27,34,51,52,104]),([w153,0x5555555540404040,w3,w1,w0,w4,w6],[1,2,3,4,7,8,9,11,15,18,27,59,67,90,311,312]),([w129,0xaaaaaaaaffbaffba,w3,w1,w73,w4,w6],[1,2,3,4,6,7,8,9,10,12,15,17,21,23,49,59,187]),([w129,0xaaaaaaaa008a008a,w3,w1,w73,w4,w6],[1,2,3,4,5,6,7,8,9,10,12,14,15,17,23,49,118]),([w2,w3,w1,w154,w4,w45],[1,3,4,5,6,7,8,10,13,14,15,17,27,35,69,104,150,184,266,373]),([w128,w2,w3,w1,w0,w6,w45],[1,2,3,4,5,6,9,10,11,19,99,136,252]),([w58,w3,w155,w1,w0,w4,w6],[1,2,4,5,6,8,9,10,15,16,40]),([w2,w3,w1,w156,0xfff0fff0ff30ff30,w4,w6],[1,2,3,4,5,6,7,8,13,14,18,37]),([w107,w157,w3,w1,w0,w4,w6],[1,2,3,4,5,6,9,11,14,30,33]),([w158,0x5555555500500050,w3,w1,w0,w4,w6],[1,2,3,8,10,12,18,20,21,25,77])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := by decide +kernel
noncomputable def stop_G6x2 : List StP := [([0xffff00000000,w82,w3,w1,w0,w4,w72],[1,2,3,4,5,7,8,9,10,11,13,15,51,52,54,127]),([0xffff0000c0c0,w82,w3,w1,w0,w4,w6],[1,2,3,4,7,9,11,12,21,23,25,36,127,183]),([w2,w3,w1,w0,0xffff0000cf0f0000,w4,w45],[4,6,7,8,11,12,13,14,15,53,66,93,117,136]),([w58,w3,w19,w0,w4,w6,w74],[1,2,3,4,5,6,7,8,10,11,14,23,322]),([w13,w58,w3,w0,w4,w6,w74],[1,2,3,4,5,6,7,8,9,13,14,17,23,25,218]),([w58,w3,w1,w0,0xffff000000cc0000,w4,w6],[1,2,4,7,8,11,13,14,25,27,28,48,71]),([0xffff000000cc,w58,w3,w1,w0,w4,w6],[1,2,3,4,5,6,7,8,9,23,25,36,0]),([w13,w107,w3,w0,w4,w6,w108],[1,2,3,4,5,6,7,8,9,14,15,17,20,89,218]),([0xffff000000f0,w107,w3,w1,w0,w4,w6],[1,2,3,4,5,6,7,8,9,23,36,39,127,230])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := by decide +kernel
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BL [])) (BL [])) (BL stop_G6x2))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LL stop_B stop_W stop_I5 stop_G6x1_ok)) levelEmpty) levelEmpty) (LL stop_B stop_W stop_I5 stop_G6x2_ok))
noncomputable def stop_G7x0 : List StP := [([w82,w3,w1,w0,w4,w6,w72],[1,2,4,5,7,8,9,10,11,14,15,27,30,40,45,104,107,127,164,183,190,211,253,357,358,359,0]),([0x3f3f3f3f3f003f00,w2,w3,w1,w0,w4,w6],[1,2,3,4,7,8,9,10,11,12,16,18,19,29,45,98,100,101,102,105,107,108,109,135,233]),([w2,w3,0xcfcfcfcfcf00cf00,w1,w0,w4,w6],[1,2,3,4,5,6,7,10,11,12,16,19,20,22,98,99,100,101,103,105,107,108,109,110,135,192,225]),([w40,w58,w3,w1,w0,w4,w6,w74],[1,2,3,4,5,6,7,9,10,11,12,14,18,23,30,41,104,143,164,227,243]),([w58,w3,w1,w0,w4,w6,w74],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,23,104,107,164,178,227,243,251,365,366,367,0]),([0xfff0fff0ccc0ccc,w2,w3,w1,w0,w4,w6],[1,2,3,4,5,7,10,11,12,13,14,18,24,32,55,61,98,99,100,101,102,103,105,107,108,109,116,149,228,241]),([w2,w3,w1,w0,0xff0fff0fcc0ccc0c,w4,w6],[1,2,3,4,5,7,10,11,12,13,19,22,32,60,98,99,100,101,103,105,107,108,109,124,149,150,379]),([w107,w3,w1,w0,w4,w6,w108],[1,2,3,4,5,6,7,8,9,10,12,14,15,17,19,20,60,104,107,127,223,230,251,253,370,371,383,0]),([w2,w3,w1,w83,w0,w6],[1,2,3,4,6,7,8,13,14,17,19,29,32,33,46,105,106,185,355,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := by decide +kernel
noncomputable def stop_G7x1 : List StP := [([w2,w3,w1,w0,w4,w72,w38],[1,2,4,5,6,7,9,11,12,16,29,31,34,44,97,98,99,100,103,104,122,129,166,200]),([w2,w3,w1,w152,w0,w4,w6,w72],[1,2,3,5,6,9,10,11,13,15,22,25,98,99,104,106,166,0]),([w2,w3,w1,0xff00ff0030003000,w0,w4,w6,w160],[1,2,3,4,5,6,8,9,10,14,15,17,20,21,98,104,106]),([w2,w3,0xf0f0f0f0c000c000,w1,w0,w4,w6,w45],[1,2,4,5,6,8,10,11,13,15,40,55,98,99,101,104,117,204,267,0]),([w40,w2,w3,w1,w0,w4,w6,0xfffffffff030f030],[1,2,3,4,5,6,8,9,10,12,14,15,18,23,41,100,101,102,103,104,226]),([w2,w3,0xf0f0f0f030003000,w1,w0,w4,w6,0xffffffff33003300],[1,2,4,6,8,11,13,15,16,26,29,32,39,40,65,99,101,104]),([w2,w109,w1,w0,w4,w65,w38],[1,2,3,4,5,6,7,9,10,11,12,14,22,23,37,43,44,81,84,103,104,110,111,159,182,221,288,289,389]),([0xc0c0c0c0ccc0ccc,w2,w3,w1,w0,w4,w6,w38],[1,2,3,4,5,7,8,12,13,14,18,23,29,34,40,54,100,101,102,103,104,231,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := by decide +kernel
noncomputable def stop_G7x2 : List StP := [([w2,w3,0xf030f030f030f030,w1,w0,w4,w6,w74],[1,2,3,5,6,8,9,13,14,18,24,25,33,54,55,61,99,100,101,104,106,114,125,217,363]),([w2,w3,w155,w1,w0,w4,w6,w74],[1,2,4,5,6,7,8,9,11,13,16,23,38,40,99,101,104,0]),([w2,w3,w1,w0,w4,w65,w133],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,22,29,44,56,98,99,100,103,104,116,158,219,284]),([w2,0xcc0ccc0ccc0ccc0c,w1,w0,w4,w6,w65],[1,2,3,4,5,7,9,10,11,12,13,14,15,19,22,28,32,43,53,99,100,102,103,106,124,142,150,199,207,220,235,350]),([w2,w3,w134,w1,w0,w4,w65,w38],[1,2,3,4,5,6,7,8,9,11,12,13,15,16,26,29,39,44,56,68,80,197]),([w2,w3,w1,w0,w4,w6,0xffffffff0ccc0ccc],[1,2,3,4,5,6,7,9,10,11,12,13,14,22,24,98,99,100,101,102,103,104,105,107,108,109,116,147,149,228]),([w2,0xccccccccc000c000,w3,w1,w0,w4,w6,w133],[1,2,3,5,6,10,14,15,16,25,30,43,74,98,102,103,104,158]),([w2,w3,w1,w0,w4,w6,0xffffffffcc0ccc0c],[1,2,3,4,5,6,7,9,10,11,12,13,19,22,73,98,99,100,101,103,104,105,106,107,108,109,124,132,149]),([w2,w157,w3,w1,w0,w4,w6,w108],[1,2,3,4,5,6,7,9,14,15,17,20,22,24,102,103,104,0]),([w2,w109,w3,w1,w0,w4,w45,w38],[1,3,4,5,6,10,11,12,14,15,17,20,31,43,68,100,103,104,244]),([w159,w2,w3,w134,w1,w0,w4,w6],[1,3,6,8,10,11,12,13,14,18,19,26,39,99,101,102,120,231,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := by decide +kernel
noncomputable def stop_G7x3 : List StP := [([0xffc0ffc0,w2,w3,w1,w0,w4,w6],[1,2,3,4,7,8,9,10,11,12,13,23,31,38,45,60,98,99,100,101,103,104,105,106,107,108,109,134,189]),([w153,w2,w3,w1,w0,w4,w6,w72],[1,2,3,4,5,6,7,9,11,14,15,22,33,98,99,103,104,106,130,166,0]),([0x3f3f3f3f3f003f00,w2,w3,w1,w0,w4,w6,w38],[1,2,3,4,6,8,9,10,11,12,14,19,21,34,98,99,100]),([w2,0xc0c0c0c0ffc0ffc0,w3,w1,w0,w4,w6],[1,2,3,4,7,8,9,10,11,12,15,17,24,36,45,98,99,100,101,102,105,106,107,108,109,130,134,191,196]),([w131,w2,w3,w1,w73,w4,w6],[1,2,3,4,5,6,7,8,9,10,12,13,14,17,18,23,31,60,99,100,102,105,106,118,125,126,144,148,153,187,258,313]),([w129,w2,w3,w1,w0,w4,w6],[1,2,3,4,5,6,7,8,9,10,12,14,17,18,23,31,36,49,98,99,100,101,102,104,105,106,107,108,109,134,147]),([w129,w2,w3,w1,w73,w4,w6],[1,2,3,4,5,6,7,8,9,12,14,15,17,18,24,33,36,49,99,102,105,106,113,118,125,126,134,147,148,153,187,0]),([0xff00ff00300030,w2,w3,w1,w0,w4,w6,w160],[1,3,5,6,8,14,16,17,20,21,25,37,66,88,98,99,102,104,106,113]),([w2,w3,0xcfcfcfcfcf00cf00,w1,w0,w4,w6,w38],[1,2,3,4,6,7,11,16,19,20,29,34,38,98,100,102,225]),([0x30303030ff30ff30,w2,w3,w1,w0,w4,w6],[1,2,3,4,5,6,7,10,12,13,14,15,17,18,24,26,30,98,99,100,101,102,105,106,107,108,109,113,126,134,372]),([w7,w2,0xcccccccc00cc00cc,w1,w0,w4,w6],[1,2,3,6,8,9,13,14,17,18,19,23,24,25,26,30,37,58,62,98,101,103,104,126,148,202,234]),([w95,w2,w3,w1,w0,w4,w45],[1,2,3,4,5,6,7,8,9,10,11,12,13,16,19,30,50,92,98,101,103,104,110,115,117,132,138,140,141,204,0]),([w2,w3,0xf0f0f0f0c000c000,w1,w0,w4,w45],[1,2,4,5,6,7,8,9,10,11,12,13,16,18,26,31,44,75,98,103,104,111,117,132,136,140,197,232,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := by decide +kernel
noncomputable def stop_G7x4 : List StP := [([0x30f030f0,w2,w3,w1,w0,w4,w45],[1,2,3,4,5,6,7,8,9,10,11,12,13,16,17,19,50,98,103,104,110,115,117,132,136,140,232,0]),([w2,0xcc00cc00fcf0fcf0,w3,w1,w0,w4,w6],[1,2,4,7,8,9,10,12,13,16,17,23,31,45,98,99,100,101,102,103,105,107,108,109,115,248,347,374]),([w2,w94,w3,w1,w154,w4,w6],[1,3,5,6,8,10,11,12,13,14,17,21,37,46,53,57,69,98,99,102,104,106,115,184,205,215,0]),([w2,w3,w1,w0,0xffccffcc0f0c0f0c,w4,w6],[1,2,3,4,7,10,11,13,16,19,20,21,22,27,70,98,99,100,101,103,105,107,108,109,133,249,375]),([w40,0xcc00ccf0fcf0fc,w2,w3,w1,w0,w4,w6],[1,2,3,4,5,9,10,16,18,19,21,23,30,41,98,99,102]),([0xcc00ccf0fcf0fc,w2,w3,w1,w0,w4,w6],[1,2,3,4,7,8,9,10,12,13,16,18,19,30,45,98,100,101,102,105,107,108,109,163,376]),([0x33003300f3f0f3f0,w2,w3,w1,w0,w4,w6],[1,2,4,6,7,8,10,13,14,21,23,26,27,30,31,98,99,100,101,102,105,107,108,109,115,133,250,349,378]),([w2,w3,w132,w1,w156,w0,w4,w6],[2,5,7,8,13,14,17,18,21,25,37,40,76,98,99,101,121,229,0]),([w49,w2,w3,0xf000f000fcccfccc,w1,w0,w4,w6],[1,2,3,4,5,7,11,14,16,20,21,23,28,38,42,98,247]),([w49,0xf000f0ccfcccfc,w2,w3,w1,w0,w4,w6],[1,2,3,4,5,7,8,9,14,17,19,20,21,42,99,100,102])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := by decide +kernel
noncomputable def stop_G7x5 : List StP := [([0xffccffcc,w2,w3,0xf0f0f0f000300030,w1,w0,w4,w6],[1,2,3,6,7,8,12,13,17,20,24,25,26,32,40,51,99,101,104]),([w49,w84,w2,w132,w1,w0,w4,w6],[1,2,3,5,6,8,13,14,15,17,19,25,26,28,32,36,64,65,348]),([w2,w3,w132,w1,w0,w161,w4,w6],[1,2,3,5,7,8,14,15,17,18,21,25,26,28,36,42,47,98,99,101,103,106,112,121,351]),([w49,w2,w3,w1,w0,0xfff0fff0ff30ff30,w4,w6],[1,2,3,4,5,6,7,8,13,14,15,18,36,42,98,101,102,103,106,229,388,0]),([w2,w3,0xf000f000fcccfccc,w1,w0,w4,w6],[1,2,3,4,5,7,10,11,12,14,16,20,21,24,38,98,99,100,101,102,103,105,107,108,109,112,137,195,247,352]),([0xf000f0ccfcccfc,w2,w3,w1,w0,w4,w6],[1,2,3,4,5,7,8,9,10,12,16,17,18,19,20,21,98,100,101,102,105,107,108,109,137,242]),([0x3333333330003000,w2,w3,w1,w0,w4,w6,w133],[1,2,3,4,8,9,12,14,15,18,33,48,98,102,103,104,158]),([w158,w2,w3,w1,w0,w4,w6,w108],[1,2,3,6,8,9,12,13,15,17,20,25,48,65,102,103,104,0]),([w2,w109,w3,w134,w1,w0,w4,w6],[1,3,6,8,10,11,12,13,14,15,19,26,36,39,43,56,99,101,102,103,110,120,197,356])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := by decide +kernel
noncomputable def stop_G7x6 : List StP := [([w2,0xcccc0000cc000000,w3,w1,w0,w4,w6,w38],[1,2,3,4,5,6,9,10,11,14,19,23,27,30,33,34,94,98,100,209]),([0x3333000033ff0000,w2,w3,w1,w0,w4,w6,w38],[1,2,3,4,5,6,9,10,11,12,16,19,22,29,34,102,105,106,108,159,175]),([0xf0f00000fff0000,w2,w3,w1,w0,w4,w6,w38],[1,2,4,5,6,8,9,11,12,15,16,29,34,39,40,99,100,101,104,105,106,108,122,210])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := by decide +kernel
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G7x0) (BN (BL stop_G7x1) (BL stop_G7x2))) (BN (BL []) (BN (BL (stop_G7x3 ++ stop_G7x4)) (BL stop_G7x5)))) (BL [])) (BL [])) (BL stop_G7x6))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x1_ok) (LL stop_B stop_W stop_I6 stop_G7x2_ok))) (LN levelEmpty (LN (LA (LL stop_B stop_W stop_I6 stop_G7x3_ok) (LL stop_B stop_W stop_I6 stop_G7x4_ok)) (LL stop_B stop_W stop_I6 stop_G7x5_ok)))) levelEmpty) levelEmpty) (LL stop_B stop_W stop_I6 stop_G7x6_ok))
noncomputable def stop_G8x0 : List StP := [([0xff00ff00cc00cc,w2,w3,w1,w0,w4,w6],[1,2,3,4,5,6,7,8,10,11,13,14,15,18,24,41,58,98,99,100,101,102,103,105,106,107,108,109,114,139,241,290,329])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := by decide +kernel
noncomputable def stop_G8x1 : List StP := [([w2,w3,w1,w0,w4,w6,w72],[1,2,4,5,6,7,9,10,11,12,14,22,28,31,98,99,100,101,102,103,104,105,106,107,108,109,130,160,200,211,387,0]),([w2,w27,w3,w1,w0,w4,w6,w38],[1,2,3,4,5,6,7,8,9,10,11,12,16,17,19,29,34,37,52,98,99,100,101,102,103,104,105,106,110,120,122,129,130,135,151,152,160,165,167,176,196,201,212,255,0]),([w2,w3,w1,w0,w4,w6,w160],[1,2,4,5,6,7,8,9,10,12,14,17,18,20,28,31,98,99,100,101,102,104,105,106,107,108,109,113,261,315,0]),([w7,w2,w3,w1,w0,w4,w6,w38],[1,2,3,4,5,6,8,9,10,12,16,18,19,25,26,29,30,34,37,64,98,99,100,101,102,103,104,105,106,110,113,118,120,122,129,148,151,161,167,168,262,263,317,0]),([w2,w3,w1,w0,w4,w6,w45],[1,2,3,4,5,6,7,9,11,12,19,22,33,98,99,100,101,103,104,105,107,108,109,110,111,117,132,140,0]),([w2,w3,w1,w0,w4,w6,0xffffffff33003300],[1,2,3,4,7,9,11,12,16,19,22,29,33,45,98,99,100,101,102,104,105,107,108,109,131,179,239,278,0]),([w2,w3,w1,w0,w4,w6,w133],[1,2,3,4,6,7,9,11,14,19,22,29,33,58,98,99,100,101,102,103,104,105,107,108,109,146,158,219,300,336,0]),([w2,w3,w1,w0,w4,w6,w108],[1,2,3,4,6,7,8,9,14,15,17,19,20,33,58,60,98,99,100,101,102,103,104,105,106,107,108,109,124,162,223,303,384,0]),([w2,w3,w134,w1,w0,w4,w6,w38],[1,2,3,4,5,6,8,10,11,12,13,15,16,18,24,26,29,34,39,98,99,100,101,104,105,106,110,120,122,129,135,146,188,210,344,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := by decide +kernel
noncomputable def stop_G8x2 : List StP := [([w2,w94,w1,w0,w4,w6,w65],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,22,23,28,35,100,102,103,106,111,116,142,154,235]),([w40,w2,w3,w1,w0,w4,w6,w74],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,18,24,41,98,100,102,103,106,114,116,125,128,139,143,147,163,178,364,0]),([w2,w3,w1,w0,w4,w6,w74],[1,2,3,4,5,6,7,9,10,11,12,13,14,22,24,98,99,100,101,102,103,104,105,106,107,108,109,114,116,126,139,147,178,0]),([w2,w3,w85,w1,w0,w4,w6,w65],[1,2,3,4,5,6,8,9,10,11,12,13,14,15,18,28,39,44,54,55,61,98,99,100,101,102,103,104,105,106,116,142,146,154,157,171,172,173,180,190,193,245,283,368,0]),([w21,w2,w3,w1,w0,w4,w6,w65],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,28,32,44,63,98,99,100,101,102,103,104,105,106,116,124,142,149,150,154,157,172,174,181,186,190,193,199,285,286,369,0]),([w2,w3,w1,w0,w4,w65,w38],[1,2,3,4,5,6,7,9,11,12,13,15,16,22,28,29,56,68,98,100,103,104,110,116,150,221,287,380,0]),([w2,w109,w3,w1,w0,w4,w6,w38],[1,2,3,4,5,6,7,10,11,12,15,16,20,22,29,34,35,43,98,100,102,103,104,106,110,111,120,122,129,135,159,175,182,188,192,224,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := by decide +kernel
noncomputable def stop_G8x3 : List StP := [([w2,w3,w1,w0,w22,w4,w6],[1,2,5,9,11,13,16,21,22,25,26,28,31,62,70,98,99,100,101,102,103,105,106,107,108,109,130,254,310,386,0]),([w131,w2,w27,w3,w1,w0,w4,w6],[1,2,3,4,5,6,7,8,9,10,11,12,14,17,19,36,37,49,52,98,99,100,101,102,103,104,105,106,126,130,134,152,160,162,165,167,168,176,177,191,196,256,257,360,0]),([w2,w3,w1,w0,w73,w4,w6],[1,2,4,5,7,8,9,10,13,16,17,18,28,31,98,99,100,101,102,105,106,107,108,109,113,118,153,0]),([w2,w3,w1,w73,w4,w6],[1,2,3,4,5,6,7,8,9,12,13,15,16,17,18,24,33,99,102,105,106,113,118,153,0]),([w2,w3,0xcf00cf00cf00cf00,w1,w4,w6],[1,2,3,5,6,9,10,11,12,13,16,19,22,57,98,99,102,105,259,314]),([w131,w7,w2,w3,w1,w0,w4,w6],[1,2,3,4,5,6,8,10,12,14,17,18,19,20,22,26,36,37,39,49,64,73,98,99,100,101,102,103,104,105,106,113,118,126,148,151,152,161,162,168,177,191,264,265,318,361,0]),([w2,w3,w1,w0,w4,w45],[1,2,3,4,5,6,7,9,10,11,12,13,16,19,22,98,103,110,111,117,132,140,0]),([w95,w2,w94,w3,w1,w0,w4,w6],[1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,30,35,47,50,98,99,100,101,102,103,104,105,106,111,115,133,138,141,155,156,169,203,213,214,234,236,248,268,269,362,0]),([w95,w2,w3,w1,w0,w18,w4,w6],[1,2,3,5,6,8,9,11,13,15,16,21,24,25,26,27,30,36,47,50,62,98,99,100,101,102,103,104,105,106,115,133,138,141,144,145,156,169,170,189,206,216,238,249,270,271,320,0]),([w40,w2,w3,0xf030f030f030f030,w1,w0,w4,w6],[1,2,3,4,5,8,9,10,12,15,16,18,20,24,25,26,27,41,98,99,101,102,103,105,106,114,125,128,143,163,217,226,273,0]),([w95,w40,w2,w3,w1,w0,w4,w6],[1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,24,30,41,50,98,99,100,101,102,103,104,105,106,114,115,125,128,133,138,141,143,155,163,169,170,275,276,324,0]),([w95,w84,w2,w3,w1,w0,w4,w6],[1,2,3,4,5,6,7,8,9,10,11,13,15,16,21,27,30,35,41,50,98,99,100,101,102,103,104,105,106,115,131,133,138,141,155,156,170,179,239,240,250,280,281,327,0]),([w49,w2,w3,w1,w0,w161,w4,w6],[1,2,3,5,8,10,11,16,20,23,25,26,28,32,38,42,46,65,98,100,102,103,104,112,119,121,123,137,144,145,195,208,222,246,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x3_ok : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := by decide +kernel
noncomputable def stop_G8x4 : List StP := [([0xccc0ccc0ccc0ccc,w2,w3,w1,w0,w4,w6],[1,2,3,4,5,7,8,9,10,11,12,13,16,18,24,32,40,98,99,100,101,103,105,107,108,109,298,335,0]),([w2,0xcc0ccc0ccc0ccc0c,w3,w1,w0,w4,w6],[1,2,3,4,5,7,10,11,12,13,14,19,22,32,43,53,98,99,100,101,103,105,106,107,108,109,124,207,220,301,337,382,0]),([w2,0xcccccccc0c0c0c0c,w3,w1,w0,w4,w6],[1,2,3,4,5,6,7,10,11,12,13,14,22,23,35,43,98,99,100,101,103,105,106,107,108,109,304,339,353]),([w2,w3,w1,w0,w154,w4,w6],[1,2,3,4,5,7,8,11,13,14,17,19,21,26,33,37,46,78,99,100,101,102,103,105,106,107,108,109,184,205,215,305,340,354,0]),([w2,0xcccccccc00cc00cc,w3,w1,w0,w4,w6],[1,2,3,4,5,6,7,8,9,11,12,13,16,18,23,24,33,98,99,100,101,103,105,107,108,109,114,139,202,308,345,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x4_ok : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := by decide +kernel
noncomputable def stop_G8x5 : List StP := [([w49,w2,w94,w1,w0,w4,w6],[1,2,3,4,5,6,8,9,10,11,12,15,16,20,28,35,38,47,91,100,102,103,106,111,112,119,121,123,319]),([0xffccffcc,w2,w3,w1,w0,w4,w6],[1,2,3,4,7,8,9,10,11,12,20,24,38,45,51,98,99,100,101,102,103,104,105,106,107,108,109,112,144,189,272,321,0]),([0xcc00cc,w2,w3,w1,w0,w4,w6],[1,2,3,4,5,6,7,8,9,10,11,12,15,16,18,20,21,24,99,101,103,104,105,106,107,108,109,114,139,274,323]),([w49,w84,w2,w1,w0,w4,w6],[1,2,3,4,5,7,8,9,10,11,15,16,17,20,23,27,28,35,45,100,102,103,106,112,119,131,145,279,326,377,0]),([w49,w2,w3,w132,w1,w0,w4,w6],[1,2,3,4,6,8,10,13,15,16,17,18,20,21,25,26,28,42,58,99,100,101,102,103,104,105,112,113,119,121,123,137,161,291,330,0]),([w2,w3,w1,w0,w161,w4,w6],[1,2,3,5,11,15,16,20,22,24,25,26,32,46,47,62,98,99,100,101,102,103,105,106,107,108,109,144,145,195,208,222,246]),([w49,w2,w3,w1,w156,w0,w4,w6],[1,2,3,4,5,7,8,9,10,11,15,16,20,28,32,38,42,46,98,100,102,103,104,106,112,119,121,123,131,137,242,292,331,0]),([w49,w2,w3,w85,w1,w0,w4,w6],[1,2,3,4,5,6,8,9,10,11,12,14,15,16,18,20,28,32,39,42,55,61,98,99,100,101,102,103,104,105,106,112,119,121,123,146,171,172,173,174,180,194,245,294,295,332,0]),([w49,w21,w2,w3,w1,w0,w4,w6],[1,2,3,4,5,6,7,8,9,10,11,12,15,16,17,20,28,32,42,63,98,99,100,101,102,103,104,105,106,112,119,121,123,124,137,157,173,174,181,186,194,199,296,297,333,0]),([w2,w109,w3,w1,w0,w4,w6],[1,2,3,4,5,6,7,9,10,11,12,15,16,20,22,35,43,56,98,99,100,101,103,105,106,107,108,109,111,159,175,182,192,224,385]),([w159,w2,w3,w1,w0,w4,w6,w38],[1,2,3,4,6,7,8,9,10,11,12,15,16,17,21,29,34,35,98,100,102,103,104,106,110,120,122,129,131,135,188,209,233,244,343,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x5_ok : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := by decide +kernel
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G8x0) (BN (BL stop_G8x1) (BL stop_G8x2))) (BN (BL []) (BN (BL (stop_G8x3 ++ stop_G8x4)) (BL stop_G8x5)))) (BL [])) (BL [])) (BL []))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x0_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x1_ok) (LL stop_B stop_W stop_I7 stop_G8x2_ok))) (LN levelEmpty (LN (LA (LL stop_B stop_W stop_I7 stop_G8x3_ok) (LL stop_B stop_W stop_I7 stop_G8x4_ok)) (LL stop_B stop_W stop_I7 stop_G8x5_ok)))) levelEmpty) levelEmpty) levelEmpty)
noncomputable def stop_G9x0 : List StP := [([w2,w27,w3,w1,w0,w4,w6],[1,2,3,4,5,6,7,8,9,10,11,12,13,16,17,19,37,52,98,99,100,101,102,103,105,107,108,109,160,165,176,0]),([w7,w2,w3,w1,w0,w4,w6],[1,2,3,4,5,6,8,9,10,12,13,14,18,19,25,26,30,37,64,98,99,100,101,102,105,107,108,109,118,151,161,260,316,0]),([w2,w94,w3,w1,w0,w4,w6],[1,2,3,4,5,6,7,9,10,11,12,13,15,16,22,35,47,98,99,100,101,102,103,107,108,109,111,128,203,213,236,0]),([w2,w3,w1,w0,w18,w4,w6],[1,2,3,5,6,9,11,15,16,20,21,22,24,25,26,27,47,62,98,99,100,101,102,106,107,108,109,128,145,206,216,238,0]),([w40,w2,w3,w1,w0,w4,w6],[1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,18,24,41,98,99,100,101,102,103,106,107,108,109,114,125,128,143,0]),([w84,w2,w3,w1,w0,w4,w6],[1,2,3,4,5,7,8,9,10,11,13,15,16,17,21,27,35,41,70,98,99,100,101,102,107,108,109,131,156,179,240,277,325,0]),([w2,w3,w1,w0,w4,w6,w65],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,22,28,44,98,99,100,101,102,107,108,109,142,154,193,282,328,0]),([w49,w2,w3,w1,w0,w4,w6],[1,2,3,4,5,6,7,8,9,10,11,15,16,20,21,28,38,42,98,99,100,101,102,103,107,108,109,119,123,194,293,0]),([w2,w3,w85,w1,w0,w4,w6],[1,2,3,4,5,6,8,10,11,12,13,14,15,18,24,32,39,55,61,98,99,100,101,102,105,107,108,109,146,171,180,299,334,0]),([w21,w2,w3,w1,w0,w4,w6],[1,2,3,4,5,6,7,8,9,10,11,12,13,16,17,19,32,63,98,99,100,101,102,105,106,107,108,109,157,181,186,302,338,0]),([w95,w2,w3,w1,w0,w4,w6],[1,2,3,4,5,6,7,8,9,11,13,16,19,21,30,33,50,98,99,100,101,102,105,107,108,109,155,214,306,341,0]),([w2,w3,w1,w0,w4,w6,w38],[1,2,3,4,5,6,7,9,11,12,16,19,22,29,33,34,98,99,100,101,102,106,107,108,109,120,201,212,307,342,0]),([w131,w2,w3,w1,w0,w4,w6],[1,2,3,4,5,6,7,8,9,10,12,14,17,19,23,36,49,74,98,99,100,101,102,107,108,109,152,162,177,309,346,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := by decide +kernel
noncomputable def stop_D9 : BTree StP := (BL stop_G9x0)
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_G9x0_ok)
noncomputable def stop_G10x0 : List StP := [([w2,w3,w1,w0,w4,w6],[1,2,3,4,5,6,7,9,11,12,13,16,19,22,33,100,101,107,108,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G10x0_ok : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := by decide +kernel
noncomputable def stop_D10 : BTree StP := (BL stop_G10x0)
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_G10x0_ok)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (16189014227678396211 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0xe0aaeeaac083ff33
def sample (r : Row) (i : Fin 6) : Bool := bit r (inputWords.getD i.val zero)

theorem sampled (r : Row) : List.ofFn (sample r) = inputWords.map (bit r) := by
  have h : List.ofFn (fun i : Fin 6 => inputWords.getD i.val zero) = inputWords := rfl
  rw [← h, List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sampleOK : ∀ r : Row, bit r raw = target (sample r) := by
  unfold target
  decide +kernel

theorem executeGoal (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates inputWords).getD C.output zero = raw := by
  apply bit_ext
  intro r
  have h : bit r ((execute C.gates inputWords).getD C.output zero) =
      (C.wires (List.ofFn (sample r))).getD C.output false := by
    rw [← b_read, execute_bits _ _ _ (fun g hg => (legal g hg).1), sampled]
    rfl
  exact h.trans ((correct (sample r)).trans (sampleOK r).symm)

theorem gatePartition (gs : List Gate) :
    gs.countP isNot + gs.countP (fun g => !isNot g) = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases isNot g <;> simp <;> omega

set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
  obtain ⟨C, legal, length, correct⟩ := h
  change C.gates.length ≤ t at length
  have goal := executeGoal C legal correct
  have nots : 2 ≤ C.gates.countP isNot := by
    let r0 : Row := ⟨0, by decide⟩
    let r1 : Row := ⟨2, by decide⟩
    let r2 : Row := ⟨10, by decide⟩
    let r3 : Row := ⟨26, by decide⟩
    have h0 : wiresLe r0 r1 inputWords := wiresLe_of_all (by decide +kernel)
    have h1 : wiresLe r1 r2 inputWords := wiresLe_of_all (by decide +kernel)
    have h2 : wiresLe r2 r3 inputWords := wiresLe_of_all (by decide +kernel)
    have b0 : bit r0 raw = true := by decide +kernel
    have b1 : bit r1 raw = false := by decide +kernel
    have b2 : bit r2 raw = true := by decide +kernel
    have b3 : bit r3 raw = false := by decide +kernel
    exact two_drops_implies_two_nots (fun g hg => (legal g hg).1) h0 h1 h2 b0 b1 b2 b3 goal
  have bp := baseOK_ok stop_B
  have normalized : nrm true raw = W stop_T := by decide +kernel
  have represented := get_rep (u := true) (execute C.gates inputWords) C.output
  rw [goal] at represented
  unfold Repr at represented
  rw [normalized] at represented
  obtain ⟨b, S, hb, live, subset⟩ := extract (u := true) C.gates inputWords legal (by simp) bp.prop
    (represented.resolve_right (fun hc => hc bp.prop))
  have plain : inputWords.all plainWord = true := bp.plainR
  rw [nrm_map plain] at subset
  have eq : S = inputWords.toFinset := by
    ext a
    constructor
    · exact fun ha => List.mem_toFinset.mpr (subset a ha)
    · intro ha
      obtain ⟨r, s, diff, only⟩ := bp.ess a (List.mem_toFinset.mp ha)
      exact raw_required live inputWords a subset r s diff only
  have steps := list_run (eq ▸ live) inputWords bp.nodup rfl
  obtain ⟨p, bank, run, hit, cost⟩ := contraction (observe_proper bp.prop) steps
    (inputWords.map observe) Reach.start (fun _ hw => Or.inl hw)
  have bound := stop_L p bank run hit
  have part := gatePartition C.gates
  omega

def witness : Circuit := ⟨[⟨.and, [1,3]⟩,⟨.or, [1,5]⟩,⟨.not, [7]⟩,⟨.or, [8,6]⟩,⟨.or, [2,3]⟩,⟨.and, [2,7]⟩,⟨.and, [10,4]⟩,⟨.not, [12]⟩,⟨.or, [13,11]⟩,⟨.or, [12,5]⟩,⟨.and, [0,15]⟩,⟨.or, [9,16]⟩,⟨.and, [14,17]⟩], 18⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 13 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_129499__k13

theorem PEqualNP.Outside.V_meta_129499__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16189014227678396211 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16189014227678396211 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129499__k13.LB.upper, PEqualNP.Outside.V_meta_129499__k13.LB.lower⟩
