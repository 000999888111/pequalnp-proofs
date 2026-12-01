import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_108086__k10_aux
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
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

def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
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

abbrev Row := Fin 128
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

def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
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
    rw [nbeq h0,nbeq h1,nbeq h2,if_neg h0,if_neg h1,if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (o : Nat) : ∃ e, e < 4 ∧ ∀ a b, bin o a b = bin e a b := by
  by_cases h : o < 4
  · exact ⟨o,h,fun _ _ => rfl⟩
  · refine ⟨3,by omega,fun a b => ?_⟩
    have h0 : o ≠ 0 := by omega
    have h1 : o ≠ 1 := by omega
    have h2 : o ≠ 2 := by omega
    simp [bin,h0,h1,h2]
theorem W_zero : W 0 = zero := rfl
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this

def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (R : List Nat) (T L : Nat) : Prop := Lower true (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice true (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R

def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))

structure BaseP (T : Nat) (R : List Nat) : Prop where
  lt : T < 2^128
  plain : plainWord (W T) = true
  nodup : (rootsW R).Nodup
  plainR : (rootsW R).all plainWord = true
  ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a
  prop : proper (W T)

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

theorem lowOf {T R E K} (hB : baseOK T R E = true) (h : Impossible true (W T) K (rootsW R).toFinset) :
    LowN R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN R T (K+1) := by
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
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))

theorem mkSlice {R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN R T (d,L,vs) := by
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

def av (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool (P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)]) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d

abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available true bank (RF f v)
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
    rw [cost,if_pos c]
    exact Nat.le_refl 1
theorem av_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS f bank P)
    (h : av d P v = true) : Available true bank (RF f v) := by
  simp only [av,Bool.or_eq_true,List.any_eq_true] at h
  rw [←rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | h⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]
    exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
    exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [←Nat.eq_of_beq_eq_true h]
    exact hP x hx
  · have e := hP x hx
    rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := avail_inv rfl e
    rwa [inv_inv'] at e'
theorem rf_nb (f : Row → Row) (o a b : Nat) : RF f (nb o a b) = comb o (RF f a) (RF f b) := by
  unfold RF
  rw [W_nb,obs_bin,restrict_comb]
theorem pay_nb {f : Row → Row} {roots bank p P} (o a b : Nat) (hr : Reach true roots p bank) (hP : PS f bank P)
    (ha : Available true bank (RF f a)) (hb : Available true bank (RF f b)) :
    ∃ next, Reach true roots (p+1) next ∧ PS f next P ∧ Available true next (RF f (nb o a b)) ∧
      ∀ v, Available true bank v → Available true next v := by
  obtain ⟨e,he,heq⟩ := bin_four o
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) (Or.inr ⟨rfl,he⟩) ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {f : Row → Row} {bank P} (hP : PS f bank P) (i : Nat) : Available true bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach true roots p bank)
    (hP : PS f bank P) : ∃ next, Reach true roots (p+cs.length) next ∧ PS f next (mkPool P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
    have : PS f next (P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)]) := by
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact h2 v hv
      · rw [List.mem_singleton.mp hv]
        exact h3
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩

abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  rest.all (av c.1 c.2.2.2) && keepB c.1 c.2.2.2 ka a && keepB c.1 c.2.2.2 kb b &&
  (bif av c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b))))
  else av c.1 c.2.2.2 a && av c.1 c.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b)))))
def sepEval (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  let e := fun v => (Nat.testBit v p.1 == Nat.testBit v p.2)
  e z && (!ka || e a) && (!kb || e b) && rest.all e
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && (T.testBit p.1 != T.testBit p.2)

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
  · rw [kept,if_pos rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]

def CutP (R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach true (roots.map observe) c.2.2.1 bank ∧ PS f bank c.2.2.2 ∧
    ∀ p bank, Reach true (roots.map observe) p bank → Available true bank (restrictRows f (observe (W T))) → c.2.1 ≤ p

theorem cut_sound {R T c k rest a b o ka kb} (hc : CutP R T c)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval k rest a b (nb o a b) ka kb c = true) :
    Impossible true (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have key : ∃ q bank', Reach true (roots.map observe) q bank' ∧ PS f bank' c.2.2.2 ∧ Available true bank' (RF f (nb o a b)) ∧
      k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
    cases hz : av c.1 c.2.2.2 (nb o a b)
    · rw [hz,cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at h4
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b hr hP (av_ok dom hP h4.1.1) (av_ok dom hP h4.1.2)
      refine ⟨_,next,n1,n2,n3,?_⟩
      have := h4.2
      exact this
    · rw [hz,cond_true,Nat.blt_eq] at h4
      exact ⟨_,bank,hr,hP,av_ok dom hP hz,h4⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply true bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available true bank' v := by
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
  omega

theorem sep_sound {T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval rest a b (nb o a b) ka kb p = true) :
    Impossible true (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,bne_iff_ne] at hT
  obtain ⟨⟨p1,p2⟩,hd⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  intro k' _ run
  obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W]; exact hd)
  apply hne
  rw [List.mem_toFinset] at hv
  rcases List.mem_cons.mp hv with rfl | hv
  · rw [bit_W,bit_W]; exact h1
  rcases mem_kept hv with rfl | hv'
  · cases ka
    · cases kb
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        rw [←e,bit_W,bit_W]; exact h4 x hx
      · rcases List.mem_cons.mp hv with e | hv
        · rw [e,bit_W,bit_W]; exact h3.resolve_left (by simp)
        · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
          rw [←e,bit_W,bit_W]; exact h4 x hx
    · rw [bit_W,bit_W]; exact h2.resolve_left (by simp)
  · cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv'
      rw [←e,bit_W,bit_W]; exact h4 x hx
    · rcases List.mem_cons.mp hv' with e | hv
      · rw [e,bit_W,bit_W]; exact h3.resolve_left (by simp)
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        rw [←e,bit_W,bit_W]; exact h4 x hx

abbrev StD := List Nat × List Nat × List Nat × List (List Nat)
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
    · simp only [cond_false,List.mem_cons,ih]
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
def mkCut (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool (initPool s.1 s.2.2) c.2)
def hintOK (k : Nat) (cuts : List CutV) (seps : List (Nat × Nat)) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 100 then (match cuts[i]? with
    | some c => cutEval k rest a b z ka kb c
    | none => false)
  else (match seps[i-100]? with
    | some q => sepEval rest a b z ka kb q
    | none => false)
def kidOK (k : Nat) (next : List (List Nat)) (cuts : List CutV) (seps : List (Nat × Nat)) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK k cuts seps rest a b z kk.1 kk.2) ||
  next.any (beqL (kidN rest a b z kk.1 kk.2))
def pairOK (k : Nat) (next : List (List Nat)) (cuts : List CutV) (seps : List (Nat × Nat)) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  [0,1,2,3].all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK k next cuts seps p.2.2 hints p.1 p.2.1 z)
def allZip (f : Nat × Nat × List Nat → List Nat → Bool) : List (Nat × Nat × List Nat) → List (List Nat) → Bool
  | [],_ => true
  | p::ps,[] => f p [] && allZip f ps []
  | p::ps,h::hs => f p h && allZip f ps hs
theorem allZip_ok {f ps hs} (h : allZip f ps hs = true) : ∀ p ∈ ps, ∃ x, f p x = true := by
  induction ps generalizing hs with
  | nil => intro p hp; cases hp
  | cons q ps ih =>
    intro p hp
    cases hs with
    | nil =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
    | cons x hs =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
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
def stOK (T : Nat) (K : List CutV) (P : List (Nat × Nat)) (k : Nat) (next : List (List Nat)) (st : StD) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  allZip (pairOK k next (st.2.1.filterMap fun i => K[i]?) (st.2.2.1.filterMap fun i => P[i]?) st.1) (pairs st.1) st.2.2.2
def levelOK (T : Nat) (K : List CutV) (P : List (Nat × Nat)) (k : Nat) (next : List (List Nat)) (D : List StD) : Bool :=
  D.all (stOK T K P k next)
def LevelN (R : List Nat) (T k : Nat) (D : List StD) : Prop :=
  ∀ st ∈ D, Impossible true (W T) k (st.1.map W).toFinset
theorem cutsGood {R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceN R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut Z), CutP R T c := by
  intro c hc
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=true) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1

theorem stStep {R T E K P k next st} (hB : baseOK T R E = true) (hK : ∀ c ∈ K, CutP R T c) (hP : P.all (sepOK T) = true)
    (hn : ∀ s ∈ next, Impossible true (W T) k (s.map W).toFinset)
    (h : stOK T K P k next st = true) : Impossible true (W T) (k+1) (st.1.map W).toFinset := by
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
  have good : ∀ c ∈ st.2.1.filterMap (fun i => K[i]?), CutP R T c := by
    intro c hc
    obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hc
    exact hK c (List.mem_of_getElem? hi)
  have hs : ∀ q ∈ st.2.2.1.filterMap (fun i => P[i]?), sepOK T q = true := by
    intro q hq
    obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hq
    exact List.all_eq_true.mp hP q (List.mem_of_getElem? hi)
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have hd4 : d < 4 := by
    rcases hd with h | ⟨_,h⟩ <;> omega
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  obtain ⟨x,hx⟩ := allZip_ok hz p hp

  have core : ∀ (o : Nat) (ja jb : Bool), o < 4 → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible true (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (by
      have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by omega
      simpa using this)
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
        · simp only [kept,if_true,List.mem_cons,not_or]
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
    rcases hk with (hk | hk) | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      cases hb : Nat.blt i 100
      · rw [hb,cond_false] at hi
        cases hg : (st.2.2.1.filterMap (fun i => P[i]?))[i-100]? with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some q =>
          rw [hg] at hi
          exact sep_sound (hs q (List.mem_of_getElem? hg)) hi
      · rw [hb,cond_true] at hi
        cases hg : (st.2.1.filterMap (fun i => K[i]?))[i]? with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some q =>
          rw [hg] at hi
          exact cut_sound (good q (List.mem_of_getElem? hg)) nk hi
    · obtain ⟨s,hs',e⟩ := List.any_eq_true.mp hk
      rw [←kid_fin]
      rw [beqL_ok e]
      exact hn s hs'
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
  · have r := core d ka kb hd4 (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have f4 : flipOp d < 4 := by
      rcases hfl.1 with h | ⟨_,h⟩ <;> omega
    have r := core (flipOp d) kb ka f4 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r

theorem levelStep {R T E K P k D' D} (hB : baseOK T R E = true) (hK : ∀ c ∈ K, CutP R T c) (hP : P.all (sepOK T) = true)
    (hI : LevelN R T k D') (h : levelOK T K P k (D'.map Prod.fst) D = true) : LevelN R T (k+1) D := by
  intro st hst
  refine stStep hB hK hP ?_ (List.all_eq_true.mp h st hst)
  intro s hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  exact hI q hq
theorem chunks {T : Nat} {K : List CutV} {P : List (Nat × Nat)} {k : Nat} {next : List (List Nat)} (c : Nat) (D : List StD) (n : Nat) (hc : 0 < c)
    (hl : Nat.ble D.length (n*c) = true)
    (h : ∀ i, i < n → levelOK T K P k next ((D.drop (i*c)).take c) = true) : levelOK T K P k next D = true := by
  rw [levelOK,List.all_eq_true]
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
  have hl' := Nat.le_of_ble_eq_true hl
  have hi : j / c < n := by
    rw [Nat.div_lt_iff_lt_mul hc]
    omega
  refine List.all_eq_true.mp (h _ hi) _ ?_
  have hm : j / c * c + j % c = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j c
  have hmod := Nat.mod_lt j hc
  refine List.mem_of_getElem? (i := j % c) ?_
  rw [List.getElem?_take_of_lt hmod,List.getElem?_drop,hm]
  exact List.getElem?_eq_getElem hj
theorem lowSearch {R T E K D} (hB : baseOK T R E = true) (hI : LevelN R T K D)
    (h : (D.map Prod.fst).contains (R.map xN) = true) : LowN R T (K+1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨q,hq,e⟩ := List.mem_map.mp h
  have := hI q hq
  rw [e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this

def target (x : Fin 7 → Bool) : Bool := (340282359393953539612330433514422927360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def wit : Circuit := ⟨[⟨GateOp.and, [0, 2]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.and, [1, 2]⟩, ⟨GateOp.or, [9, 6]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.and, [11, 4]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.and, [15, 10]⟩], 16⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def decNat (b : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | f+1, n, acc => bif Nat.beq n 0 then acc.reverse else decNat b f (n / b) ((n % b - 1) :: acc)
def dL (n : Nat) : List Nat := decNat 4096 200 n []
def dS (n : Nat) : List Nat := decNat 256 200 n []
def decH : Nat → Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, cur, acc => (cur.reverse :: acc).reverse
  | f+1, n, cur, acc =>
    bif Nat.beq n 0 then (cur.reverse :: acc).reverse
    else bif Nat.beq (n % 256) 255 then decH f (n / 256) [] (cur.reverse :: acc)
    else decH f (n / 256) ((n % 256 - 1) :: cur) acc
def dH (n : Nat) : List (List Nat) := decH 4096 n [] []
def trip : List Nat → List (Nat × Nat × Nat)
  | a :: b :: c :: r => (a, b, c) :: trip r
  | _ => []
def aH (nc ns : Nat) : List (List Nat) := List.replicate 64 ((List.range ns).map (· + 100) ++ List.range nc)
def pH (n nc ns : Nat) : List (List Nat) := (decNat 16 64 n []).map (fun c => (List.range ns).map (· + 100) ++ c :: List.range nc)
def qH (pal ix : Nat) : List (List Nat) := (decNat 16 64 ix []).map (fun i => (dH pal).getD i [])
def bF (n off w : Nat) : Nat := (n >>> off) % (2 ^ w)
def tL : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | c+1, n, off, w => bF n off w :: tL c n (off + w) w
def pHs (nc ns wc ws n : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => []
  | p+1, off =>
    ((bif Nat.beq (bF n off wc) 0 then [] else [bF n off wc - 1]) ++
      (bif Nat.beq (bF n (off + wc) ws) 0 then [] else [bF n (off + wc) ws + 99]) ++
      List.range nc ++ (List.range ns).map (· + 100)) :: pHs nc ns wc ws n p (off + wc + ws)
def mkSt (ws : List Nat) (n : Nat) : StD :=
  (ws, tL (bF n 0 7) n 22 12, tL (bF n 7 8) n (22 + 12 * bF n 0 7) 8,
    pHs (bF n 0 7) (bF n 7 8) (bF n 15 3) (bF n 18 4) n 64 (22 + 12 * bF n 0 7 + 8 * bF n 7 8))
def iW (m : Nat) (ws : List Nat) : List Nat :=
  (List.range 6).foldr (fun i acc => bif Nat.testBit m i then ins (xN i) acc else acc) ws
def mkSt2 (m : Nat) (ws : List Nat) (n : Nat) : StD := mkSt (iW m ws) n
def dC (n : Nat) : Nat × List (Nat × Nat × Nat) :=
  match decNat 256 200 n [] with
  | s :: ds => (s, trip ds)
  | [] => (0, [])
def dw (n : Nat) : Nat := n * 18446744073709551617
def w0 : Nat := dw 0xffff0000ffff0000
def w1 : Nat := dw 0xcccccccccccccccc
def w2 : Nat := dw 0xffffffff00000000
def w3 : Nat := dw 0xf0f0f0f0f0f0f0f0
def w4 : Nat := dw 0xff00ff00ff00ff00
def w5 : Nat := dw 0xaaaaaaaaaaaaaaaa
def w6 : Nat := dw 0xaaaaaaaa
def w7 : Nat := dw 0xf0f0f0f00000000
def w8 : Nat := dw 0xff00ff00000000
def w9 : Nat := dw 0x8888888888888888
def w10 : Nat := dw 0x3333000033330000
def w11 : Nat := dw 0xf0f0f0f000000000
def w12 : Nat := dw 0xff00ff0000000000
def w13 : Nat := dw 0xf000f000f000f000
def w14 : Nat := dw 0xfff0fff0fff0fff0
def w15 : Nat := dw 0xf0f00000f0f0
def w16 : Nat := dw 0xff000000ff00
def w17 : Nat := dw 0xfffff0f000000000
def w18 : Nat := dw 0xffffff0000000000
def w19 : Nat := dw 0xf0f00000f0f00000
def w20 : Nat := dw 0xff000000ff000000
def w21 : Nat := dw 0xf000f000f000f0
def w22 : Nat := dw 0x7777000077770000
def w23 : Nat := dw 0xfcfcfcfcfcfcfcfc
def w24 : Nat := dw 0xffccffccffccffcc
def w25 : Nat := dw 0xf00ff000f00ff00
def w26 : Nat := dw 0xf0f0f000f0f0f0
def w27 : Nat := dw 0xf000f000f000f00
def w28 : Nat := dw 0xf0f00000f0f0000
def w29 : Nat := dw 0xff000000ff0000
def w30 : Nat := dw 0xffff000000000000
def w31 : Nat := dw 0xfcfc0000fcfc0000
def w32 : Nat := dw 0xffcc0000ffcc0000
def w33 : Nat := dw 0xfff0fff00000000
def w34 : Nat := dw 0xfff0fff000000000
def w35 : Nat := dw 0xfff0ff00fff0ff00
def w36 : Nat := dw 0xfff0f0f0fff0f0f0
def w37 : Nat := dw 0xcccc0000cccc0000
def w38 : Nat := dw 0xfcfcfcfccccccccc
def w39 : Nat := dw 0xffccffcccccccccc
def w40 : Nat := dw 0xaaaa0000aaaa0000
def w41 : Nat := dw 0xfffff0f0fffff0f0
def w42 : Nat := dw 0xffffff00ffffff00
def w43 : Nat := dw 0xccc0ccc0ccc0ccc
def w44 : Nat := dw 0xfff0ff0000000000
def w45 : Nat := dw 0xfff0f0f000000000
def w46 : Nat := dw 0xffff000055550000
def w47 : Nat := dw 0x3333303033333030
def w48 : Nat := dw 0xff00f000ff00f000
def w49 : Nat := dw 0xff00f000ff00f0
def w50 : Nat := dw 0xccccfcfcccccfcfc
def w51 : Nat := dw 0x3333330033333300
def w52 : Nat := dw 0xf0f0f000f0f0f000
def w53 : Nat := dw 0xf0f0f000f0f0f00
def w54 : Nat := dw 0xccccffccccccffcc
def w55 : Nat := dw 0xfff00000fff00000
def w56 : Nat := dw 0xf000f00ff00ff00
def w57 : Nat := dw 0xf000f0f0f0f0f0
def w58 : Nat := dw 0xf0f00000ffff0000
def w59 : Nat := dw 0xff000000ffff0000
def w60 : Nat := dw 0x5500550055005500
def w61 : Nat := dw 0xc0c0c0c0c0c0c0c0
def w62 : Nat := dw 0xcc00cc00cc00cc00
def w63 : Nat := dw 0xcc00cc00cc00cc
def w64 : Nat := dw 0x30f030f030f030f0
def w65 : Nat := dw 0xaaeeaaeeaaeeaaee
def w66 : Nat := dw 0xaafaaafaaafaaafa
def w67 : Nat := dw 0x8888f8f88888f8f8
def w68 : Nat := dw 0x8888ff888888ff88
def w69 : Nat := dw 0x33330000bbbbaaaa
def w70 : Nat := dw 0xfffff0f055555050
def w71 : Nat := dw 0xf0f0aaaafafa
def w72 : Nat := dw 0xffffff0055555500
def w73 : Nat := dw 0xff00aaaaffaa
def w74 : Nat := dw 0xf0ff00ff00000000
def w75 : Nat := dw 0xfff0ff00f0f00000
def w76 : Nat := dw 0xf0ff00fff0f00000
def w77 : Nat := dw 0xff0fff00000000
def w78 : Nat := dw 0xff00f000fffff0f0
def w79 : Nat := dw 0xa0aaaaaaaaa
def w80 : Nat := dw 0xff00f000000000
def w81 : Nat := dw 0xfff0f0f0ff000000
def w82 : Nat := dw 0xfff0ff00ffffff00
def w83 : Nat := dw 0xf00ff000000ff00
def w84 : Nat := dw 0xff0f0f0fff000000
def w85 : Nat := dw 0xf0f0f000ffffff00
def w86 : Nat := dw 0xff0f0f0f00000000
def w87 : Nat := dw 0xf0f0fff00000000
def w88 : Nat := dw 0xaaaaaaaaaa
def w89 : Nat := dw 0xf0f0f0000000000
def w90 : Nat := dw 0xfff0f0f0fffff0f0
def w91 : Nat := dw 0xf0f0f00000f0f0
def w92 : Nat := dw 0x8888aaaa8888aaaa
def w93 : Nat := dw 0xccccffff00000000
def w94 : Nat := dw 0xff0fff0f00000000
def w95 : Nat := dw 0xf0fff0ff00000000
def w96 : Nat := dw 0xf0fffff00000000
def w97 : Nat := dw 0xffff0f0f00000000
def w98 : Nat := dw 0xfff0fff0ff00ff00
def w99 : Nat := dw 0xff0fff0fff00ff00
def w100 : Nat := dw 0xf000f000ff00ff00
def w101 : Nat := dw 0xffff0f0fffff0000
def w102 : Nat := dw 0xffffff00000000
def w103 : Nat := dw 0xffff00ff00000000
def w104 : Nat := dw 0xfff0fff0f0f0f0f0
def w105 : Nat := dw 0xf0fff0fff0f0f0f0
def w106 : Nat := dw 0xf000f000f0f0f0f0
def w107 : Nat := dw 0xffff00ffffff0000
def w108 : Nat := dw 0xccccffffcccccccc
def w109 : Nat := dw 0x3030303030303030
def w110 : Nat := dw 0x3300330033003300
def w111 : Nat := dw 0xffffccccffffcccc
def w112 : Nat := dw 0xffff00000000
def w113 : Nat := 0xffffffffffffffff0000000000000000
def p5_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def p5_R : List Nat := [0, 1, 2]
def p5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem p5_B : baseOK p5_T p5_R p5_E = true := by decide +kernel
def p5_Z : List SliceD := []
theorem p5_Y : ∀ s ∈ p5_Z, SliceN p5_R p5_T s := by intro s h; cases h
noncomputable def p5_C : List (Nat × List (Nat × Nat × Nat)) := []
def p5_P : List (Nat × Nat) := [(4,6),(4,5),(1,3),(2,3),(2,6),(1,5)]
noncomputable def p5_K : List CutV := p5_C.map (mkCut p5_Z)
theorem p5_W : ∀ c ∈ p5_K, CutP p5_R p5_T c := cutsGood p5_Y (by decide +kernel)
theorem p5_Q : p5_P.all (sepOK p5_T) = true := by decide +kernel
def p5_D2 : List StD := []
theorem p5_I2 : LevelN p5_R p5_T 2 p5_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p5_D3 : List StD := [
([w5,w1,w3],dL 0x0,dS 0x60504030201,dH 0x6a696765ff6a696866ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p5_C3x0 : levelOK p5_T p5_K p5_P 2 (p5_D2.map Prod.fst) ((p5_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p5_I3 : LevelN p5_R p5_T 3 p5_D3 := levelStep p5_B p5_W p5_Q p5_I2 (chunks 64 p5_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p5_C3x0
  ))
theorem p5_L : LowN p5_R p5_T 4 := lowSearch p5_B p5_I3 (by decide +kernel)
def p4_T : Nat := 0xe800e800e800e800e800e800e800e800
def p4_R : List Nat := [0, 1, 2, 3]
def p4_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11)]
theorem p4_B : baseOK p4_T p4_R p4_E = true := by decide +kernel
theorem p4_S0 : SliceN p4_R p4_T (0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) p4_B p5_B p5_L (by decide +kernel)
def p4_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0, 1, 2])]
theorem p4_Y : ∀ s ∈ p4_Z, SliceN p4_R p4_T s := by
  unfold p4_Z
  simp only [List.forall_mem_cons]
  exact ⟨p4_S0,by simp⟩
noncomputable def p4_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p4_P : List (Nat × Nat) := [(12,14),(12,13),(9,11),(10,11),(10,14),(9,13),(6,14)]
noncomputable def p4_K : List CutV := p4_C.map (mkCut p4_Z)
theorem p4_W : ∀ c ∈ p4_K, CutP p4_R p4_T c := cutsGood p4_Y (by decide +kernel)
theorem p4_Q : p4_P.all (sepOK p4_T) = true := by decide +kernel
def p4_D3 : List StD := []
theorem p4_I3 : LevelN p4_R p4_T 3 p4_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p4_D4 : List StD := [
([w5,w1,w3,w4],dL 0x1,dS 0x7060504030201,dH 0x1ff01ff01ff6b01ff6a696866ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p4_C4x0 : levelOK p4_T p4_K p4_P 3 (p4_D3.map Prod.fst) ((p4_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p4_I4 : LevelN p4_R p4_T 4 p4_D4 := levelStep p4_B p4_W p4_Q p4_I3 (chunks 64 p4_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p4_C4x0
  ))
theorem p4_L : LowN p4_R p4_T 5 := lowSearch p4_B p4_I4 (by decide +kernel)
def p6_T : Nat := 0xe8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0
def p6_R : List Nat := [0, 1, 2, 3]
def p6_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11)]
theorem p6_B : baseOK p6_T p6_R p6_E = true := by decide +kernel
theorem p6_S0 : SliceN p6_R p6_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) p6_B p5_B p5_L (by decide +kernel)
def p6_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3])]
theorem p6_Y : ∀ s ∈ p6_Z, SliceN p6_R p6_T s := by
  unfold p6_Z
  simp only [List.forall_mem_cons]
  exact ⟨p6_S0,by simp⟩
noncomputable def p6_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p6_P : List (Nat × Nat) := [(4,6),(12,13),(5,7),(10,11),(2,6),(3,7)]
noncomputable def p6_K : List CutV := p6_C.map (mkCut p6_Z)
theorem p6_W : ∀ c ∈ p6_K, CutP p6_R p6_T c := cutsGood p6_Y (by decide +kernel)
theorem p6_Q : p6_P.all (sepOK p6_T) = true := by decide +kernel
def p6_D3 : List StD := []
theorem p6_I3 : LevelN p6_R p6_T 3 p6_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p6_D4 : List StD := [
([w5,w1,w3,w4],dL 0x1,dS 0x60504030201,dH 0x1ff01ff01ff01ff6a696866ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p6_C4x0 : levelOK p6_T p6_K p6_P 3 (p6_D3.map Prod.fst) ((p6_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p6_I4 : LevelN p6_R p6_T 4 p6_D4 := levelStep p6_B p6_W p6_Q p6_I3 (chunks 64 p6_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p6_C4x0
  ))
theorem p6_L : LowN p6_R p6_T 5 := lowSearch p6_B p6_I4 (by decide +kernel)
def p7_T : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def p7_R : List Nat := [0, 1, 2, 3]
def p7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem p7_B : baseOK p7_T p7_R p7_E = true := by decide +kernel
theorem p7_S0 : SliceN p7_R p7_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) p7_B p5_B p5_L (by decide +kernel)
def p7_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3])]
theorem p7_Y : ∀ s ∈ p7_Z, SliceN p7_R p7_T s := by
  unfold p7_Z
  simp only [List.forall_mem_cons]
  exact ⟨p7_S0,by simp⟩
noncomputable def p7_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p7_P : List (Nat × Nat) := [(8,10)]
noncomputable def p7_K : List CutV := p7_C.map (mkCut p7_Z)
theorem p7_W : ∀ c ∈ p7_K, CutP p7_R p7_T c := cutsGood p7_Y (by decide +kernel)
theorem p7_Q : p7_P.all (sepOK p7_T) = true := by decide +kernel
def p7_D3 : List StD := []
theorem p7_I3 : LevelN p7_R p7_T 3 p7_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p7_D4 : List StD := [
([w5,w1,w3,w4],dL 0x1,dS 0x1,dH 0x1ff01ff01ff01ff01ff6501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p7_C4x0 : levelOK p7_T p7_K p7_P 3 (p7_D3.map Prod.fst) ((p7_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p7_I4 : LevelN p7_R p7_T 4 p7_D4 := levelStep p7_B p7_W p7_Q p7_I3 (chunks 64 p7_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p7_C4x0
  ))
theorem p7_L : LowN p7_R p7_T 5 := lowSearch p7_B p7_I4 (by decide +kernel)
def p8_T : Nat := 0xfca0fca0fca0fca0fca0fca0fca0fca0
def p8_R : List Nat := [0, 1, 2, 3]
def p8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10)]
theorem p8_B : baseOK p8_T p8_R p8_E = true := by decide +kernel
def p8_Z : List SliceD := []
theorem p8_Y : ∀ s ∈ p8_Z, SliceN p8_R p8_T s := by intro s h; cases h
noncomputable def p8_C : List (Nat × List (Nat × Nat × Nat)) := []
def p8_P : List (Nat × Nat) := [(4,5),(5,6),(4,7),(8,12),(0,5),(3,10),(2,10),(3,5),(1,7),(4,12)]
noncomputable def p8_K : List CutV := p8_C.map (mkCut p8_Z)
theorem p8_W : ∀ c ∈ p8_K, CutP p8_R p8_T c := cutsGood p8_Y (by decide +kernel)
theorem p8_Q : p8_P.all (sepOK p8_T) = true := by decide +kernel
def p8_D2 : List StD := []
theorem p8_I2 : LevelN p8_R p8_T 2 p8_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p8_D3 : List StD := [
([w5,w1,w3,w4],dL 0x0,dS 0xa090807060504030201,dH 0x6e6bff6e6bff6d6c68ff6b6a65ff696865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p8_C3x0 : levelOK p8_T p8_K p8_P 2 (p8_D2.map Prod.fst) ((p8_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p8_I3 : LevelN p8_R p8_T 3 p8_D3 := levelStep p8_B p8_W p8_Q p8_I2 (chunks 64 p8_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p8_C3x0
  ))
theorem p8_L : LowN p8_R p8_T 4 := lowSearch p8_B p8_I3 (by decide +kernel)
def p3_T : Nat := 0xfcc0a000fcc0a000fcc0a000fcc0a000
def p3_R : List Nat := [0, 1, 2, 3, 4]
def p3_E : List (Nat × Nat × Nat) := [(0,12,13),(1,20,22),(2,9,13),(3,5,13),(4,6,22)]
theorem p3_B : baseOK p3_T p3_R p3_E = true := by decide +kernel
theorem p3_S0 : SliceN p3_R p3_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) p3_B p4_B p4_L (by decide +kernel)
theorem p3_S1 : SliceN p3_R p3_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) p3_B p6_B p6_L (by decide +kernel)
theorem p3_S2 : SliceN p3_R p3_T (0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4]) := mkSlice (w:=2) p3_B p7_B p7_L (by decide +kernel)
theorem p3_S3 : SliceN p3_R p3_T (0x55550000555500005555000055550000,4,[1, 2, 3]) := mkSlice (w:=16) p3_B p5_B p5_L (by decide +kernel)
theorem p3_S4 : SliceN p3_R p3_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0, 1, 3, 4]) := mkSlice (w:=4) p3_B p8_B p8_L (by decide +kernel)
theorem p3_S5 : SliceN p3_R p3_T (0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0, 1, 2, 4]) := mkSlice (w:=8) p3_B p8_B p8_L (by decide +kernel)
def p3_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1, 2, 3, 4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4]),(0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4]),(0x55550000555500005555000055550000,4,[1, 2, 3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0, 1, 3, 4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0, 1, 2, 4])]
theorem p3_Y : ∀ s ∈ p3_Z, SliceN p3_R p3_T s := by
  unfold p3_Z
  simp only [List.forall_mem_cons]
  exact ⟨p3_S0,p3_S1,p3_S2,p3_S3,p3_S4,p3_S5,by simp⟩
noncomputable def p3_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x4,dC 0x3020101,dC 0x3020102,dC 0x3020103,dC 0x5,dC 0x6]
def p3_P : List (Nat × Nat) := [(14,15),(12,13),(24,26),(20,22),(12,28),(21,22),(4,22),(18,22),(8,13),(18,26),(4,13),(7,22),(5,13),(9,13),(6,22),(10,26)]
noncomputable def p3_K : List CutV := p3_C.map (mkCut p3_Z)
theorem p3_W : ∀ c ∈ p3_K, CutP p3_R p3_T c := cutsGood p3_Y (by decide +kernel)
theorem p3_Q : p3_P.all (sepOK p3_T) = true := by decide +kernel
def p3_D3 : List StD := []
theorem p3_I3 : LevelN p3_R p3_T 3 p3_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p3_D4 : List StD := [
([w43,w5,w3,w4,w0],dL 0x0,dS 0xe0d0c0b0a0908070504030601,dH 0x706dff716bff706d6bff6f6965ff6e6d65ff6c6b65ff6a6967ff6867ff6867ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p3_C4x0 : levelOK p3_T p3_K p3_P 3 (p3_D3.map Prod.fst) ((p3_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p3_I4 : LevelN p3_R p3_T 4 p3_D4 := levelStep p3_B p3_W p3_Q p3_I3 (chunks 64 p3_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p3_C4x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p3_D5 : List StD := [
([w5,w1,w13,w3,w4,w0],dL 0x8007006005,dS 0x100a0f0d0e0504030102,dH 0x6c69ff6e04ff6d04ff6c69ff6bff6aff6903ff6867ff686703ff6703ff0201ff0201ff0201ff650201ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p3_C5x0 : levelOK p3_T p3_K p3_P 4 (p3_D4.map Prod.fst) ((p3_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p3_I5 : LevelN p3_R p3_T 5 p3_D5 := levelStep p3_B p3_W p3_Q p3_I4 (chunks 64 p3_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p3_C5x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p3_D6 : List StD := [
([w5,w1,w3,w4,w0],dL 0x9008004003002001,dS 0xf100e080a0504030201,dH 0x6e6904ff6d6904ff6c6b6a0605ff690403ff686703ff686703ff0201ff0201ff650201ff666501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p3_C6x0 : levelOK p3_T p3_K p3_P 5 (p3_D5.map Prod.fst) ((p3_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p3_I6 : LevelN p3_R p3_T 6 p3_D6 := levelStep p3_B p3_W p3_Q p3_I5 (chunks 64 p3_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p3_C6x0
  ))
theorem p3_L : LowN p3_R p3_T 7 := lowSearch p3_B p3_I6 (by decide +kernel)
def p2_T : Nat := 0xfff0f00088000000fff0f00088000000
def p2_R : List Nat := [0, 1, 2, 3, 4, 5]
def p2_E : List (Nat × Nat × Nat) := [(0,26,27),(1,25,27),(2,40,44),(3,19,27),(4,11,27),(5,12,44)]
theorem p2_B : baseOK p2_T p2_R p2_E = true := by decide +kernel
theorem p2_S0 : SliceN p2_R p2_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]) := mkSlice (w:=1) p2_B p3_B p3_L (by decide +kernel)
def p2_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5])]
theorem p2_Y : ∀ s ∈ p2_Z, SliceN p2_R p2_T s := by
  unfold p2_Z
  simp only [List.forall_mem_cons]
  exact ⟨p2_S0,by simp⟩
noncomputable def p2_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p2_P : List (Nat × Nat) := []
noncomputable def p2_K : List CutV := p2_C.map (mkCut p2_Z)
theorem p2_W : ∀ c ∈ p2_K, CutP p2_R p2_T c := cutsGood p2_Y (by decide +kernel)
theorem p2_Q : p2_P.all (sepOK p2_T) = true := by decide +kernel
def p2_D6 : List StD := []
theorem p2_I6 : LevelN p2_R p2_T 6 p2_D6 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p2_D7 : List StD := [
([w5,w1,w3,w4,w0,w2],dL 0x1,dS 0x0,dH 0x1ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p2_C7x0 : levelOK p2_T p2_K p2_P 6 (p2_D6.map Prod.fst) ((p2_D7.drop (0*64)).take 64) = true := by decide +kernel
theorem p2_I7 : LevelN p2_R p2_T 7 p2_D7 := levelStep p2_B p2_W p2_Q p2_I6 (chunks 64 p2_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p2_C7x0
  ))
theorem p2_L : LowN p2_R p2_T 8 := lowSearch p2_B p2_I7 (by decide +kernel)
def p10_T : Nat := 0xfec00000fec00000fec00000fec00000
def p10_R : List Nat := [0, 1, 2, 3, 4]
def p10_E : List (Nat × Nat × Nat) := [(0,24,25),(1,20,22),(2,18,22),(3,17,25),(4,6,22)]
theorem p10_B : baseOK p10_T p10_R p10_E = true := by decide +kernel
theorem p10_S0 : SliceN p10_R p10_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) p10_B p4_B p4_L (by decide +kernel)
def p10_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1, 2, 3, 4])]
theorem p10_Y : ∀ s ∈ p10_Z, SliceN p10_R p10_T s := by
  unfold p10_Z
  simp only [List.forall_mem_cons]
  exact ⟨p10_S0,by simp⟩
noncomputable def p10_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p10_P : List (Nat × Nat) := [(20,22),(24,25),(21,23)]
noncomputable def p10_K : List CutV := p10_C.map (mkCut p10_Z)
theorem p10_W : ∀ c ∈ p10_K, CutP p10_R p10_T c := cutsGood p10_Y (by decide +kernel)
theorem p10_Q : p10_P.all (sepOK p10_T) = true := by decide +kernel
def p10_D4 : List StD := []
theorem p10_I4 : LevelN p10_R p10_T 4 p10_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p10_D5 : List StD := [
([w5,w1,w3,w4,w0],dL 0x1,dS 0x30201,dH 0x1ff01ff01ff01ff01ff01ff01ff01ff01ff67666501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p10_C5x0 : levelOK p10_T p10_K p10_P 4 (p10_D4.map Prod.fst) ((p10_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p10_I5 : LevelN p10_R p10_T 5 p10_D5 := levelStep p10_B p10_W p10_Q p10_I4 (chunks 64 p10_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p10_C5x0
  ))
theorem p10_L : LowN p10_R p10_T 6 := lowSearch p10_B p10_I5 (by decide +kernel)
def p12_T : Nat := 0xfec0fec0fec0fec0fec0fec0fec0fec0
def p12_R : List Nat := [0, 1, 2, 3]
def p12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem p12_B : baseOK p12_T p12_R p12_E = true := by decide +kernel
theorem p12_S0 : SliceN p12_R p12_T (0x55555555555555555555555555555555,4,[1, 2, 3]) := mkSlice (w:=0) p12_B p5_B p5_L (by decide +kernel)
def p12_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1, 2, 3])]
theorem p12_Y : ∀ s ∈ p12_Z, SliceN p12_R p12_T s := by
  unfold p12_Z
  simp only [List.forall_mem_cons]
  exact ⟨p12_S0,by simp⟩
noncomputable def p12_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p12_P : List (Nat × Nat) := [(4,6),(8,9),(5,7)]
noncomputable def p12_K : List CutV := p12_C.map (mkCut p12_Z)
theorem p12_W : ∀ c ∈ p12_K, CutP p12_R p12_T c := cutsGood p12_Y (by decide +kernel)
theorem p12_Q : p12_P.all (sepOK p12_T) = true := by decide +kernel
def p12_D3 : List StD := []
theorem p12_I3 : LevelN p12_R p12_T 3 p12_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p12_D4 : List StD := [
([w5,w1,w3,w4],dL 0x1,dS 0x30201,dH 0x1ff01ff01ff01ff01ff67666501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p12_C4x0 : levelOK p12_T p12_K p12_P 3 (p12_D3.map Prod.fst) ((p12_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p12_I4 : LevelN p12_R p12_T 4 p12_D4 := levelStep p12_B p12_W p12_Q p12_I3 (chunks 64 p12_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p12_C4x0
  ))
theorem p12_L : LowN p12_R p12_T 5 := lowSearch p12_B p12_I4 (by decide +kernel)
def p11_T : Nat := 0xfec0aa00fec0aa00fec0aa00fec0aa00
def p11_R : List Nat := [0, 1, 2, 3, 4]
def p11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,20,22),(2,18,22),(3,1,9),(4,6,22)]
theorem p11_B : baseOK p11_T p11_R p11_E = true := by decide +kernel
theorem p11_S0 : SliceN p11_R p11_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) p11_B p4_B p4_L (by decide +kernel)
theorem p11_S1 : SliceN p11_R p11_T (0xffff0000ffff0000ffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) p11_B p12_B p12_L (by decide +kernel)
theorem p11_S2 : SliceN p11_R p11_T (0xcccccccccccccccccccccccccccccccc,4,[0, 2, 3, 4]) := mkSlice (w:=2) p11_B p8_B p8_L (by decide +kernel)
theorem p11_S3 : SliceN p11_R p11_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0, 1, 3, 4]) := mkSlice (w:=4) p11_B p8_B p8_L (by decide +kernel)
def p11_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1, 2, 3, 4]),(0xffff0000ffff0000ffff0000ffff0000,5,[0, 1, 2, 3]),(0xcccccccccccccccccccccccccccccccc,4,[0, 2, 3, 4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0, 1, 3, 4])]
theorem p11_Y : ∀ s ∈ p11_Z, SliceN p11_R p11_T s := by
  unfold p11_Z
  simp only [List.forall_mem_cons]
  exact ⟨p11_S0,p11_S1,p11_S2,p11_S3,by simp⟩
noncomputable def p11_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x4010402,dC 0x3,dC 0x4,dC 0x3010301,dC 0x2,dC 0x3020301]
def p11_P : List (Nat × Nat) := [(10,11),(8,9),(12,13),(20,22),(24,26),(18,22),(24,28),(6,22),(10,26),(24,25),(0,9),(2,11),(12,28),(4,13),(14,15),(18,26),(7,15),(1,9),(20,28),(3,9),(1,11),(5,9),(1,13)]
noncomputable def p11_K : List CutV := p11_C.map (mkCut p11_Z)
theorem p11_W : ∀ c ∈ p11_K, CutP p11_R p11_T c := cutsGood p11_Y (by decide +kernel)
theorem p11_Q : p11_P.all (sepOK p11_T) = true := by decide +kernel
def p11_D3 : List StD := []
theorem p11_I3 : LevelN p11_R p11_T 3 p11_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p11_D4 : List StD := [
([w64,w5,w1,w4,w0],dL 0x0,dS 0xd0a0b100809070604050301,dH 0x6c6bff706bff6867ff6f65ff6e6d65ff6665ff6c6b69ff6a69ff6867ff6665),
([w65,w1,w3,w4,w0],dL 0x0,dS 0x9080d0c120706050a0b10030102,dH 0x71706eff7270ff6d6cff71706bff6f6e6bff6d6c6bff6a65ff696865ff6765ff6665),
([w43,w5,w3,w4,w0],dL 0x0,dS 0x9130a0b1003080d04050102,dH 0x6a69ff7069ff6f6cff6e65ff6d6c65ff6b65ff6a6967ff6867ff6867ff6665),
([w66,w1,w3,w4,w0],dL 0x0,dS 0x90e080d04050a0b10030102,dH 0x6e6dff706dff6f68ff6e6d6bff6c6bff6c6bff6a65ff696865ff6765ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p11_C4x0 : levelOK p11_T p11_K p11_P 3 (p11_D3.map Prod.fst) ((p11_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p11_I4 : LevelN p11_R p11_T 4 p11_D4 := levelStep p11_B p11_W p11_Q p11_I3 (chunks 64 p11_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p11_C4x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p11_D5 : List StD := [
([w60,w1,w3,w4,w0],dL 0x2001,dS 0xe0d0c0b0a090803070601050204,dH 0x6d6c02ff6d6c02ff726f6a69ff716c02ff706f6765ff6a696765ff6e6d6c66ff01ff6b6a6966ff68676665),
([w5,w61,w1,w3,w4,w0],dL 0x3,dS 0xd120708091106040a0b10020f01,dH 0x6d68ff6f6eff6d68ff7201ff7101ff7001ff6f6eff6d68ff6cff6bff6a65ff696865ff6665ff6765ff6665),
([w5,w62,w1,w3,w4,w0],dL 0x4,dS 0xd04140709081006050a0b13030102,dH 0x6f6eff6f6eff706cff736eff727168ff706cff6f6eff6dff6c01ff6bff6a65ff696865ff6765ff6665ff6665),
([w63,w5,w1,w3,w4,w0],dL 0x5,dS 0xd1505120a0b030208091006070401,dH 0x6b6aff6b6aff6867ff736aff727170ff6867ff6f6501ff6e6501ff6d6501ff6c6501ff6b6aff69ff6867ff66ff6501),
([w5,w1,w13,w3,w4,w0],dL 0x3,dS 0x906161107080d05040a0b10030102,dH 0x6e6dff736dff727168ff6e6dff70ff6fff6e6d6bff6c6bff6c6bff6b01ff6a65ff696865ff6765ff6765ff6665),
([w21,w5,w1,w3,w4,w0],dL 0x7,dS 0x1707100d0a0b030208091106040501,dH 0x6b6aff6b6aff737271ff706aff6766ff6766ff6f6501ff6e6501ff6d6501ff6c6501ff6b6aff69ff68ff6766ff6501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p11_C5x0 : levelOK p11_T p11_K p11_P 4 (p11_D4.map Prod.fst) ((p11_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p11_I5 : LevelN p11_R p11_T 5 p11_D5 := levelStep p11_B p11_W p11_Q p11_I4 (chunks 64 p11_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p11_C5x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p11_D6 : List StD := [
([w5,w1,w3,w4,w0],dL 0x6004003001,dS 0x906080d120405070a0b030201,dH 0x6f6e04ff716e04ff706d6a03ff6f6e0402ff6d6c6b02ff6c6b6a0302ff696501ff686501ff676501ff666501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p11_C6x0 : levelOK p11_T p11_K p11_P 5 (p11_D5.map Prod.fst) ((p11_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p11_I6 : LevelN p11_R p11_T 6 p11_D6 := levelStep p11_B p11_W p11_Q p11_I5 (chunks 64 p11_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p11_C6x0
  ))
theorem p11_L : LowN p11_R p11_T 7 := lowSearch p11_B p11_I6 (by decide +kernel)
def p13_T : Nat := 0xffc0aa00ffc0aa00ffc0aa00ffc0aa00
def p13_R : List Nat := [0, 1, 2, 3, 4]
def p13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,20,22),(2,18,22),(3,1,9),(4,6,22)]
theorem p13_B : baseOK p13_T p13_R p13_E = true := by decide +kernel
theorem p13_S0 : SliceN p13_R p13_T (0xcccccccccccccccccccccccccccccccc,4,[0, 2, 3, 4]) := mkSlice (w:=2) p13_B p8_B p8_L (by decide +kernel)
def p13_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0, 2, 3, 4])]
theorem p13_Y : ∀ s ∈ p13_Z, SliceN p13_R p13_T s := by
  unfold p13_Z
  simp only [List.forall_mem_cons]
  exact ⟨p13_S0,by simp⟩
noncomputable def p13_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p13_P : List (Nat × Nat) := [(8,9),(9,10),(8,11),(9,12),(8,13),(16,24),(0,9),(7,22),(6,22)]
noncomputable def p13_K : List CutV := p13_C.map (mkCut p13_Z)
theorem p13_W : ∀ c ∈ p13_K, CutP p13_R p13_T c := cutsGood p13_Y (by decide +kernel)
theorem p13_Q : p13_P.all (sepOK p13_T) = true := by decide +kernel
def p13_D3 : List StD := []
theorem p13_I3 : LevelN p13_R p13_T 3 p13_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p13_D4 : List StD := [
([w5,w1,w3,w4,w0],dL 0x1,dS 0x90807060504030201,dH 0x1ff01ff01ff01ff01ff01ff6d6c65ff6b6a65ff696865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p13_C4x0 : levelOK p13_T p13_K p13_P 3 (p13_D3.map Prod.fst) ((p13_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p13_I4 : LevelN p13_R p13_T 4 p13_D4 := levelStep p13_B p13_W p13_Q p13_I3 (chunks 64 p13_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p13_C4x0
  ))
theorem p13_L : LowN p13_R p13_T 5 := lowSearch p13_B p13_I4 (by decide +kernel)
def p14_T : Nat := 0xfff08800fff08800fff08800fff08800
def p14_R : List Nat := [0, 1, 2, 3, 4]
def p14_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,16,20),(3,3,11),(4,4,20)]
theorem p14_B : baseOK p14_T p14_R p14_E = true := by decide +kernel
theorem p14_S0 : SliceN p14_R p14_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3, 4]) := mkSlice (w:=1) p14_B p8_B p8_L (by decide +kernel)
def p14_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3, 4])]
theorem p14_Y : ∀ s ∈ p14_Z, SliceN p14_R p14_T s := by
  unfold p14_Z
  simp only [List.forall_mem_cons]
  exact ⟨p14_S0,by simp⟩
noncomputable def p14_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p14_P : List (Nat × Nat) := []
noncomputable def p14_K : List CutV := p14_C.map (mkCut p14_Z)
theorem p14_W : ∀ c ∈ p14_K, CutP p14_R p14_T c := cutsGood p14_Y (by decide +kernel)
theorem p14_Q : p14_P.all (sepOK p14_T) = true := by decide +kernel
def p14_D3 : List StD := []
theorem p14_I3 : LevelN p14_R p14_T 3 p14_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p14_D4 : List StD := [
([w5,w1,w3,w4,w0],dL 0x1,dS 0x0,dH 0x1ff01ff01ff01ff01ff01ff01ff01ff01ff01)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p14_C4x0 : levelOK p14_T p14_K p14_P 3 (p14_D3.map Prod.fst) ((p14_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p14_I4 : LevelN p14_R p14_T 4 p14_D4 := levelStep p14_B p14_W p14_Q p14_I3 (chunks 64 p14_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p14_C4x0
  ))
theorem p14_L : LowN p14_R p14_T 5 := lowSearch p14_B p14_I4 (by decide +kernel)
def p15_T : Nat := 0xfc88fc88fc88fc88fc88fc88fc88fc88
def p15_R : List Nat := [0, 1, 2, 3]
def p15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,2,10)]
theorem p15_B : baseOK p15_T p15_R p15_E = true := by decide +kernel
def p15_Z : List SliceD := []
theorem p15_Y : ∀ s ∈ p15_Z, SliceN p15_R p15_T s := by intro s h; cases h
noncomputable def p15_C : List (Nat × List (Nat × Nat × Nat)) := []
def p15_P : List (Nat × Nat) := [(8,10),(1,3),(2,3),(3,6),(2,7),(5,12),(2,10),(3,5),(1,7),(6,10),(0,12)]
noncomputable def p15_K : List CutV := p15_C.map (mkCut p15_Z)
theorem p15_W : ∀ c ∈ p15_K, CutP p15_R p15_T c := cutsGood p15_Y (by decide +kernel)
theorem p15_Q : p15_P.all (sepOK p15_T) = true := by decide +kernel
def p15_D2 : List StD := []
theorem p15_I2 : LevelN p15_R p15_T 2 p15_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p15_D3 : List StD := [
([w5,w1,w3,w4],dL 0x0,dS 0xb0a090807060504030201,dH 0x6f6e6bff6665ff6d6c65ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p15_C3x0 : levelOK p15_T p15_K p15_P 2 (p15_D2.map Prod.fst) ((p15_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p15_I3 : LevelN p15_R p15_T 3 p15_D3 := levelStep p15_B p15_W p15_Q p15_I2 (chunks 64 p15_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p15_C3x0
  ))
theorem p15_L : LowN p15_R p15_T 4 := lowSearch p15_B p15_I3 (by decide +kernel)
def p16_T : Nat := 0xfc008800fc008800fc008800fc008800
def p16_R : List Nat := [0, 1, 2, 3, 4]
def p16_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,24,28),(3,3,11),(4,10,26)]
theorem p16_B : baseOK p16_T p16_R p16_E = true := by decide +kernel
def p16_Z : List SliceD := []
theorem p16_Y : ∀ s ∈ p16_Z, SliceN p16_R p16_T s := by intro s h; cases h
noncomputable def p16_C : List (Nat × List (Nat × Nat × Nat)) := []
def p16_P : List (Nat × Nat) := [(24,26),(9,11),(10,11),(11,14),(10,15),(18,26),(2,11),(13,28),(10,26),(11,13),(9,15),(20,28),(14,26),(8,28),(3,11)]
noncomputable def p16_K : List CutV := p16_C.map (mkCut p16_Z)
theorem p16_W : ∀ c ∈ p16_K, CutP p16_R p16_T c := cutsGood p16_Y (by decide +kernel)
theorem p16_Q : p16_P.all (sepOK p16_T) = true := by decide +kernel
def p16_D3 : List StD := []
theorem p16_I3 : LevelN p16_R p16_T 3 p16_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p16_D4 : List StD := [
([w5,w1,w3,w4,w0],dL 0x0,dS 0xf0e0d0c0b0a090807060504030201,dH 0x736aff72716dff706aff6665ff706aff6f6e65ff6d6c67ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p16_C4x0 : levelOK p16_T p16_K p16_P 3 (p16_D3.map Prod.fst) ((p16_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p16_I4 : LevelN p16_R p16_T 4 p16_D4 := levelStep p16_B p16_W p16_Q p16_I3 (chunks 64 p16_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p16_C4x0
  ))
theorem p16_L : LowN p16_R p16_T 5 := lowSearch p16_B p16_I4 (by decide +kernel)
def p17_T : Nat := 0xfffc8888fffc8888fffc8888fffc8888
def p17_R : List Nat := [0, 1, 2, 3, 4]
def p17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,16,20),(3,16,24),(4,2,18)]
theorem p17_B : baseOK p17_T p17_R p17_E = true := by decide +kernel
theorem p17_S0 : SliceN p17_R p17_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0, 1, 3, 4]) := mkSlice (w:=0) p17_B p15_B p15_L (by decide +kernel)
def p17_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0, 1, 3, 4])]
theorem p17_Y : ∀ s ∈ p17_Z, SliceN p17_R p17_T s := by
  unfold p17_Z
  simp only [List.forall_mem_cons]
  exact ⟨p17_S0,by simp⟩
noncomputable def p17_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p17_P : List (Nat × Nat) := [(16,18),(1,3),(2,3),(3,6),(2,7),(3,10),(2,11),(5,20),(2,18),(3,5),(1,7),(3,9),(1,11),(16,20)]
noncomputable def p17_K : List CutV := p17_C.map (mkCut p17_Z)
theorem p17_W : ∀ c ∈ p17_K, CutP p17_R p17_T c := cutsGood p17_Y (by decide +kernel)
theorem p17_Q : p17_P.all (sepOK p17_T) = true := by decide +kernel
def p17_D3 : List StD := []
theorem p17_I3 : LevelN p17_R p17_T 3 p17_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p17_D4 : List StD := [
([w5,w1,w3,w4,w0],dL 0x1,dS 0xe0d0c0b0a090807060504030201,dH 0x1ff01ff7201ff6665ff717065ff6f6e65ff6d6c67ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p17_C4x0 : levelOK p17_T p17_K p17_P 3 (p17_D3.map Prod.fst) ((p17_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p17_I4 : LevelN p17_R p17_T 4 p17_D4 := levelStep p17_B p17_W p17_Q p17_I3 (chunks 64 p17_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p17_C4x0
  ))
theorem p17_L : LowN p17_R p17_T 5 := lowSearch p17_B p17_I4 (by decide +kernel)
def p9_T : Nat := 0xfffcf00088880000fffcf00088880000
def p9_R : List Nat := [0, 1, 2, 3, 4, 5]
def p9_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,40,44),(3,36,44),(4,3,19),(5,12,44)]
theorem p9_B : baseOK p9_T p9_R p9_E = true := by decide +kernel
theorem p9_S0 : SliceN p9_R p9_T (0x55555555555555555555555555555555,6,[1, 2, 3, 4, 5]) := mkSlice (w:=0) p9_B p10_B p10_L (by decide +kernel)
theorem p9_S1 : SliceN p9_R p9_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]) := mkSlice (w:=1) p9_B p11_B p11_L (by decide +kernel)
theorem p9_S2 : SliceN p9_R p9_T (0x55555555000000005555555500000000,5,[1, 2, 3, 4]) := mkSlice (w:=32) p9_B p12_B p12_L (by decide +kernel)
theorem p9_S3 : SliceN p9_R p9_T (0x11111111111111111111111111111111,5,[2, 3, 4, 5]) := mkSlice (w:=0) p9_B p4_B p4_L (by decide +kernel)
theorem p9_S4 : SliceN p9_R p9_T (0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4, 5]) := mkSlice (w:=2) p9_B p13_B p13_L (by decide +kernel)
theorem p9_S5 : SliceN p9_R p9_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0, 1, 3, 4, 5]) := mkSlice (w:=4) p9_B p14_B p14_L (by decide +kernel)
theorem p9_S6 : SliceN p9_R p9_T (0xcc00cc00cc00cc00cc00cc00cc00cc00,4,[0, 2, 4, 5]) := mkSlice (w:=10) p9_B p8_B p8_L (by decide +kernel)
theorem p9_S7 : SliceN p9_R p9_T (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,4,[0, 3, 4, 5]) := mkSlice (w:=6) p9_B p8_B p8_L (by decide +kernel)
theorem p9_S8 : SliceN p9_R p9_T (0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4, 5]) := mkSlice (w:=8) p9_B p14_B p14_L (by decide +kernel)
theorem p9_S9 : SliceN p9_R p9_T (0xf0f00000f0f00000f0f00000f0f0000,4,[0, 1, 3, 5]) := mkSlice (w:=16) p9_B p15_B p15_L (by decide +kernel)
theorem p9_S10 : SliceN p9_R p9_T (0xff000000ff000000ff000000ff0000,4,[0, 1, 2, 5]) := mkSlice (w:=16) p9_B p15_B p15_L (by decide +kernel)
theorem p9_S11 : SliceN p9_R p9_T (0x11111111000000001111111100000000,4,[2, 3, 4]) := mkSlice (w:=32) p9_B p5_B p5_L (by decide +kernel)
theorem p9_S12 : SliceN p9_R p9_T (0xff00ff00ff00ff00ff00ff00ff00ff,5,[0, 1, 2, 4, 5]) := mkSlice (w:=0) p9_B p16_B p16_L (by decide +kernel)
theorem p9_S13 : SliceN p9_R p9_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 3, 4, 5]) := mkSlice (w:=0) p9_B p16_B p16_L (by decide +kernel)
theorem p9_S14 : SliceN p9_R p9_T (0xffff0000ffff0000ffff0000ffff0000,5,[0, 1, 2, 3, 5]) := mkSlice (w:=16) p9_B p17_B p17_L (by decide +kernel)
theorem p9_S15 : SliceN p9_R p9_T (0xaa00aa00aa00aa00aa00aa00aa00aa00,4,[1, 2, 4, 5]) := mkSlice (w:=9) p9_B p8_B p8_L (by decide +kernel)
theorem p9_S16 : SliceN p9_R p9_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,4,[1, 3, 4, 5]) := mkSlice (w:=5) p9_B p8_B p8_L (by decide +kernel)
def p9_Z : List SliceD := [(0x55555555555555555555555555555555,6,[1, 2, 3, 4, 5]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]),(0x55555555000000005555555500000000,5,[1, 2, 3, 4]),(0x11111111111111111111111111111111,5,[2, 3, 4, 5]),(0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4, 5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0, 1, 3, 4, 5]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,4,[0, 2, 4, 5]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,4,[0, 3, 4, 5]),(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4, 5]),(0xf0f00000f0f00000f0f00000f0f0000,4,[0, 1, 3, 5]),(0xff000000ff000000ff000000ff0000,4,[0, 1, 2, 5]),(0x11111111000000001111111100000000,4,[2, 3, 4]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0, 1, 2, 4, 5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 3, 4, 5]),(0xffff0000ffff0000ffff0000ffff0000,5,[0, 1, 2, 3, 5]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,4,[1, 2, 4, 5]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,4,[1, 3, 4, 5])]
theorem p9_Y : ∀ s ∈ p9_Z, SliceN p9_R p9_T s := by
  unfold p9_Z
  simp only [List.forall_mem_cons]
  exact ⟨p9_S0,p9_S1,p9_S2,p9_S3,p9_S4,p9_S5,p9_S6,p9_S7,p9_S8,p9_S9,p9_S10,p9_S11,p9_S12,p9_S13,p9_S14,p9_S15,p9_S16,by simp⟩
noncomputable def p9_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x4010402,dC 0x3,dC 0x4,dC 0x2010201,dC 0x5,dC 0x2010203,dC 0x2010106,dC 0x7,dC 0x3010201,dC 0x3010203,dC 0x8,dC 0x2010109,dC 0x4010401,dC 0x4010403,dC 0x2010104,dC 0x3010104,dC 0x4020301,dC 0x3010304,dC 0x3020104,dC 0x4030301,dC 0x3020304,dC 0xa,dC 0xb,dC 0x4020201,dC 0x3010204,dC 0x4020203,dC 0x4030201,dC 0x3020204,dC 0x4030203,dC 0x2010202,dC 0x6,dC 0xc,dC 0x6040102010202,dC 0xd,dC 0x2010401,dC 0x2010402,dC 0x2010403,dC 0x3010202,dC 0x9,dC 0x6040103010202,dC 0xe,dC 0x3010401,dC 0x3010402,dC 0x3010403,dC 0x4010101,dC 0x4010102,dC 0xf,dC 0x4010201,dC 0x4010202,dC 0x4030404,dC 0x6050304010402,dC 0x5020104010402,dC 0x4010104,dC 0x4010405020402,dC 0x4010404,dC 0x5030104010402,dC 0x4020104,dC 0x4010405030402,dC 0x4020404,dC 0x4030104,dC 0x5040104010402,dC 0x3020102,dC 0x3020103,dC 0x6050303020102,dC 0x3020203020102,dC 0x6050103020103020202,dC 0x3020201,dC 0x3020202,dC 0x6050103020202,dC 0x3020203,dC 0x201020c,dC 0x3020301,dC 0x3020302,dC 0x2010304,dC 0x3020303,dC 0x6050303020302,dC 0x3020401,dC 0x3020402,dC 0x3020403,dC 0x6050303020402,dC 0x4020102,dC 0x6030204020102,dC 0x10,dC 0x6030304020102,dC 0x4020103,dC 0x6050304020102,dC 0x4020202,dC 0x6010404020202,dC 0x6030104020202,dC 0x6030404020202,dC 0x4020205030402,dC 0x301020c,dC 0x6050104020202,dC 0x4020302,dC 0x6010204020302,dC 0x4020303,dC 0x6050304020302,dC 0x5020404020302,dC 0x301030c,dC 0x5030404020302,dC 0x4020401,dC 0x4020402,dC 0x5020102,dC 0x6010205020102,dC 0x5020105020402,dC 0x5020101,dC 0x5040105020102,dC 0x4030104010104,dC 0x5020401,dC 0x5020402,dC 0x6040305020402,dC 0x6040205020402,dC 0x4030205020402,dC 0x302020c,dC 0x5020404030302,dC 0x4030303,dC 0x302030c,dC 0x4030102,dC 0x6020204030102,dC 0x11,dC 0x6020304030102,dC 0x4030103,dC 0x6050304030102,dC 0x4030202,dC 0x6010404030202,dC 0x6020104030202,dC 0x6020404030202,dC 0x6050104030202,dC 0x4030302,dC 0x6010204030302,dC 0x6050304030302,dC 0x5030404030302,dC 0x4030401,dC 0x4030402,dC 0x5030102,dC 0x6010205030102,dC 0x5030105030402,dC 0x5030101,dC 0x5040105030102,dC 0x4030104020104,dC 0x5030401,dC 0x5030402,dC 0x6040305030402,dC 0x6040205030402,dC 0x5040102,dC 0x5040401,dC 0x5040402,dC 0x6010205040402]
def p9_P : List (Nat × Nat) := [(22,23),(18,19),(26,27),(48,50),(40,44),(48,52),(36,44),(48,56),(12,44),(18,50),(42,46),(16,19),(34,50),(4,19),(2,19),(8,19),(24,56),(2,27),(20,52),(38,44),(6,23),(10,27),(15,46),(43,47),(7,19),(40,56),(39,47),(36,52),(30,31),(15,31),(21,52),(21,23),(25,27),(36,54),(40,58),(29,31),(32,44),(3,23),(11,19),(3,27),(48,53),(38,46),(48,57),(36,53),(2,44),(49,53),(13,45),(25,56),(49,56),(3,19),(20,60),(10,46),(38,50),(32,52),(34,51),(24,60),(49,57),(6,46),(42,50),(32,56),(15,45)]
noncomputable def p9_K : List CutV := p9_C.map (mkCut p9_Z)
theorem p9_W : ∀ c ∈ p9_K, CutP p9_R p9_T c := cutsGood p9_Y (by decide +kernel)
theorem p9_Q : p9_P.all (sepOK p9_T) = true := by decide +kernel
def p9_D3 : List StD := []
theorem p9_I3 : LevelN p9_R p9_T 3 p9_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p9_D4 : List StD := [
([w22,w3,w31,w4,w2],dL 0x0,dS 0x100708050e090a03040c0102,dH 0x6b6aff6b6aff706e68ff6b6aff6f6e6dff6d6c68ff6b6a65ff6965ff686765ff6665),
([w22,w3,w4,w32,w2],dL 0x0,dS 0x7100e0506090a040c030102,dH 0x6b6aff6b6aff706f69ff6b6aff6e6c69ff6d6cff6b6a65ff696865ff6765ff6665),
([w33,w5,w1,w34,w0],dL 0x0,dS 0x1a2d0f0d170c040a0609051801,dH 0x6968ff716eff706b68ff6f6e65ff6d6865ff6c6b65ff6a66ff696866ff6766ff676665),
([w7,w5,w1,w44,w0],dL 0x0,dS 0x1a1b0f0d170c040a0806051801,dH 0x716eff716eff7069ff6f6e65ff6d6965ff6c6b65ff6a66ff696866ff6766ff676665),
([w8,w5,w1,w45,w0],dL 0x0,dS 0x1c0b0f0d170c040a0605071b01,dH 0x6968ff716eff7068ff6f6e65ff6d6865ff6c6b65ff6a66ff696866ff6766ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p9_C4x0 : levelOK p9_T p9_K p9_P 3 (p9_D3.map Prod.fst) ((p9_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p9_I4 : LevelN p9_R p9_T 4 p9_D4 := levelStep p9_B p9_W p9_Q p9_I3 (chunks 64 p9_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p9_C4x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p9_D5 : List StD := [
([w22,w3,w23,w4,w0,w2],dL 0x0,dS 0x110f0e0b070805090a0d03040c0102,dH 0x6c6bff6c6bff6f6eff736bff7268ff6f6e68ff6c6bff727170ff6f6eff6dff6c6b65ff6aff6965ff686765ff6665),
([w22,w3,w4,w24,w0,w2],dL 0x0,dS 0x1312100f070506090a0d040c030102,dH 0x6c6bff736bff7069ff6c6bff727170ff6fff6c6bff6e6dff6e6d69ff6e6dff6c6b65ff6aff696865ff6765ff6665),
([w15,w9,w23,w4,w0,w2],dL 0x0,dS 0x111a170f0d030c090a190708050b1801,dH 0x6d6cff6d6cff6a69ff746cff7370ff6a69ff726c65ff717065ff6f65ff6eff6d6c66ff6bff6a6966ff68ff676665),
([w9,w3,w31,w4,w0,w2],dL 0xa009,dS 0x70a0809171a030c040102,dH 0x6e6cff6e02ff6f6dff6e6cff01ff6702ff6e01ff6a01ff6d01ff6701ff6c6b65ff6a65ff6965ff686765ff6665),
([w16,w9,w3,w24,w0,w2],dL 0x0,dS 0x131c170f0d0c02090a1a070506141b01,dH 0x6d6cff746cff7370ff6d6cff6968ff6968ff726c65ff717065ff6fff6e6865ff6d6c66ff6bff6aff696866ff676665),
([w9,w3,w4,w32,w0,w2],dL 0xe00d,dS 0xa050609171c0c04030102,dH 0x6f6cff6f6cff01ff6f02ff6a02ff6802ff6f01ff6e6dff6801ff6e6dff6c6b65ff6a65ff696865ff6765ff6665),
([w25,w9,w1,w3,w0,w2],dL 0x0,dS 0x1a0b170f0d0c090a0805060714040301,dH 0x6e6dff6e6dff6b6aff6e6dff7470ff736a67ff726d65ff717065ff6665ff6fff6e6d69ff6c69ff6b6a69ff696867ff6665),
([w67,w1,w3,w4,w0,w2],dL 0x0,dS 0x1a071406180a090f0d03020c0104,dH 0x6d6cff6d6cff726aff6d6cff6f6e6aff6f6eff6d6cff726aff717065ff6f6e65ff6d6c66ff6b6a66ff6966ff6866ff676665),
([w26,w9,w1,w4,w0,w2],dL 0x0,dS 0x1a0714170f0d030c090a06050b040102,dH 0x6c6bff6c6bff746fff6c6bff746fff737267ff716b65ff706f65ff6e65ff6dff6c6b68ff6a68ff6a68ff696867ff6665),
([w68,w1,w3,w4,w0,w2],dL 0x0,dS 0x1c081b050b0a090f0d03020c0104,dH 0x6d6cff6d6cff71706aff6d6cff726aff7170ff6d6cff726aff717065ff6f6e65ff6d6c66ff6b6a66ff6966ff6866ff676665),
([w10,w3,w4,w46,w0,w2],dL 0x5,dS 0x8070301090a0506212004,dH 0x6b6aff6b6aff01ff6b6aff6f6eff6d6cff6b6a68ff6968ff6968ff6968ff6665ff01ff6665ff6765ff6665),
([w10,w69,w3,w4,w0,w2],dL 0x5,dS 0xa11090807060504,dH 0x6b6aff6c6aff6968ff6b6aff6766ff6766ff6b6aff01ff6968ff6766ff6b6aff01ff6968ff6766ff65),
([w6,w1,w13,w14,w0,w2],dL 0x0,dS 0x90a1e251a24170f0d021d012004,dH 0x706aff7271ff6e6aff7271ff706aff6fff6665ff6e6aff6665ff6d65ff6cff6b6a67ff6967ff6867ff6665),
([w6,w1,w3,w35,w0,w2],dL 0x0,dS 0x90a1e07081a170f0d01022004,dH 0x6f69ff7170ff6c69ff7170ff6f69ff6e6dff6665ff6c69ff6665ff6665ff6bff6a6967ff6867ff6867ff6665),
([w6,w25,w1,w3,w0,w2],dL 0x0,dS 0x20090a1a050621170f0d0c040301,dH 0x7170ff7170ff6e6d69ff6c67ff6f69ff7267ff7170ff6f69ff6e6dff6c67ff6bff6a6965ff6665ff686765ff6665),
([w1,w3,w4,w0,w70,w2],dL 0x0,dS 0x1703090a01020807060f1c212004,dH 0x726f6dff6968ff6968ff706fff716d6bff6c6b68ff706f6aff6e6d6aff6968ff6c6b6aff6665ff6665ff696865ff6765ff6665),
([w6,w47,w3,w4,w0,w2],dL 0x0,dS 0x1e090a0b061a2120170f0d0302040c01,dH 0x7372ff7372ff746aff737270ff71706aff7170ff6d67ff6f6a67ff6e67ff6d67ff6cff6b6a65ff6965ff6865ff676665),
([w6,w1,w3,w48,w0,w2],dL 0x0,dS 0x1e090a0507061c21170f0d0301022004,dH 0x7372ff7372ff746aff73726fff6e6aff71706fff6665ff6e6aff6d65ff6665ff6cff6b6a67ff6967ff6867ff6665),
([w6,w49,w1,w3,w0,w2],dL 0x0,dS 0x1e200a091c0605140717121a0c040103,dH 0x7271ff7271ff7069ff7271ff746967ff7367ff72716cff7069ff6f6e6cff6d6c67ff6bff6a6965ff6665ff686765ff6665),
([w6,w1,w3,w4,w0,w17],dL 0x0,dS 0x9050a190807061e21170f1c0301022004,dH 0x6e6aff757370ff6e6aff74736fff726f6aff71706fff6665ff6e6a65ff6d65ff6665ff6cff6b6a67ff6967ff6867ff6665),
([w71,w1,w3,w4,w0,w2],dL 0x0,dS 0x150807061a210a090f0d0301022004,dH 0x6d6cff6d6cff6f6aff6d6cff73706aff727170ff6665ff6f6aff6e65ff6665ff6d6c67ff6b6a67ff6967ff6867ff6665),
([w6,w50,w3,w4,w0,w2],dL 0x0,dS 0x90a0b061a21170f0d0301022004,dH 0x7271ff7271ff6e6aff72716fff706f6aff706fff6665ff6e6aff6d65ff6665ff6cff6b6a67ff6967ff6867ff6665),
([w6,w1,w4,w36,w0,w2],dL 0x0,dS 0x90a1e05061c21170f0d0203012004,dH 0x716aff7372ff6e6aff7372ff716aff706fff6665ff6e6aff6665ff6d65ff6cff6b6a67ff6967ff6867ff6665),
([w6,w26,w1,w4,w0,w2],dL 0x0,dS 0x1a21090a050620170f0d030c040102,dH 0x7170ff7170ff736aff6d67ff736aff7267ff71706eff6f6e6aff6f6eff6d67ff6cff6b6a65ff6965ff686765ff6665),
([w1,w3,w4,w0,w72,w2],dL 0x0,dS 0x1703090a010205060f1a212004,dH 0x716e6cff6968ff6968ff6f6eff706cff6968ff6f6e6aff6d6c6aff6b6a68ff6b6aff6665ff6665ff696865ff6765ff6665),
([w6,w51,w3,w4,w0,w2],dL 0x0,dS 0x90a05061a2120170f0d0302040c01,dH 0x7372ff7372ff6f6aff737270ff71706aff7170ff6d67ff6f6a67ff6e67ff6d67ff6cff6b6a65ff6965ff6865ff676665),
([w6,w1,w52,w4,w0,w2],dL 0x0,dS 0x90a05061a21170f0d0301022004,dH 0x7271ff7271ff6e6aff72716fff706f6aff706fff6665ff6e6aff6d65ff6665ff6cff6b6a67ff6967ff6867ff6665),
([w6,w53,w1,w4,w0,w2],dL 0x0,dS 0x8071e210a09060b0517151a030c040201,dH 0x7170ff7170ff75746aff7170ff736a67ff7267ff71706dff6f6dff6f6dff6e6d67ff6cff6b6a65ff6965ff686765ff6665),
([w6,w1,w3,w4,w0,w18],dL 0x0,dS 0x827090a05061e21170f1a0301022004,dH 0x6e6aff7271ff74736aff72716fff6e6aff706fff6665ff6e6a65ff6d65ff6665ff6cff6b6a67ff6967ff6867ff6665),
([w73,w1,w3,w4,w0,w2],dL 0x0,dS 0x1605061c210a090f0d0301022004,dH 0x6d6cff6d6cff726aff6d6cff6f6aff7170ff6665ff6f6aff6e65ff6665ff6d6c67ff6b6a67ff6967ff6867ff6665),
([w6,w54,w3,w4,w0,w2],dL 0x0,dS 0x1e090a05061a21170f0d0301022004,dH 0x7271ff7271ff736aff72716fff706f6aff706fff6665ff6e6a65ff6d65ff6665ff6cff6b6a67ff6967ff6867ff6665),
([w5,w37,w3,w4,w55,w2],dL 0x18,dS 0x110a1c072109170301022004,dH 0x706e6bff6f6bff01ff6b01ff6e01ff6d01ff6665ff6665ff6c65ff6665ff6b6a67ff6867ff6967ff6867ff6665),
([w33,w5,w1,w14,w0,w2],dL 0x0,dS 0x1a200917020c040a1e0d0625051801,dH 0x6b6aff7169ff6b6aff72716dff736aff726d69ff717065ff6b6aff6f6965ff6e6d65ff6cff6b6a66ff696866ff6766ff676665),
([w5,w1,w13,w34,w0,w2],dL 0xd044,dS 0x1e25051a240a0f0d062e1d012004,dH 0x726bff02ff6f6bff706dff726bff717069ff6665ff6f02ff696502ff6e65ff6d6701ff6c6b67ff6a6967ff6867ff6665),
([w7,w5,w1,w35,w0,w2],dL 0x0,dS 0x201a1b0917020c040a190d0806051801,dH 0x6b6aff7169ff736aff74716dff736aff7269ff717065ff6b6aff6f6965ff6e6d65ff6cff6b6a66ff696866ff6766ff676665),
([w5,w1,w3,w44,w0,w2],dL 0x55,dS 0x51e081a0a0f0d071b01022004,dH 0x706bff01ff6f69ff716dff706bff6f69ff6665ff6e6bff6a6965ff6665ff6d6701ff6c6b67ff6a6967ff6867ff6665),
([w5,w1,w3,w74,w0,w2],dL 0x0,dS 0xa1106051a09170f0d071b01022004,dH 0x726eff73ff6f6b69ff726eff71706bff717069ff6665ff6f6bff6665ff6665ff6e6d67ff6c6b67ff6a6967ff6867ff6665),
([w25,w7,w5,w1,w0,w2],dL 0x0,dS 0x1a170f0d0a1809130807210403010506,dH 0x6e6dff6a69ff7471ff736d67ff727167ff6a69ff70ff6665ff6f65ff6f65ff6e6d6bff6c6bff6a69ff6867ff6665),
([w5,w1,w3,w75,w0,w2],dL 0x0,dS 0x2713051907081a0a1f0f0d01022004,dH 0x7369ff726cff6d69ff72716cff717069ff6f6eff6665ff6d69ff6665ff6665ff6c6b67ff6a6967ff6867ff6867ff6665),
([w5,w1,w3,w76,w0,w2],dL 0x0,dS 0xa1106051a140709170f0d01022004,dH 0x726cff736d6cff6f6d69ff726cff717069ff71706dff6665ff6f69ff6e6d65ff6665ff6c6b67ff6a6967ff6867ff6867ff6665),
([w77,w5,w1,w3,w0,w2],dL 0x0,dS 0x111c2009170f0d020c040a080605071b01,dH 0x7572ff7572ff746fff73726cff746fff736c69ff727165ff706f65ff6e6965ff6d6c65ff6bff6a66ff696866ff6766ff676665),
([w5,w1,w3,w78,w0,w2],dL 0x0,dS 0xa081105061c0917150d1b0701022004,dH 0x726eff746e69ff7369ff726eff6f6bff717069ff6665ff6f6bff6665ff6665ff6e6d67ff6c6b67ff6a6967ff6867ff6665),
([w8,w5,w1,w3,w0,w17],dL 0x0,dS 0x1126191e20170f1c020c040a0908071b01,dH 0x7569ff7569ff7473ff716b69ff726e6bff716bff706965ff6f6e65ff6d65ff6c6b65ff6a6966ff6866ff6866ff6766ff676665),
([w79,w1,w3,w4,w0,w17],dL 0x0,dS 0x9050a190807061e21170f1c0301022004,dH 0x6e6aff757370ff6e6aff74736fff726f6aff71706fff6665ff6e6a65ff6d65ff6665ff6cff6b6a67ff6967ff6867ff6665),
([w80,w5,w1,w3,w0,w17],dL 0x0,dS 0x1126191e2009170f1c020c040a08071b01,dH 0x7570ff7570ff7473ff71706aff726d6aff716aff706f65ff6e6d65ff6c65ff6b6a65ff69ff6866ff6866ff6766ff676665),
([w56,w5,w38,w4,w0,w2],dL 0x0,dS 0x19300f110a0d1a0b0821040301,dH 0x716bff6e6dff6c6bff6867ff6c6bff6867ff706d65ff6f6b65ff6665ff6867ff6e6d6aff6c6b6aff69ff6867ff6665),
([w5,w1,w4,w81,w0,w2],dL 0x0,dS 0x1911072705061c210a300f0d03012004,dH 0x7469ff736cff6e69ff73726cff727169ff706fff6665ff6e69ff6d65ff6d65ff6c6b67ff6a6967ff6867ff6867ff6665),
([w7,w5,w1,w82,w0,w2],dL 0x0,dS 0x201a09171b0c04111e0d0806051801,dH 0x6b6aff7169ff6b6aff73716dff726aff6f69ff717065ff6b6aff6f6965ff6e6d65ff6cff6b6a66ff696866ff6766ff676665),
([w83,w7,w5,w1,w0,w2],dL 0x0,dS 0x201a170f0d0c040a18091308071b010506,dH 0x6c6bff756f6bff7471ff736b67ff727167ff706f67ff6eff6665ff6d65ff6d65ff6c6b68ff6a68ff6968ff696867ff6665),
([w5,w1,w4,w84,w0,w2],dL 0x0,dS 0xa1305061a2109170f0d03012004,dH 0x716cff726f6cff706fff716cff6e69ff706fff6665ff6e69ff6665ff6d65ff6c6b67ff6a6967ff6867ff6867ff6665),
([w5,w1,w85,w4,w0,w2],dL 0x0,dS 0x130a061a210917160d030118052004,dH 0x736eff736eff706bff726e67ff7167ff7167ff6665ff706bff6f65ff6665ff6e6d69ff6c6b69ff6a69ff6867ff6665),
([w7,w5,w1,w4,w0,w18],dL 0x0,dS 0x131921170f1a030c040a0906051801,dH 0x7369ff7369ff726eff716b69ff726e6bff716bff706965ff6f6e65ff6d65ff6c6b65ff6a6966ff6866ff6866ff6766ff676665),
([w8,w5,w1,w36,w0,w2],dL 0x0,dS 0x201c0b0917020c040a1e0d0605071b01,dH 0x6b6aff7168ff6968ff74716dff736aff7268ff717065ff6b6aff6f6865ff6e6d65ff6cff6b6a66ff696866ff6766ff676665),
([w5,w1,w4,w45,w0,w2],dL 0x7a,dS 0x71e061c210a0f0d051803012004,dH 0x716bff01ff7069ff726dff716bff7069ff6665ff6f6bff6a6965ff6e65ff6d6701ff6c6b67ff6a6967ff6867ff6665),
([w5,w1,w4,w86,w0,w2],dL 0x0,dS 0xa13061a2109170f0d051803012004,dH 0x726eff73ff7169ff726eff706bff7169ff6665ff706bff6665ff6f65ff6e6d67ff6c6b67ff6a6967ff6867ff6665),
([w26,w8,w5,w1,w0,w2],dL 0x0,dS 0x201a2f0f0d0c040a08071b010911180605,dH 0x6968ff756f68ff7471ff7368ff72716aff706f6aff6eff6d6bff6c6bff6c6b6aff696865ff6665ff6765ff6765ff6665),
([w87,w5,w1,w4,w0,w2],dL 0x0,dS 0x131a2109170f0d030c040a06051801,dH 0x7370ff7370ff726dff71706aff726dff716aff706f65ff6e6d65ff6c65ff6b6a65ff69ff6866ff6866ff6766ff676665),
([w88,w1,w3,w4,w0,w18],dL 0x0,dS 0x2827090a05061e21170f1a0301022004,dH 0x6e6aff7271ff7473ff72716fff6e6aff706fff6665ff6e6a65ff6d65ff6665ff6cff6b6a67ff6967ff6867ff6665),
([w89,w5,w1,w4,w0,w18],dL 0x0,dS 0x13192109170f1a030c040a06051801,dH 0x7370ff7370ff726dff71706aff726d6aff716aff706f65ff6e6d65ff6c65ff6b6a65ff69ff6866ff6866ff6766ff676665),
([w57,w5,w3,w39,w0,w2],dL 0x0,dS 0x1e1f0f130a1c0d2004060102,dH 0x706aff6968ff6b6aff6d6cff6b6aff6968ff6f6c65ff6e6a65ff6968ff6665ff6d6cff6b6aff6968ff67ff6665),
([w8,w5,w1,w90,w0,w2],dL 0x0,dS 0x201c0917180c0413190d0605071b01,dH 0x6b6aff7168ff6968ff73716dff726aff6f68ff717065ff6b6aff6f6865ff6e6d65ff6cff6b6a66ff696866ff6766ff676665),
([w91,w8,w5,w1,w0,w2],dL 0x0,dS 0x201a2f0f0d0c040a08071b010911180605,dH 0x6968ff756f68ff7471ff7368ff72716aff706f6aff6eff6d6bff6c6bff6c6b6aff696865ff6665ff6765ff6765ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p9_C5x0 : levelOK p9_T p9_K p9_P 4 (p9_D4.map Prod.fst) ((p9_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p9_I5 : LevelN p9_R p9_T 5 p9_D5 := levelStep p9_B p9_W p9_Q p9_I4 (chunks 64 p9_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p9_C5x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p9_D6p0 : List StD := [
([w22,w1,w3,w4,w0,w2],dL 0x5004001003,dS 0x16150f140b0a090308070602050104,dH 0x6e6d03ff6e6d03ff73716b6aff6e6d03ff72716967ff6b6a6967ff6e0403ff650401ff706504ff6f676504ff6e6d6603ff02ff6c6b6a66ff69686766ff666501),
([w9,w3,w23,w4,w0,w2],dL 0xa009008007006,dS 0x90711041a0a0d0805170f030c0118020b,dH 0x757003ff700503ff746e05ff730302ff727102ff6e0502ff700403ff6f6504ff6e0504ff6d04ff6c660301ff6b6601ff6a6601ff690201ff68676665),
([w9,w3,w4,w24,w0,w2],dL 0xe00d00c00700b,dS 0x913041c0d070a06170f0c031b1401180205,dH 0x767003ff750302ff747302ff700503ff726905ff7105ff700403ff6f6504ff6f0402ff6f6504ff6e660301ff6d6601ff6c0201ff6b6a6966ff68676665),
([w10,w9,w3,w4,w0,w2],dL 0x301000500a00d00f007,dS 0x90a07051702110408060c,dH 0x6f6906ff6e0604ff6d6704ff690603ff6c6603ff660403ff6b6a0602ff6a0702ff6a0402ff6a0302ff69680601ff0501ff670401ff660301ff650201),
([w9,w1,w13,w3,w4,w0,w2],dL 0xa01100d,dS 0xa1e0409170f0d021d010c,dH 0x6f6cff6f03ff6903ff6f01ff6901ff0301ff6f6cff6e69ff01ff03ff0201ff0201ff0201ff0302ff6d0201ff6c6b66ff6a6966ff6766ff6866ff6766ff65),
([w9,w1,w19,w3,w4,w0,w2],dL 0xa01200d,dS 0xa081307060b0409170f0d0301020c,dH 0x716cff716cff727069ff7301ff6901ff7201ff716cff01ff7003ff6fff0201ff0201ff0201ff6e02ff6d0201ff6c6b66ff6a6966ff6866ff6766ff6766ff65),
([w15,w9,w1,w3,w4,w0,w2],dL 0x1400d013,dS 0xd170f1b020c090a0708050401,dH 0x6b6aff6b6aff6968ff6a02ff7102ff6802ff0302ff0302ff0302ff6603ff706501ff6f6501ff6e01ff6d0201ff6cff6b6aff02ff6968ff67ff660302ff6501),
([w9,w1,w3,w20,w4,w0,w2],dL 0xd01500a,dS 0x11080a061b050b0409170f0d0301020c,dH 0x726cff7201ff6901ff746cff01ff73ff726cff716e69ff7101ff6e03ff0201ff0201ff7002ff6d0201ff6f6e6dff6c6b66ff6a6966ff6866ff6866ff6766ff65),
([w16,w9,w1,w3,w4,w0,w2],dL 0x1700a016,dS 0xd170f020c090a0705060401,dH 0x6b6aff6a02ff7002ff6b6aff6867ff6702ff0302ff0302ff6603ff0302ff6f6501ff6e6501ff650201ff6d6501ff6cff6b6aff02ff69ff6867ff660302ff6501),
([w10,w40,w3,w4,w0,w2],dL 0x1000500f003,dS 0xa23220d1f030211092108072006050401,dH 0x6e6d04ff756d04ff74726b6aff6e6d04ff73726867ff6b6a6867ff71650402ff01ff706502ff6f6502ff6e6d6966ff03ff6c6b6a66ff69686766ff66650201),
([w40,w1,w3,w4,w14,w0,w2],dL 0x18,dS 0xa1c06070d1a21091f0f0301022004,dH 0x6c01ff736cff6f6eff736cff6f6eff01ff6c01ff726eff71ff7001ff6665ff6f6e65ff6665ff6d65ff6665ff6c6b67ff6aff6867ff6967ff6867ff6665),
([w1,w3,w4,w46,w0,w2],dL 0x4005,dS 0x1603090a15010206080f211b07200b0405,dH 0x737202ff737202ff01ff737202ff756d6c69ff746f6d69ff737202ff716e6c65ff706f6e65ff6e6d6965ff686601ff6c6601ff686601ff6b6a6966ff68676665),
([w6,w10,w3,w4,w0,w2],dL 0x1000500300f,dS 0xa1e0d110921080706050f0302200104,dH 0x717004ff747004ff73726e6dff717004ff73726c6bff6e6d6c6bff71706765ff03ff6f6e6d65ff6c6b6765ff0201ff6a6601ff696601ff686601ff67666501),
([w6,w1,w13,w3,w4,w0,w2],dL 0x0,dS 0x608090a1e07051a24170f0d021d012004,dH 0x716aff7372ff6e6aff7372ff716aff7574ff7372ff716aff70ff6fff6665ff6e6aff6d65ff6665ff6d65ff6cff6b6a67ff6867ff6967ff6867ff6665),
([w6,w1,w3,w4,w14,w0,w2],dL 0x0,dS 0x8090a1c0607051a21170f0d0301022004,dH 0x7473ff7473ff6e6aff7473ff6e6aff75ff74736fff726aff71ff706fff6665ff6e6aff6665ff6d65ff6665ff6cff6b6a67ff6867ff6967ff6867ff6665),
([w6,w21,w1,w3,w4,w0,w2],dL 0x0,dS 0x1a0a2505082113091c070620170f0d030c040102,dH 0x7271ff7271ff78746aff7771ff706aff767574ff6d67ff706aff7367ff6d67ff7271ff706aff6fff6eff6d67ff6cff6b6a65ff6965ff6665ff686765ff6665),
([w6,w27,w1,w3,w4,w0,w2],dL 0x0,dS 0xa1c2507062011091a080521170f0d0c040301,dH 0x7170ff7770ff6f69ff7170ff767369ff757473ff6c67ff6f69ff6c67ff7267ff7170ff6f69ff6eff6dff6c67ff6bff6a6965ff6665ff6665ff686765ff6665),
([w6,w1,w19,w3,w4,w0,w2],dL 0x0,dS 0xa05190813091c07061a21170f0d0301022004,dH 0x7372ff7372ff6e6aff7772ff76756aff7470ff7372ff71ff70ff6fff6665ff6e6aff6d65ff6665ff6665ff6cff6b6a67ff6967ff6867ff6867ff6665),
([w6,w1,w3,w4,w0,w41,w2],dL 0x1c01b01a,dS 0xd090a05190807061e2117151c0301022004,dH 0x7403ff6e6aff76ff7574ff70ff6e6aff75746fff73ff726f6aff71706fff666502ff6502ff6e6a65ff6d65ff6665ff6cff6701ff6b6a67ff6967ff6867ff6665),
([w6,w15,w1,w3,w4,w0,w2],dL 0x14013,dS 0x26060d1b20090a1c07080504170f03020c01,dH 0x7170ff7170ff6e6dff7170ff767574ff6e6dff7002ff746b02ff7302ff726b02ff7170ff6fff6e6dff6cff6b02ff6aff696501ff686501ff676501ff666501ff6501),
([w6,w28,w1,w3,w4,w0,w2],dL 0x0,dS 0x26051e210a090d0807062017151c030c040201,dH 0x7372ff7372ff756aff7372ff77766aff706fff6d67ff756a67ff7467ff6d67ff7372ff71ff706fff6eff6d67ff6cff6b6a65ff6965ff6665ff686765ff6665),
([w6,w1,w3,w20,w4,w0,w2],dL 0x0,dS 0x727111a08090a06051c21170f0d0301022004,dH 0x7271ff7271ff77766aff7571ff74ff73ff72716fff6e6aff706fff6fff6665ff6e6aff6d65ff6d65ff6665ff6cff6b6a67ff6967ff6967ff6867ff6665),
([w6,w1,w3,w4,w0,w42,w2],dL 0x1f01e01d,dS 0xd070827090a05061e2117161a0301022004,dH 0x7103ff6e6aff76ff7271ff75ff74736aff72716fff6fff6e6aff706fff666502ff6502ff6e6a65ff6d65ff6665ff6cff6701ff6b6a67ff6967ff6867ff6665),
([w6,w16,w1,w3,w4,w0,w2],dL 0x17016,dS 0x28080d210b090a1a07050604170f03020c01,dH 0x7170ff7170ff767574ff7170ff6d6cff6d6cff7002ff746b02ff736b02ff7202ff7170ff6fff6eff6d6cff6b02ff6aff696501ff686501ff676501ff666501ff6501),
([w6,w29,w1,w3,w4,w0,w2],dL 0x0,dS 0x28071e200a090d0806052117161a0c040103,dH 0x7271ff7271ff767569ff7271ff7469ff6e6dff6c67ff746967ff6c67ff7367ff7271ff70ff6fff6e6dff6c67ff6bff6a6965ff6665ff6665ff686765ff6665),
([w15,w5,w1,w23,w4,w0,w2],dL 0x14,dS 0x111a0d04170f1b29090a19070805200b1801,dH 0x6e6dff6e6dff6b6aff766dff7574ff6b6aff6d01ff746801ff7001ff73ff726501ff716501ff7001ff6f6501ff6865ff6e6d66ff6cff6b6a66ff69ff686601ff676665),
([w5,w1,w3,w31,w4,w0,w2],dL 0x2400a021007023012,dS 0x90a1a08061b040b022001,dH 0x6f6eff6e05ff6c6aff6f6eff03ff6a0605ff6e04ff6d6804ff6c6aff6b01ff0301ff660301ff6a01ff696601ff680201ff0201ff0201ff0201ff650201ff6765ff6665),
([w16,w5,w1,w3,w24,w0,w2],dL 0x17,dS 0x131c0d040b170f2b0221090a1a070506142a1b01,dH 0x6e6dff786dff7776ff6e6dff6a69ff6a69ff6d01ff766f01ff75ff7401ff736501ff726501ff716501ff706501ff6f65ff6e6d66ff6cff6bff6a6966ff686601ff676665),
([w5,w1,w3,w4,w32,w0,w2],dL 0x2902b00d00702a015,dS 0x91c080a06041b0b03022101,dH 0x706dff706dff03ff6d06ff6f6a06ff6e01ff6d04ff6c69ff690504ff6c69ff0301ff660301ff6b6601ff6a0201ff6901ff0201ff0201ff650201ff6865ff6765ff6665),
([w5,w37,w3,w4,w14,w0,w2],dL 0x18,dS 0xa1c06070d2109172c1a0301022004,dH 0x6d01ff736dff6a01ff736dff7001ff01ff6d01ff726aff71ff7001ff6665ff6fff6665ff6e65ff6665ff6d6c67ff6b6a67ff6867ff6967ff6867ff6665),
([w10,w92,w3,w4,w0,w2],dL 0x1000500a00d003,dS 0x90a0717021108060405,dH 0x6e6905ff6d0503ff6c6803ff690502ff676502ff670302ff6b6a0504ff0401ff6a0403ff6a0402ff69660502ff0402ff680302ff67666502ff01),
([w10,w5,w93,w3,w4,w0,w2],dL 0x35034010,dS 0x1e13091120080706050c01,dH 0x6f01ff6e6cff6a69ff6e6c01ff6867ff6867ff6dff0201ff6a69ff6867ff6c6503ff0301ff0301ff0301ff0301ff6b01ff02ff6a69ff6867ff01ff666501),
([w10,w5,w11,w4,w0,w2],dL 0x37018010036,dS 0x1e0d09110a21080706050401,dH 0x700302ff6d6c02ff706f03ff6e0302ff686703ff686703ff6c0201ff0201ff0201ff0201ff6d6c02ff04ff6b6a6966ff68676603ff66650201),
([w7,w10,w5,w4,w0,w2],dL 0x3900d010038,dS 0x131e09210a0d1908070106040520,dH 0x727002ff727002ff716c6b6aff70690201ff0201ff0201ff650302ff0403ff6f6503ff0201ff6e0302ff6d6c6866ff6b6a6866ff69660201ff68676665),
([w10,w5,w3,w12,w0,w2],dL 0x3b01901003a,dS 0x91e0d130a08072006050401,dH 0x6f0302ff700302ff6b6a03ff6d6c02ff6f6e03ff6b6a03ff6c0201ff0201ff0201ff0201ff6d6c02ff04ff6b6a6603ff69686766ff66650201),
([w8,w10,w5,w3,w0,w2],dL 0x3d00a01003c,dS 0x11090a0d1e06050108040720,dH 0x706f02ff706f02ff6d6c6b6aff6f690201ff0201ff0201ff650302ff0403ff676503ff0201ff6e0302ff6d6c6866ff6b6a6866ff69660201ff68676665),
([w10,w5,w3,w4,w30,w0,w2],dL 0x1901801003f03e,dS 0x80705060903022120040c01,dH 0x403ff04ff03ff6c05ff6f04ff706fff6c04ff6e6dff6e6dff6e6dff6c6502ff0302ff650302ff6b65ff6a65ff6867ff01ff6867ff6967ff6867ff676665),
([w33,w5,w1,w3,w4,w0,w2],dL 0x2402b041042,dS 0x6081a21090a0d1e0705042001,dH 0x6a02ff6d04ff6b6aff6d03ff6b6aff717001ff6602ff6f6aff6e66ff6766ff6d6501ff0201ff0201ff0201ff0201ff6cff6b6aff6902ff6802ff6766ff650201),
([w5,w1,w13,w14,w0,w2],dL 0x4301800d,dS 0xa251a2f091e0d2e061d1801052004,dH 0x6e6d02ff736b01ff6d0201ff6f6702ff6e6d6702ff720201ff666501ff710201ff666501ff670201ff706f6803ff6e6d02ff6c6b01ff6a696867ff666501),
([w7,w5,w1,w13,w4,w0,w2],dL 0x21,dS 0x131e1a2409170f1d0a0d08052004062901,dH 0x7571ff7571ff736cff7571ff746cff01ff6968ff736cff7268ff7268ff717065ff6f6c65ff6e65ff6e65ff6968ff6dff6c6701ff6b6701ff6aff696867ff676665),
([w8,w5,w1,w13,w3,w0,w2],dL 0x29,dS 0x111e1a2409170f021d0a0d06072004082b01,dH 0x7672ff7672ff756cff7672ff756cff01ff6968ff746cff6968ff7368ff727165ff706c65ff6f6b65ff6e65ff6968ff6dff6c6701ff6b6701ff6aff696867ff676665),
([w5,w1,w11,w4,w14,w0,w2],dL 0x2b,dS 0x1e11091c06071a210a300f0d02030518012004,dH 0x776cff766fff716cff76726fff716cff01ff75ff7401ff73ff726801ff6665ff716cff6665ff7065ff696865ff6f6e67ff6d6c67ff6b67ff6a67ff696867ff6665),
([w5,w1,w3,w12,w14,w0,w2],dL 0x24,dS 0x1e0908131c051a0a1f0f0d071b01022004,dH 0x756bff726eff6f6bff74ff6f01ff73ff72706eff716bff01ff706901ff6665ff6f6bff6665ff6a6965ff6665ff6e6d67ff6c6b67ff6867ff6a6967ff6867ff6665),
([w5,w1,w3,w4,w55,w0,w2],dL 0x21018,dS 0x110a072109170f0d0301022004,dH 0x6d01ff716dff02ff706dff6f6a01ff01ff0201ff6a02ff0201ff6f01ff6665ff6a65ff6665ff6e65ff6665ff6d6c67ff6b6a67ff6867ff6967ff6867ff6665),
([w5,w1,w3,w4,w34,w0,w2],dL 0x2904900d048047,dS 0x1e1a080d05210a0301022004,dH 0x7002ff03ff6f6dff6a0502ff6f6dff6e02ff6a03ff6d6c03ff0302ff6c03ff6602ff0403ff650403ff6b65ff6665ff6a6701ff0201ff670201ff6967ff6867ff6665),
([w5,w1,w3,w4,w94,w0,w2],dL 0x2902b04d04e,dS 0x1e071c062505080d1a21130301022004,dH 0x7402ff03ff726cff6a0402ff6d6cff7302ff6a03ff726cff7102ff706f6eff6602ff6d6c65ff6665ff6b65ff6665ff6a6701ff0201ff670201ff6967ff6867ff6665),
([w21,w7,w5,w1,w4,w0,w2],dL 0x0,dS 0x1a21170f030a0825051813091c0d072004010206,dH 0x6e6dff6e6dff78726bff6968ff6c6bff7768ff766d66ff756b66ff7466ff6968ff73ff6c6bff72716fff6968ff706f66ff6e6dff6c6bff6aff6968ff6766ff65),
([w21,w5,w1,w3,w12,w0,w2],dL 0xa,dS 0x1e1a25051f0f0831130a1c0d070620040102,dH 0x766bff01ff75706bff6e6dff6c6bff747370ff6867ff6c01ff706701ff6867ff726d65ff716b65ff706f65ff6665ff6867ff6e6dff6c6bff6aff69ff6867ff6665),
([w5,w1,w3,w95,w4,w0,w2],dL 0x24021051052,dS 0x1e081c250706050d1a211101022004,dH 0x7302ff6904ff6c6bff03ff6c6bff7202ff690302ff716e6bff706f6eff6d02ff6602ff6c6b65ff6a65ff6665ff6665ff696701ff0201ff0201ff670201ff6867ff6665),
([w27,w5,w1,w11,w4,w0,w2],dL 0xd,dS 0x191c2507300f062e110a1a0d080521040301,dH 0x766bff6e6dff6c6bff01ff756f6bff74736fff6867ff6c01ff6867ff6f6701ff726d65ff716b65ff6665ff706f65ff6867ff6e6dff6c6bff6aff69ff6867ff6665),
([w8,w27,w5,w1,w3,w0,w2],dL 0x0,dS 0x1c20170f1109052104030a1a0d0625071b0108,dH 0x7372ff7372ff776b6aff706fff6c6bff766f6aff757266ff746b66ff6e6a66ff706fff7372ff6c6bff71ff706fff6e66ff6dff6c6b67ff6a6967ff6867ff686766ff65),
([w5,w1,w3,w35,w0,w2],dL 0x5401800a,dS 0xa1a2f091e0d1b07011802052004,dH 0x6e6d02ff726b01ff6b0201ff6f6702ff6e6d6702ff6b0201ff666501ff710201ff666501ff660201ff706f6803ff6e6d02ff6c6b01ff6a696867ff666501),
([w25,w5,w1,w3,w0,w2],dL 0x18056024,dS 0x320b090a1a0d05080621041b030701,dH 0x736e03ff716b03ff6d6b03ff71706a69ff6f6e03ff726b03ff706502ff6e0302ff676502ff6a696502ff71706601ff6f6e6c66ff6d6c6b66ff6a696866ff68676665),
([w96,w5,w1,w3,w4,w0,w2],dL 0x2b029024057058,dS 0x331e080d1a2113091c0706042001,dH 0x7102ff726c02ff7069ff6c05ff716eff7069ff6602ff6f6e66ff6d66ff6766ff6c6501ff0201ff0201ff0201ff0201ff6bff6a02ff690403ff6802ff6766ff650201),
([w7,w5,w1,w19,w4,w0,w2],dL 0x0,dS 0x131c1a1b20091703020c040a190d080706051801,dH 0x6c6bff7873ff6a69ff7873ff77ff69ff74736eff766bff7569ff746eff737265ff6c6bff7165ff7065ff6f6e65ff6dff6c6b66ff6a6966ff68ff6766ff676665),
([w5,w1,w19,w3,w12,w0,w2],dL 0x19,dS 0x270905131c061a0a1f0f0d071b01022004,dH 0x756bff74ff6f6b69ff726eff7301ff736901ff726eff71ff6901ff70ff6665ff6f6bff6a6965ff6665ff6665ff6e6d67ff6c6b67ff6a6967ff6867ff6867ff6665),
([w8,w5,w1,w19,w3,w0,w2],dL 0x29,dS 0x1119331c061a2009170f0d020c040a0805071b01,dH 0x7671ff7871ff776e68ff7671ff75ff74ff72716bff736eff726b68ff726bff717065ff6f6e65ff6d6865ff6d65ff6c6b65ff6aff6966ff696866ff6601ff6766ff676665),
([w47,w5,w3,w4,w0,w2],dL 0xa01902101803100705a,dS 0x1e0a1c0b070608090d03021a21200401,dH 0x746c03ff736e0706ff746c03ff736f0504ff726c03ff71706f6eff6d6501ff6c0301ff6b6501ff6a6501ff676602ff69660302ff686602ff676602ff66650201),
([w5,w1,w3,w48,w0,w2],dL 0x1802405b03100d,dS 0x51c212f091e0d031b01072e062004,dH 0x6e6d02ff6f6904ff690402ff0501ff6d0201ff73670401ff666501ff720201ff716501ff666501ff706f6a03ff6e6d02ff6c6b6a69ff686701ff666501),
([w49,w5,w1,w3,w0,w2],dL 0x1805c00d019029,dS 0x2f1e18091c1a06080504211b010703,dH 0x726e02ff0503ff6b0302ff6a6903ff6e0302ff716b6903ff73706504ff726e02ff716b03ff6a6903ff70660201ff6f6e6c66ff6d6c6b66ff6a696866ff68676665),
([w8,w5,w1,w3,w0,w41,w2],dL 0xa05e05d01c029,dS 0xd110506191e2009151c020c040a08071b01,dH 0x6f02ff756fff76ff756fff74ff73726dff706f02ff6a0504ff716d6aff706aff6f6503ff650302ff6e6d65ff6c65ff6b6a65ff69ff6601ff6866ff6866ff6766ff676665),
([w5,w1,w3,w4,w0,w17,w2],dL 0x2901902101801c05f,dS 0x5190807061e210f1c0301022004,dH 0x3ff6d02ff0302ff0502ff6f0605ff6d6aff040302ff7202ff716e6aff706f6eff6602ff6665ff6d6a65ff6c65ff6665ff6701ff670201ff6b6a67ff6967ff6867ff6665),
([w5,w1,w3,w4,w0,w17],dL 0x1901805f03100d,dS 0xa19212f091e1c031b01072e062004,dH 0x6e6d02ff736f6905ff6e6d02ff0401ff720201ff670401ff666501ff6d0201ff716501ff666501ff706f6a03ff6e6d02ff6c6b6a69ff686701ff666501),
([w5,w50,w3,w4,w0,w2],dL 0xa01900d02b061031007,dS 0xa081a212f091e0d031b07011802062004,dH 0x6f6e02ff756b0706ff6f6e02ff75670504ff6f6e02ff746b6967ff666501ff730201ff726501ff666501ff71706803ff6f6e02ff6d6c6b68ff6a696867ff666501)]
set_option maxHeartbeats 0 in
noncomputable def p9_D6p1 : List StD := [
([w5,w1,w3,w4,w0,w97,w2],dL 0x1902b062063,dS 0x51e0807061a21090f0d0301022004,dH 0x3ff6c04ff0402ff6c04ff7170ff6e6aff6c03ff7302ff726f6aff71706fff6602ff6665ff6e6aff6d65ff6665ff6c6701ff670201ff6b6a67ff6967ff6867ff6665),
([w15,w7,w5,w1,w4,w0,w2],dL 0x6500d062064,dS 0xa0d2009130708040105,dH 0x6b6aff6b6aff6968ff6a03ff0403ff0403ff6a6601ff0201ff0201ff0201ff6eff6d0302ff6803ff6c6704ff0201ff6b6a02ff03ff6968ff670403ff660201ff65),
([w15,w8,w5,w1,w3,w0,w2],dL 0x6500a062066,dS 0x26060d200a1409111c0504010708,dH 0x6c6bff6c6bff727170ff6f6b02ff706804ff6f6804ff6b6701ff0201ff0201ff0201ff6eff6665ff6665ff6d6804ff0201ff6c6b02ff6aff69ff680403ff670201ff6665),
([w28,w5,w1,w3,w12,w0,w2],dL 0x0,dS 0x926051e1f151c1b0a130d08070604200201,dH 0x7370ff76ff6b6aff6e6dff757470ff6b6aff6867ff737067ff6f6a67ff6867ff726d65ff717065ff6f6a65ff6665ff6867ff6e6dff6cff6b6aff69ff6867ff6665),
([w8,w28,w5,w1,w3,w0,w2],dL 0x0,dS 0x26051e17151c11090d06042002010a1b0807,dH 0x706fff706fff767571ff6c6bff74716bff6c6bff736f69ff727169ff6a69ff6c6bff706fff6eff6dff6c6bff6a69ff68ff6665ff6665ff6765ff6765ff6665),
([w5,w3,w38,w4,w0,w2],dL 0x1800d02b06a008007,dS 0x1e111a21080a0d031b0720040118020b,dH 0x740602ff736f02ff726e06ff6a0201ff720601ff716901ff0504ff0504ff70650504ff6a0201ff6f660302ff6e660302ff6d6c6b66ff6a6901ff68676665),
([w7,w5,w1,w11,w4,w0],dL 0x401802106b,dS 0x131a211b040709340d110a01,dH 0x6f6803ff70696803ff706903ff6f6803ff6e6d6c6bff6a6903ff0401ff0401ff0401ff0401ff68660302ff676602ff01ff676602ff66650201),
([w5,w11,w38,w4,w0,w2],dL 0x1803700802b06a,dS 0x19111a210408341c070a18010b,dH 0x710503ff706803ff6f6a05ff706803ff6f6a05ff6e6d6c69ff6b0302ff6a0502ff696502ff0402ff68660301ff0301ff0301ff0301ff6766650201),
([w5,w1,w11,w4,w98,w0,w2],dL 0x2b,dS 0x1911091c06071a210a300f0d030518012004,dH 0x766bff756eff706bff75716eff706bff01ff74ff7301ff72ff7101ff6665ff706bff6f65ff6f65ff696865ff6e6d67ff6c6b67ff6a67ff6a67ff696867ff6665),
([w56,w5,w1,w11,w4,w0,w2],dL 0x0,dS 0x19131c2507300f062e110a1a0d080521040301,dH 0x776bff6e6dff6c6bff76ff756f6bff74736fff6867ff6c6bff6867ff6f67ff726d65ff716b65ff6665ff706f65ff6867ff6e6dff6c6bff6aff69ff6867ff6665),
([w5,w1,w11,w20,w4,w0,w2],dL 0x18,dS 0x1907111a09061c210a300f0d030518012004,dH 0x766bff746eff7501ff746eff73ff01ff72ff7168ff716801ff6801ff6665ff706bff6f65ff6f65ff696865ff6e6d67ff6c6b67ff6a67ff6a67ff696867ff6665),
([w29,w5,w1,w11,w4,w0,w2],dL 0x0,dS 0x2807091e30161a180a110d08060504210103,dH 0x7370ff6e6dff767570ff74ff6a69ff6a69ff6867ff737067ff6867ff6f6967ff726d65ff717065ff6665ff6f6965ff6867ff6e6dff6cff6bff6a69ff6867ff6665),
([w5,w1,w11,w4,w30,w0],dL 0x2206e01806d004,dS 0x1e0806190a11211b070b050104,dH 0x1ff716e03ff706d6c69ff6f6703ff6f6703ff6f6703ff6e050403ff6d6c6b65ff6b6a6965ff68676503ff0201ff0201ff0201ff0201ff66650201),
([w5,w1,w58,w3,w4,w0,w2],dL 0x18024029071057,dS 0x53508131c07060d1a2109012004,dH 0x6805ff6f68ff6b6aff6805ff72716aff706dff6f6801ff6eff6d0403ff6c01ff6601ff6b6a65ff6965ff6665ff6665ff686702ff0201ff0201ff0201ff670201ff6665),
([w7,w5,w1,w4,w99,w0,w2],dL 0x0,dS 0x13071a20210917030c0411190d060825051801,dH 0x6c6bff7772ff6c6bff7772ff756bff76ff73726eff756bff746eff736e69ff727165ff6c6bff7065ff7065ff6f6e65ff6dff6c6b66ff6aff696866ff6766ff676665),
([w7,w5,w1,w100,w4,w0,w2],dL 0x21,dS 0x131e1a2109170f030a0d08052004062901,dH 0x7571ff7571ff736cff7571ff746cff01ff6968ff736cff7268ff7268ff717065ff6f6c65ff6e65ff6e65ff6968ff6dff6c6701ff6b6701ff6aff696867ff676665),
([w7,w5,w1,w4,w0,w101,w2],dL 0xd065072062,dS 0x131a210937030a050d3607082004062901,dH 0x7572ff7572ff04ff7572ff6b6aff6b6aff6901ff680403ff746dff7368ff726502ff650201ff716d65ff7065ff6968ff6fff6eff6d6c67ff6b6a67ff696867ff676665),
([w7,w5,w1,w58,w4,w0,w2],dL 0x71057018,dS 0x13191a1b20090c04350d080706051801,dH 0x746fff746fff6a69ff740201ff73ff69ff706f02ff726bff7169ff706dff6f6503ff0302ff0302ff650302ff6e6d65ff01ff6c6b66ff6a6966ff68ff6766ff676665),
([w7,w5,w1,w20,w4,w0,w2],dL 0x21,dS 0x130727381a081c2109170f0d030c040a06051801,dH 0x7570ff7870ff77766dff7570ff74ff73ff71706aff726dff716aff716aff706f65ff6e6d65ff6c65ff6c65ff6b6a65ff69ff6866ff6866ff6601ff6766ff676665),
([w7,w5,w1,w4,w0,w42,w2],dL 0xd07407301f021,dS 0xd130708271e2109161a030c040a06051801,dH 0x6f02ff756fff76ff756fff74ff73726dff706f02ff6a0504ff716d6aff706aff6f6503ff650302ff6e6d65ff6c65ff6b6a65ff69ff6601ff6866ff6866ff6766ff676665),
([w16,w7,w5,w1,w4,w0,w2],dL 0x7700d076075,dS 0x28080d210a0b09131a0704010506,dH 0x6c6bff6c6bff727170ff6f6b02ff706804ff6f6804ff6b6701ff0201ff0201ff0201ff6eff6665ff6665ff6d6804ff0201ff6c6b02ff6aff69ff680403ff670201ff6665),
([w29,w7,w5,w1,w4,w0,w2],dL 0x0,dS 0x28071e17161a0a1813090d08042101030605,dH 0x6e6dff6e6dff767571ff6a69ff747169ff6a69ff736d67ff727167ff6867ff6a69ff70ff6665ff6665ff6f65ff6f65ff6e6dff6cff6bff6a69ff6867ff6665),
([w5,w1,w4,w36,w0,w2],dL 0x7901900d,dS 0xa1c2f091e0d1805031b01072004,dH 0x6e6d02ff726b01ff6b0201ff6f6702ff6e6d6702ff6b0201ff666501ff710201ff666501ff670201ff706f6803ff6e6d02ff6c6b01ff6a696867ff666501),
([w26,w5,w1,w4,w0,w2],dL 0x2401807b02b,dS 0x321a211b03090a1c0d070608200418010502,dH 0x766e03ff71706b04ff756e03ff71706a69ff6f6e03ff74736b69ff706502ff6e0302ff726502ff6a696502ff71706601ff6f6e6c66ff6d6c6b66ff6a696866ff68676665),
([w102,w5,w1,w3,w4,w0,w2],dL 0x2402102b07c07d,dS 0x1e38060d1c2111091a0805042001,dH 0x7202ff6c05ff726eff716c02ff7068ff7068ff6602ff6f6e66ff6d66ff6766ff6c6501ff0201ff0201ff0201ff0201ff6bff6a02ff6902ff680403ff6766ff650201),
([w8,w5,w1,w3,w20,w0,w2],dL 0x0,dS 0x1a111c210b091703020c040a270d080605071b01,dH 0x6c6bff7773ff78ff7773ff6968ff68ff75736eff766bff756eff7468ff737265ff6c6bff7165ff706865ff6f6e65ff6dff6c6b66ff6aff696866ff6766ff676665),
([w51,w5,w3,w4,w0,w2],dL 0x2901900d01803100707f,dS 0xd0a1e051b06080903021a21200401,dH 0x716903ff726d0706ff736903ff726e0504ff716903ff706f6e6dff6c6501ff690301ff6b6501ff6a6501ff676602ff69660302ff686602ff676602ff66650201),
([w5,w1,w52,w4,w0,w2],dL 0x1902b08003100a,dS 0x61a212f09190d3908011802052004,dH 0x6e6d02ff0501ff6d0201ff6f6704ff670402ff736b0401ff666501ff720201ff716501ff666501ff706f6803ff6e6d02ff6c6b01ff6a696867ff666501),
([w53,w5,w1,w4,w0,w2],dL 0x2901908100d018021,dS 0xa212f1e031b091a1c080607042018020501,dH 0x736e02ff766b0605ff6f6e02ff6a6903ff6e0302ff756903ff74706504ff736e02ff72716b65ff6a6903ff70660201ff6f6e6c66ff6d6c6b66ff6a696866ff68676665),
([w5,w1,w3,w4,w0,w18,w2],dL 0x2901902101801f082,dS 0x72705061e210f1a0301022004,dH 0x3ff6d02ff0302ff060502ff7102ff706a03ff0302ff6e0403ff6d6aff6f6eff6602ff6665ff6d6a65ff6c65ff6665ff6701ff670201ff6b6a67ff6967ff6867ff6665),
([w5,w1,w3,w4,w0,w18],dL 0x1901808203100a,dS 0x2706212f091e1a3908011802052004,dH 0x6e6d02ff0501ff730201ff6f6704ff670402ff726b0401ff666501ff6d0201ff716501ff666501ff706f6803ff6e6d02ff6c6b01ff6a696867ff666501),
([w5,w54,w3,w4,w0,w2],dL 0xa02400d018084031007,dS 0xa061a212f091e0d031b08011802052004,dH 0x6f6e02ff756b0706ff6f6e02ff75670504ff6f6e02ff746c6b67ff666501ff730201ff726501ff666501ff71706803ff6f6e02ff6d6c6b68ff6a696867ff666501),
([w5,w1,w3,w4,w0,w103,w2],dL 0x24018076085,dS 0x71e05061c21090f0d0301022004,dH 0x3ff6c03ff0302ff6c04ff7202ff716a03ff6c03ff706fff6e6aff706fff6602ff6665ff6e6aff6d65ff6665ff6c6701ff670201ff6b6a67ff6967ff6867ff6665),
([w16,w8,w5,w1,w3,w0,w2],dL 0x7700a076086,dS 0xa0d2009110506040107,dH 0x6b6aff6b6aff6968ff6a03ff0403ff0403ff6a6601ff0201ff0201ff0201ff6eff6d0302ff6803ff6c6704ff0201ff6b6a02ff03ff6968ff670403ff660201ff65),
([w5,w3,w4,w39,w0,w2],dL 0x1900a00d02408a00c007,dS 0x1e1c07060a0d2004031b1401180205,dH 0x730702ff6d0201ff720701ff0604ff0604ff71040201ff6f0502ff706505ff6d6c05ff69650504ff6f660302ff6e660302ff6d6c01ff6b6a6966ff68676665),
([w8,w5,w1,w3,w12,w0],dL 0x401902908b,dS 0x1c111a093a200b04050d130a01,dH 0x6f6803ff716803ff706d03ff6f6803ff6e6d03ff6c6b6a69ff0401ff0401ff0401ff0401ff68660302ff01ff676602ff676602ff66650201),
([w5,w3,w12,w39,w0,w2],dL 0x1903b00c02408a,dS 0x1e3a1a131c0d2006040a1b1401180205,dH 0x740503ff716b03ff706f05ff730302ff720502ff0402ff716b03ff706f6d65ff6e6d6c65ff696502ff6b660301ff0301ff0301ff6a69660201ff68676665),
([w5,w1,w3,w12,w104,w0,w2],dL 0x24,dS 0x1e0908131c051a0a1f0f0d071b01022004,dH 0x756bff726eff6f6bff74ff6f01ff73ff72706eff716bff01ff7001ff6665ff6f6bff6665ff6a6965ff6665ff6e6d67ff6c6b67ff6867ff6a6967ff6867ff6665),
([w57,w5,w1,w3,w12,w0,w2],dL 0x0,dS 0x1e111a25051f0f0831130a1c0d070620040102,dH 0x776bff76ff75706bff6e6dff6c6bff747370ff6867ff6c6bff7067ff6867ff726d65ff716b65ff706f65ff6665ff6867ff6e6dff6c6bff6aff69ff6867ff6665),
([w5,w1,w3,w12,w30,w0],dL 0x2208e01908d004,dS 0x2706081e0a131b07200b050104,dH 0x1ff6f6a03ff6f6a03ff716e03ff706d6c67ff6f6a03ff6e050403ff6d6c6965ff6b6a6503ff69686765ff0201ff0201ff0201ff0201ff66650201),
([w5,w1,w3,w59,w4,w0,w2],dL 0x1902b02109107c,dS 0x73b1a081106050d1c210901022004,dH 0x6905ff6905ff73726bff6f69ff71ff7001ff6f69ff6c6bff6e6dff6d0403ff6601ff6c6b65ff6a65ff6665ff6665ff696702ff0201ff0201ff670201ff6867ff6665),
([w8,w5,w1,w3,w105,w0,w2],dL 0x0,dS 0x111c05212009170f020c04131a0d080625071b01,dH 0x7873ff7873ff6c6bff7873ff776b69ff76ff74736eff6c6bff756eff746e69ff737265ff716b65ff7065ff706965ff6f6e65ff6dff6c6b66ff6aff696866ff6766ff676665),
([w8,w5,w1,w106,w3,w0,w2],dL 0x29,dS 0x111e1a09170f020a0d06072004082b01,dH 0x7471ff7471ff736cff7471ff736cff01ff6968ff726cff6968ff6968ff717065ff6f6c65ff6e6b65ff6e65ff6968ff6dff6c6701ff6b6701ff6aff696867ff676665),
([w8,w5,w1,w3,w0,w107,w2],dL 0xa077092076,dS 0x111c092c020a070d3c05062004082b01,dH 0x7472ff7472ff04ff7472ff6b6aff6b6aff6901ff680403ff736dff6968ff726502ff650201ff716d65ff706a65ff6968ff6fff6eff6d6c67ff6b6a67ff696867ff676665),
([w8,w5,w1,w3,w59,w0,w2],dL 0x9107c019,dS 0x1a111c200b09020c043b0d080605071b01,dH 0x7470ff740201ff75ff7470ff6968ff68ff727002ff736bff726dff7168ff706503ff0302ff650302ff6f6865ff6e6d65ff01ff6c6b66ff6aff696866ff6766ff676665),
([w5,w108,w3,w4,w0,w2],dL 0x10096031007,dS 0x6081a213d0a1e0d031b07011802052004,dH 0x6f0402ff717004ff6f6e02ff717004ff6f6e02ff75746b67ff660401ff730201ff726501ff666501ff7170680403ff6f6e02ff6d6c6b68ff6a696867ff666501)]
noncomputable def p9_D6 : List StD := p9_D6p0 ++ p9_D6p1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p9_C6x0 : levelOK p9_T p9_K p9_P 5 (p9_D5.map Prod.fst) ((p9_D6.drop (0*64)).take 64) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p9_C6x1 : levelOK p9_T p9_K p9_P 5 (p9_D5.map Prod.fst) ((p9_D6.drop (1*64)).take 64) = true := by decide +kernel
theorem p9_I6 : LevelN p9_R p9_T 6 p9_D6 := levelStep p9_B p9_W p9_Q p9_I5 (chunks 64 p9_D6 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p9_C6x0
  · exact p9_C6x1
  ))
set_option maxHeartbeats 0 in
noncomputable def p9_D7 : List StD := [
([w9,w1,w3,w4,w0,w2],dL 0xa00d005004002001,dS 0x906080a0d1b040b170f030201,dH 0x716e03ff716e03ff6f6d6c06ff716e0503ff706d6a05ff706f6a0605ff6e0403ff6d6b04ff6c6b04ff6b6a04ff69650301ff686501ff676501ff666501ff0201),
([w40,w1,w3,w4,w0,w2],dL 0x19018004002005001,dS 0x1a090a1c0507060d2104201f03020c01,dH 0x737204ff737204ff746f6d0605ff73720504ff71706d0605ff706f6e0605ff6a0402ff6d6a02ff6c6a02ff6b6a02ff69650401ff0301ff686501ff676501ff66650201),
([w6,w1,w3,w4,w0,w2],dL 0x4002005001,dS 0x1a090a1c050706080d2104200f03020c01,dH 0x747304ff747304ff75706e6dff747304ff72716f6dff71706f6eff6b6a02ff6d6a02ff6c6a02ff6b6a02ff0301ff696501ff686501ff676501ff66650201),
([w5,w1,w3,w23,w4,w0,w2],dL 0x1802202100a020005007006,dS 0x9111a0a1c0d07080401180220,dH 0x716e07ff6e0705ff6b6a05ff700702ff6f0802ff6a0502ff6e0706ff6d6c6706ff6b6a05ff03ff0302ff0302ff0302ff6902ff0302ff0403ff0403ff0403ff04030201ff68676601ff650201),
([w109,w5,w1,w3,w4,w0,w2],dL 0x2202701800a005007026025,dS 0xa0d0b04091c072001,dH 0x690806ff6d0805ff670605ff690806ff6c6b6806ff670605ff0403ff0403ff0403ff0403ff0402ff0402ff0402ff0402ff6a0302ff69080703ff680603ff670503ff04ff6603ff6504030201),
([w5,w1,w3,w4,w24,w0,w2],dL 0x1902902200d02800500700b,dS 0x9131c1a0d0a0604031b01180221,dH 0x726d06ff710602ff700802ff6d0706ff6f6e6907ff03ff6d0605ff6c6705ff6c0502ff6c6705ff0302ff0302ff6b02ff0302ff0302ff0403ff0403ff04030201ff6a696601ff68676601ff650201),
([w110,w5,w1,w3,w4,w0,w2],dL 0x2202e01900d00500702d02c,dS 0xd0a04091a052101,dH 0x690806ff690806ff6c6806ff6b0805ff670605ff670605ff0403ff0403ff0403ff0403ff0402ff0402ff0402ff0402ff6a0302ff69080703ff680603ff04ff670503ff6603ff6504030201),
([w5,w37,w3,w4,w0,w2],dL 0x2201901800303000502f,dS 0x90a1c1a050706210302012004,dH 0x717007ff717007ff6f6e6c0605ff71700705ff6f6e6d0605ff6d6c6b0605ff666502ff0402ff6a6502ff666502ff0302ff670302ff696702ff686702ff66650201),
([w5,w1,w3,w4,w0,w111,w2],dL 0x2201900a01800d003033005032031007,dS 0x906081e0d031b07011802052004,dH 0x720b01ff6f6e02ff04ff0a09ff6b0901ff6f6e02ff0807ff670701ff6f6e02ff71706b67ff0401ff0601ff0401ff0401ff0401ff0504ff05040301ff6f6e02ff6d6c6b68ff6a696867ff666501),
([w10,w5,w1,w3,w4,w0,w2],dL 0x2201000a00d00500700300f,dS 0x90a07051108060401,dH 0x6d6908ff6c0806ff6b6806ff690805ff6a6705ff670605ff0403ff0403ff0403ff0403ff0402ff0402ff0402ff0402ff0302ff69080703ff04ff680603ff670503ff6603ff6504030201),
([w10,w5,w3,w4,w0,w2],dL 0x1901801000500a00d00700300f,dS 0x1e0a0709050d0211210820060401,dH 0x726f6b0807ff716b690905ff706d690905ff6f6b670804ff6e6d670804ff6e67080504ff6b6502ff6d6502ff69650502ff6c6502ff6b68660703ff06ff6a69660503ff6867660403ff66650201),
([w5,w1,w13,w3,w4,w0,w2],dL 0x2404100a01100d018040,dS 0xa061e1a24090d021d012004,dH 0x6e6a02ff706b0706ff6d6a02ff6f6b02ff6e6a02ff6f0502ff6b0602ff6e6a02ff03ff05ff6b666503ff6d6a0402ff6c650403ff66050402ff6c040302ff6b6701ff6a0201ff686701ff696701ff686701ff67666501),
([w5,w1,w3,w4,w14,w0,w2],dL 0x4801802902b01902404604500d,dS 0x1e0a1a21090d02031b010718052004,dH 0x73726f09ff720901ff6e0501ff726907ff716e690807ff06ff726701ff6e670501ff04ff670401ff666501ff716501ff666501ff706501ff666501ff6f6a03ff6e6a03ff6d030201ff6c6b6a69ff686701ff666501),
([w21,w5,w1,w3,w4,w0,w2],dL 0xa04d01804c00d02b04b04a,dS 0x1e2521131c0620040102,dH 0x6e6a06ff6b0807ff6a0806ff6b0703ff6a0603ff6d0803ff686708ff6a0806ff6c6708ff680803ff6b6502ff6a0602ff650802ff660302ff670802ff6b0703ff6a0603ff04ff6903ff6867050403ff66650201),
([w27,w5,w1,w3,w4,w0,w2],dL 0x5101901802b00d02105004f,dS 0x1e0d0725111a0521040301,dH 0x6f6a07ff6d6b07ff6e6d6a07ff6b0803ff6a0703ff6c0703ff686704ff6a0704ff680704ff670403ff6b6502ff6a0702ff660702ff660302ff670402ff6b0803ff6a070603ff0503ff6903ff68670403ff66650201),
([w5,w1,w19,w3,w4,w0,w2],dL 0x5701902901200d018053,dS 0x32190713061a210b090d0302012004,dH 0x736a02ff706b07ff6e6a02ff6c6b02ff726c6a02ff716c0602ff700702ff03ff060502ff6f02ff6b666503ff6e6a0402ff6d650403ff6c660402ff66040302ff6b6701ff6a0201ff696701ff686701ff686701ff67666501),
([w5,w1,w3,w4,w0,w41,w2],dL 0x401c01901800505900101a03100d,dS 0xd051921091e1c031b01072e062004,dH 0xa0901ff6e6d02ff7302ff6f6908ff0801ff6e6d02ff0701ff7201ff71070201ff670701ff666501ff060201ff6d0201ff706501ff666501ff6f6a05ff05040301ff6e6d02ff6c6b6a69ff686701ff666501),
([w15,w5,w1,w3,w4,w0,w2],dL 0x6201900501400d00102b060013,dS 0x32261a21200d0409070501,dH 0x6f6a08ff686708ff6d6a6708ff680903ff6e0803ff670803ff6b696805ff6d6a0806ff6c080605ff6b0603ff686502ff6a0802ff670802ff650302ff690502ff680903ff05ff670803ff6603ff07060503ff6504030201),
([w28,w5,w1,w3,w4,w0,w2],dL 0x1800d021068067,dS 0x70a1e260521091c030d0604200201,dH 0x716c05ff73726dff716c05ff0503ff706f0503ff0503ff686704ff6c0504ff6e6704ff050403ff6d6502ff6c0502ff6b6502ff050302ff680402ff0503ff6a05ff0503ff6903ff68670403ff66650201),
([w5,w1,w11,w3,w4,w0,w2],dL 0x2402901802203700d02b069004,dS 0x1e111a1c070d21200a0104,dH 0x6f0701ff6e6701ff6d6a07ff0301ff6c0703ff6b03ff04ff6c0703ff6b090803ff01ff680601ff6a650706ff696506ff680603ff06050403ff67660201ff0201ff0201ff0201ff0201ff66650201),
([w5,w1,w11,w4,w0,w2],dL 0x1802202b06900406c,dS 0x19111a091c07060d04210b050a01,dH 0x720602ff716602ff706d6b06ff6f02ff6e6c670604ff6d6c6704ff690502ff6b6905ff6a6905ff68670504ff66650302ff0302ff0302ff0302ff65030201),
([w7,w5,w1,w3,w4,w0,w2],dL 0x2201802402900d00402107006f,dS 0x131a0721090d080401,dH 0x6d6904ff6d6904ff6c6b6808ff0403ff6803ff6703ff690504ff0905ff6a6605ff660503ff69650402ff0402ff0402ff0402ff0402ff08ff680803ff67070603ff04ff660503ff6504030201),
([w7,w5,w1,w4,w0,w2],dL 0x2203900d02100407006f,dS 0x131a0721090a0d08060b040501,dH 0x716d03ff716d03ff706f6b6aff6e0703ff6b670706ff6e670605ff6d650302ff0302ff0302ff0302ff6c03ff6b696604ff6a696604ff6867660504ff65030201),
([w5,w1,w3,w20,w4,w0,w2],dL 0x7c01802101500a019078,dS 0x3227110a1c1b210b05090d0302012004,dH 0x746a02ff6f6b02ff736f6a02ff720702ff03ff06ff716c6b06ff706a02ff6f6c0602ff060502ff6b666503ff706a0402ff6f6e0402ff6e040302ff6d6c6665ff6b6701ff6a0201ff696701ff696701ff686701ff67666501),
([w5,w1,w3,w4,w0,w42,w2],dL 0x401f01901800507e00101d03100a,dS 0xd07270621091e1a3908011802052004,dH 0xa0901ff6e6d02ff7402ff0801ff7301ff720201ff6f6707ff0701ff670702ff716b0701ff666501ff060201ff6d0201ff706501ff666501ff6f6805ff05040301ff6e6d02ff6c6b01ff6a696867ff666501),
([w16,w5,w1,w3,w4,w0,w2],dL 0x7601800501700a001024083016,dS 0x32281c21200d030409070501,dH 0x706b08ff680903ff6f0803ff686608ff6e6b6608ff660803ff6c696805ff6e6b0806ff6d0603ff6c080605ff686502ff6b0802ff6a0302ff650802ff690502ff680903ff05ff6703ff660803ff07060503ff6504030201),
([w29,w5,w1,w3,w4,w0,w2],dL 0x1900a029088087,dS 0x2807050a1e20091a0d0804210103,dH 0x6e6b05ff0503ff72710503ff706f6cff6e6b05ff0503ff686704ff6b0504ff050403ff6d6704ff6c6502ff6b0502ff050302ff666502ff680402ff0503ff6a05ff6903ff0503ff68670403ff66650201),
([w5,w1,w3,w12,w4,w0,w2],dL 0x2b02101902203b00a024089004,dS 0x1e1a131c0d21200b050a0104,dH 0x700701ff0301ff6f0703ff04ff6f0703ff01ff6e6701ff6d6c07ff6803ff68090803ff6a0601ff6c650706ff6b0603ff06050403ff6a696865ff67660201ff0201ff0201ff0201ff0201ff66650201),
([w5,w1,w3,w12,w0,w2],dL 0x1902402203b08900408c,dS 0x1e091a131c05080d1b20040a01,dH 0x710702ff7002ff6f6b690706ff6e6602ff6d6c6a07ff6c6b6906ff680502ff6a6705ff696705ff68670504ff66650302ff0302ff0302ff0302ff65030201),
([w8,w5,w1,w3,w4,w0,w2],dL 0x2201902b02100a00402909008f,dS 0x111c0520090d060401,dH 0x6d6904ff0403ff6803ff6d6904ff6c6b6808ff6703ff690504ff0905ff660503ff6a6605ff69650402ff0402ff0402ff0402ff0402ff08ff680803ff04ff67070603ff660503ff6504030201),
([w8,w5,w1,w3,w0,w2],dL 0x2203d00a02900409008f,dS 0x111c0520090a0d06081b040701,dH 0x716d03ff716d03ff706f6b6aff6e0703ff6b670706ff6e670605ff6d650302ff0302ff0302ff0302ff6c03ff6b696604ff6a696604ff6867660504ff65030201),
([w5,w1,w3,w4,w30,w0,w2],dL 0x2901902101802203e093004,dS 0x3206081e211b07200b05090104,dH 0x6e0501ff05ff01ff670701ff716e6b05ff6f6b0807ff670501ff71706e68ff70680605ff706f6b68ff6a670401ff6e6504ff6a650403ff6d6c6b65ff6a696865ff67660201ff0201ff0201ff0201ff0201ff66650201),
([w112,w5,w1,w3,w4,w0,w2],dL 0x19018022004031095094,dS 0x13111e140b0a09070501,dH 0x6c0403ff6d0704ff670703ff6e0604ff660603ff660706ff6d6905ff6c0503ff6b0705ff6a0605ff69650402ff0402ff0402ff0402ff0402ff680403ff04ff670703ff660603ff0503ff6504030201)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p9_C7x0 : levelOK p9_T p9_K p9_P 6 (p9_D6.map Prod.fst) ((p9_D7.drop (0*64)).take 64) = true := by decide +kernel
theorem p9_I7 : LevelN p9_R p9_T 7 p9_D7 := levelStep p9_B p9_W p9_Q p9_I6 (chunks 64 p9_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p9_C7x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p9_D8 : List StD := [
([w5,w1,w3,w4,w0,w2],dL 0x22004005002001,dS 0x1e1c06080a1a211b200b090d03020104,dH 0x74706a04ff706a04ff716f6d69ff706a04ff73726b69ff72716d6bff706c65050403ff6f696503ff6e6d6503ff6c6b6503ff6a6602ff696602ff686602ff676602ff66650201)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p9_C8x0 : levelOK p9_T p9_K p9_P 7 (p9_D7.map Prod.fst) ((p9_D8.drop (0*64)).take 64) = true := by decide +kernel
theorem p9_I8 : LevelN p9_R p9_T 8 p9_D8 := levelStep p9_B p9_W p9_Q p9_I7 (chunks 64 p9_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p9_C8x0
  ))
theorem p9_L : LowN p9_R p9_T 9 := lowSearch p9_B p9_I8 (by decide +kernel)
def ptopT : Nat := 0xffffffa0ff000000c0c0808000000000
def ptopR : List Nat := [0, 1, 2, 3, 4, 5, 6]
def ptopE : List (Nat × Nat × Nat) := [(0,38,39),(1,37,39),(2,35,39),(3,80,88),(4,38,54),(5,7,39),(6,24,88)]
theorem ptopB : baseOK ptopT ptopR ptopE = true := by decide +kernel
theorem ptopS0 : SliceN ptopR ptopT (0x55555555555555555555555555555555,8,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=0) ptopB p2_B p2_L (by decide +kernel)
theorem ptopS1 : SliceN ptopR ptopT (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,9,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=1) ptopB p9_B p9_L (by decide +kernel)
def ptopZ : List SliceD := [(0x55555555555555555555555555555555,8,[1, 2, 3, 4, 5, 6]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,9,[1, 2, 3, 4, 5, 6])]
theorem ptopY : ∀ s ∈ ptopZ, SliceN ptopR ptopT s := by
  unfold ptopZ
  simp only [List.forall_mem_cons]
  exact ⟨ptopS0,ptopS1,by simp⟩
noncomputable def ptopC : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2]
def ptopP : List (Nat × Nat) := [(38,39),(100,101)]
noncomputable def ptopK : List CutV := ptopC.map (mkCut ptopZ)
theorem ptopW : ∀ c ∈ ptopK, CutP ptopR ptopT c := cutsGood ptopY (by decide +kernel)
theorem ptopQ : ptopP.all (sepOK ptopT) = true := by decide +kernel
def ptopD8 : List StD := []
theorem ptopI8 : LevelN ptopR ptopT 8 ptopD8 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def ptopD9 : List StD := [
([w5,w1,w3,w4,w0,w2,w113],dL 0x2001,dS 0x201,dH 0x2ff02ff02ff02ff02ff02ff02ff02ff02ff02ff02ff02ff02ff02ff02ff02ff02ff02ff02ff650201ff666501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC9x0 : levelOK ptopT ptopK ptopP 8 (ptopD8.map Prod.fst) ((ptopD9.drop (0*64)).take 64) = true := by decide +kernel
theorem ptopI9 : LevelN ptopR ptopT 9 ptopD9 := levelStep ptopB ptopW ptopQ ptopI8 (chunks 64 ptopD9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact ptopC9x0
  ))
theorem ptopL : LowN ptopR ptopT 10 := lowSearch ptopB ptopI9 (by decide +kernel)

def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W ptopT
theorem graph_proper : proper graph := (baseOK_ok ptopB).prop
def sample (r : Row) (i : Fin 7) : Bool := bit r (theInputs.getD i.val zero)
theorem inList : List.ofFn (fun i : Fin 7 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←inList,List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem inTable : ∀ r : Row, bit r graph = target (sample r) := by decide +kernel
theorem inEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl
theorem physicalSigned (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok ptopB
  have goalEq : (execute C.gates theInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (inEval C legal C.output r).trans ((computes (sample r)).trans (inTable r).symm)
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W ptopT) = false
    have := b.plain
    unfold plainWord at this
    simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r,s,hd,iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes : Impossible true graph 9 theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := ptopL q bank built hit
  omega
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 10 ≤ t := by
  intro t h
  obtain ⟨C,legal,hs,correct⟩ := h
  obtain ⟨k,hk,run⟩ := physicalSigned C legal correct
  have hc : C.gates.countP (fun q => !isNot q) ≤ C.gates.length := List.countP_le_length
  have hs' : C.gates.length ≤ t := hs
  by_contra hlt
  exact excludes k (by omega) run

end PEqualNP.Outside.V_meta_108086__k10_aux

theorem PEqualNP.Outside.V_meta_108086__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282359393953539612330433514422927360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282359393953539612330433514422927360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_108086__k10_aux.upper, PEqualNP.Outside.V_meta_108086__k10_aux.lower⟩
