import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95580__k12_aux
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

def mk128 (hi lo : Nat) : Nat := hi * 2^64 + lo
def dup64 (x : Nat) : Nat := mk128 x x
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := mk128 0xffffffffffffffff 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => dup64 0xaaaaaaaaaaaaaaaa
  | 1 => dup64 0xcccccccccccccccc
  | 2 => dup64 0xf0f0f0f0f0f0f0f0
  | 3 => dup64 0xff00ff00ff00ff00
  | 4 => dup64 0xffff0000ffff0000
  | 5 => dup64 0xffffffff00000000
  | _ => mk128 0xffffffffffffffff 0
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
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R

def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))

abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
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
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))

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
  Nat.beq m 0 || Nat.beq m d ||
    bif u then
      let dm := Nat.xor d m
      P.any (fun x => Nat.beq x m || Nat.beq x dm)
    else P.any (Nat.beq m)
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
    rw [cost,if_pos c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  unfold av at h
  simp only [Bool.or_eq_true] at h
  rw [←rf_land dom v]
  rcases h with (h | h) | h
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]
    exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
    exact Or.inr (Or.inl ⟨true,rfl⟩)
  · cases u
    · rw [Bool.cond_false] at h
      obtain ⟨x, hx, he⟩ := List.any_eq_true.mp h
      rw [Nat.eq_of_beq_eq_true he]
      exact hP x hx
    · rw [Bool.cond_true] at h
      obtain ⟨x, hx, he⟩ := List.any_eq_true.mp h
      simp only [Bool.or_eq_true] at he
      rcases he with he | he
      · rw [←Nat.eq_of_beq_eq_true he]
        exact hP x hx
      · have e := hP x hx
        rw [Nat.eq_of_beq_eq_true he, rf_xor dom] at e
        have e' := avail_inv rfl e
        rwa [inv_inv'] at e'
theorem rf_nb (f : Row → Row) (o a b : Nat) : RF f (nb o a b) = comb o (RF f a) (RF f b) := by
  unfold RF
  rw [W_nb,obs_bin,restrict_comb]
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
        rw [cond_true] at hv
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
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  rest.all (av u c.1 c.2.2.2) && keepB u c.1 c.2.2.2 ka a && keepB u c.1 c.2.2.2 kb b &&
  (bif av u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b))))
  else av u c.1 c.2.2.2 a && av u c.1 c.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b)))))
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)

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

def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p

theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
    cases hz : av u c.1 c.2.2.2 (nb o a b)
    · rw [hz,cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at h4
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP h4.1.1) (av_ok dom hP h4.1.2)
      refine ⟨_,next,n1,n2,n3,?_⟩
      have := h4.2
      exact this
    · rw [hz,cond_true,Nat.blt_eq] at h4
      exact ⟨_,bank,hr,hP,av_ok dom hP hz,h4⟩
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
  omega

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
    simp only [same,cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,cond_true,beq_iff_eq] using hx

def posOK (T : Nat) (pm : Nat × Nat) : Bool :=
  Nat.blt pm.1 128 && T.testBit pm.1 && Nat.beq pm.2 (Nat.shiftLeft 1 pm.1)
theorem testBit_land_shl1 (w p : Nat) : Nat.beq (Nat.land w (Nat.shiftLeft 1 p)) 0 = !(w.testBit p) := by
  have hsh : ∀ k, (Nat.shiftLeft 1 p).testBit k = decide (k = p) := by
    intro k
    have hs : (Nat.shiftLeft 1 p).testBit k = (decide (p ≤ k) && (1 : Nat).testBit (k - p)) := Nat.testBit_shiftLeft ..
    rw [hs]
    by_cases h : p ≤ k
    · simp only [h, decide_true, Bool.true_and]
      cases hk : k - p with
      | zero => simp [show k = p by omega]
      | succ m =>
        have hne : k ≠ p := by omega
        simp only [hne, decide_false]
        have : (1 : Nat) < 2 ^ (m + 1) := by
          have : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2
          omega
        exact Nat.testBit_lt_two_pow this
    · have hne : k ≠ p := by omega
      simp [h, hne]
  cases hw : w.testBit p
  · suffices h0 : Nat.land w (Nat.shiftLeft 1 p) = 0 by rw [h0]; rfl
    apply Nat.eq_of_testBit_eq; intro k
    rw [tb_land, hsh, Nat.zero_testBit]
    by_cases hk : k = p
    · subst hk; simp [hw]
    · simp [hk]
  · suffices hne : Nat.land w (Nat.shiftLeft 1 p) ≠ 0 by
      cases he : Nat.beq (Nat.land w (Nat.shiftLeft 1 p)) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true he) hne
    intro h0
    have := congrArg (fun x => x.testBit p) h0
    simp [tb_land, hsh, hw] at this

def sepStep (u : Bool) (pm acc w : Nat) : Nat :=
  bif u then Nat.land acc (bif Nat.beq (Nat.land w pm) 0 then Nat.xor full w else w)
  else bif Nat.beq (Nat.land w pm) 0 then acc else Nat.land acc w
def sepFold (u : Bool) (pm acc : Nat) : List Nat → Nat
  | [] => acc
  | w :: ws => bif Nat.beq acc 0 then 0 else sepFold u pm (sepStep u pm acc w) ws
def sepMask (u : Bool) (T : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (pm : Nat) : Nat :=
  let m0 := sepStep u pm (Nat.xor full T) z
  let m1 := bif ka then sepStep u pm m0 a else m0
  let m2 := bif kb then sepStep u pm m1 b else m1
  sepFold u pm m2 rest
def sepAuto (u : Bool) (T : Nat) (posRows : List (Nat × Nat)) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : Bool :=
  posRows.any fun pm => !(Nat.beq (sepMask u T rest a b z ka kb pm.2) 0)
theorem full_testBit (n : Nat) : full.testBit n = decide (n < 128) := by
  by_cases h : n < 128
  · have : ∀ r : Fin 128, full.testBit r.val = true := by decide +kernel
    simp [h, this ⟨n, h⟩]
  · have hlt : full < 2 ^ 128 := by decide
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h)))
    simp [h, this]
theorem sepStep_bit {p acc w n : Nat} {ub : Bool} (hn : n < 128)
    (h : (sepStep ub (Nat.shiftLeft 1 p) acc w).testBit n = true) : acc.testBit n = true ∧ same ub (p, n) w = true := by
  unfold sepStep at h
  rw [testBit_land_shl1] at h
  cases ub
  · simp only [Bool.cond_false] at h
    cases hw : w.testBit p
    · rw [hw, Bool.not_false, Bool.cond_true] at h
      exact ⟨h, by simp [same, hw]⟩
    · rw [hw, Bool.not_true, Bool.cond_false, tb_land, Bool.and_eq_true] at h
      exact ⟨h.1, by simp [same, h.2]⟩
  · simp only [Bool.cond_true, tb_land, Bool.and_eq_true] at h
    refine ⟨h.1, ?_⟩
    cases hw : w.testBit p
    · rw [hw, Bool.not_false, Bool.cond_true, tb_xor, full_testBit, decide_eq_true hn, Bool.true_xor, Bool.not_eq_true'] at h
      simp [same, hw, h.2]
    · rw [hw, Bool.not_true, Bool.cond_false] at h
      simp [same, hw, h.2]
theorem sepStep_le {ub : Bool} {pm acc w : Nat} (ha : acc < 2 ^ 128) : sepStep ub pm acc w < 2 ^ 128 := by
  unfold sepStep
  cases ub
  · cases Nat.beq (Nat.land w pm) 0
    · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
    · exact ha
  · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
theorem sepFold_lt {ub : Bool} {pm : Nat} (l : List Nat) (acc : Nat) (ha : acc < 2 ^ 128) :
    sepFold ub pm acc l < 2 ^ 128 := by
  induction l generalizing acc with
  | nil => exact ha
  | cons w l ih =>
    unfold sepFold
    cases Nat.beq acc 0
    · exact ih _ (sepStep_le ha)
    · exact Nat.two_pow_pos 128
theorem sepFold_bit {ub : Bool} {p n : Nat} (hn : n < 128) (l : List Nat) (acc : Nat)
    (h : (sepFold ub (Nat.shiftLeft 1 p) acc l).testBit n = true) :
    acc.testBit n = true ∧ l.all (same ub (p, n)) = true := by
  induction l generalizing acc with
  | nil => exact ⟨h, rfl⟩
  | cons w l ih =>
    unfold sepFold at h
    cases hz : Nat.beq acc 0
    · rw [hz, Bool.cond_false] at h
      obtain ⟨h1, h2⟩ := ih _ h
      obtain ⟨ha, hw⟩ := sepStep_bit hn h1
      exact ⟨ha, by simp [hw, h2]⟩
    · rw [hz, Bool.cond_true, Nat.zero_testBit] at h
      exact Bool.noConfusion h
theorem sepAuto_sound {u T posRows k rest a b o ka kb} (hTlt : T < 2 ^ 128)
    (hpos : posRows.all (posOK T) = true)
    (h : sepAuto u T posRows rest a b (nb o a b) ka kb = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨⟨p, pm⟩, hp, hne⟩ := List.any_eq_true.mp h
  have hp' := List.all_eq_true.mp hpos (p, pm) hp
  simp only [posOK, Bool.and_eq_true, Nat.blt_eq] at hp'
  obtain ⟨⟨hp1, hp2⟩, hpm⟩ := hp'
  have hpm_eq : pm = Nat.shiftLeft 1 p := Nat.eq_of_beq_eq_true hpm
  subst hpm_eq
  have hnz : sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p) ≠ 0 := by
    intro hz; rw [hz, Nat.beq_refl] at hne; exact Bool.noConfusion hne
  have hex : ∃ n, (sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p)).testBit n = true := by
    by_contra hnone
    apply hnz
    apply Nat.eq_of_testBit_eq; intro n
    rw [Nat.zero_testBit]
    cases hb : (sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p)).testBit n
    · rfl
    · exact False.elim (hnone ⟨n, hb⟩)
  obtain ⟨n, hn_bit⟩ := hex
  have hlt_m : sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p) < 2 ^ 128 := by
    unfold sepMask
    have h0 : Nat.xor full T < 2 ^ 128 := Nat.xor_lt_two_pow (by decide) hTlt
    let m0 := sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)
    have h1 : m0 < 2 ^ 128 := sepStep_le h0
    let m1 := bif ka then sepStep u (Nat.shiftLeft 1 p) m0 a else m0
    have h2 : m1 < 2 ^ 128 := by cases ka <;> [exact h1; exact sepStep_le h1]
    let m2 := bif kb then sepStep u (Nat.shiftLeft 1 p) m1 b else m1
    have h3 : m2 < 2 ^ 128 := by cases kb <;> [exact h2; exact sepStep_le h2]
    exact sepFold_lt rest m2 h3
  have hn64 : n < 128 := by
    by_contra hge
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
    rw [this] at hn_bit; exact Bool.noConfusion hn_bit
  unfold sepMask at hn_bit
  obtain ⟨hm2, hrest⟩ := sepFold_bit hn64 rest _ hn_bit
  have ⟨hm1, hb_ok⟩ : (bif ka then sepStep u (Nat.shiftLeft 1 p) (sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)) a else sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)).testBit n = true ∧ (!kb || same u (p, n) b) = true := by
    cases kb
    · exact ⟨hm2, by simp⟩
    · obtain ⟨h1, h2⟩ := sepStep_bit hn64 hm2; exact ⟨h1, by simp [h2]⟩
  have ⟨hm0, ha_ok⟩ : (sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)).testBit n = true ∧ (!ka || same u (p, n) a) = true := by
    cases ka
    · exact ⟨hm1, by simp⟩
    · obtain ⟨h1, h2⟩ := sepStep_bit hn64 hm1; exact ⟨h1, by simp [h2]⟩
  obtain ⟨hxt, hz_ok⟩ := sepStep_bit hn64 hm0
  rw [tb_xor, full_testBit, decide_eq_true hn64, Bool.true_xor, Bool.not_eq_true'] at hxt
  have hsepOK : sepOK T (p, n) = true := by simp [sepOK, Nat.blt_eq, hp1, hn64, hp2, hxt]
  have hsepEv : sepEval u rest a b (nb o a b) ka kb (p, n) = true := by
    simp [sepEval, hz_ok, ha_ok, hb_ok, hrest]
  exact sep_sound hsepOK hsepEv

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
      · rw [if_pos h] at e2 ⊢
        exact e2
      · rw [if_neg h] at e1 ⊢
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
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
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
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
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
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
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
  · rw [hc,cond_false] at h3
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
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3

def hiM : Nat → Nat
  | 0 => dup64 0x2222222222222222
  | 1 => dup64 0x0c0c0c0c0c0c0c0c
  | 2 => dup64 0x00f000f000f000f0
  | 3 => dup64 0x0000ff000000ff00
  | 4 => dup64 0x00000000ffff0000
  | _ => mk128 0 0xffffffff00000000
def loM : Nat → Nat
  | 0 => dup64 0x4444444444444444
  | 1 => dup64 0x3030303030303030
  | 2 => dup64 0x0f000f000f000f00
  | 3 => dup64 0x00ff000000ff0000
  | 4 => dup64 0x0000ffff00000000
  | _ => mk128 0x00000000ffffffff 0
def keM : Nat → Nat
  | 0 => dup64 0x9999999999999999
  | 1 => dup64 0xc3c3c3c3c3c3c3c3
  | 2 => dup64 0xf00ff00ff00ff00f
  | 3 => dup64 0xff0000ffff0000ff
  | 4 => dup64 0xffff00000000ffff
  | _ => mk128 0xffffffff00000000 0x00000000ffffffff
def shM : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | _ => 32
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.shiftLeft (Nat.land v (hiM i)) (shM i))) (Nat.shiftRight (Nat.land v (loM i)) (shM i))
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 128 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 128 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 6) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts
  decide +kernel
theorem swap_ok (i : Nat) (hi : i < 6) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext
  intro r
  rw [bit_W,bit_rename,bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : (Nat.shiftLeft (Nat.land v (hiM i)) (shM i)).testBit r.val = (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      exact Nat.testBit_shiftLeft ..
    have s2 : (Nat.shiftRight (Nat.land v (loM i)) (shM i)).testBit r.val = (Nat.land v (loM i)).testBit (shM i + r.val) := by
      exact Nat.testBit_shiftRight ..
    unfold swapN
    rw [tb_lor,tb_lor,s1,s2,tb_land,tb_land,tb_land]
  rw [e]
  rcases (swap_facts ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val = r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
  · change (sig i r).val = r.val - shM i at h3
    rw [h3]
    simp only [] at h1 h2 h4 h5
    rw [h1,h4,h5,decide_eq_true h2]
    simp
  · change (sig i r).val = shM i + r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
def sigN : List Nat → Row → Row
  | [], r => r
  | i::l, r => sig i (sigN l r)
theorem rename_comp (f g : Row → Row) (a : Sig) : rename f (rename g a) = rename (fun r => g (f r)) a := by
  apply bit_ext; intro r; rw [bit_rename, bit_rename, bit_rename]
theorem permN_ok (l : List Nat) (hl : l.all (fun i => Nat.blt i 6) = true) :
    (∀ v, W (permN l v) = rename (sigN l) (W v)) ∧ Function.Surjective (sigN l) := by
  induction l with
  | nil =>
    refine ⟨fun v => ?_, fun r => ⟨r, rfl⟩⟩
    apply bit_ext; intro r; rw [bit_rename]; rfl
  | cons i l ih =>
    simp only [List.all_cons, Bool.and_eq_true, Nat.blt_eq] at hl
    obtain ⟨ihW, ihS⟩ := ih hl.2
    have hsi : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hl.1⟩ r).2⟩
    refine ⟨fun v => ?_, fun r => by obtain ⟨r1, hr1⟩ := hsi r; obtain ⟨r2, hr2⟩ := ihS r1; exact ⟨r2, by simp [sigN, hr2, hr1]⟩⟩
    change W (permN l (swapN i v)) = rename (sigN (i::l)) (W v)
    rw [ihW (swapN i v), swap_ok i hl.1 v, rename_comp]
    rfl
def symOK (T : Nat) (l : List Nat) : Bool := (l.all fun i => Nat.blt i 6) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true] at hT
  obtain ⟨hW, onto⟩ := permN_ok l hT.1
  intro k' hk run
  have r2 := live_rename run (sigN l) onto
  rw [←hW T, Nat.eq_of_beq_eq_true hT.2] at r2
  apply h k' hk
  have : ((s.map (permN l)).map W).toFinset = (s.map W).toFinset.image (rename (sigN l)) := by
    ext v
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, hW]
  rw [this]
  exact r2

abbrev StD := List Nat × List (List Nat)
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
def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | m + 1, i => f i && span f m (i + 1)
theorem span_ok {f : Nat → Bool} : ∀ {m lo : Nat}, span f m lo = true → ∀ i, lo ≤ i → i < lo + m → f i = true
  | 0, _, _, _, h1, h2 => by omega
  | m + 1, lo, h, i, h1, h2 => by
    simp only [span, Bool.and_eq_true] at h
    by_cases he : i = lo
    · subst he; exact h.1
    · exact span_ok h.2 i (by omega) (by omega)
abbrev sp (f : Nat → Bool) (m lo : Nat) : Prop := ∀ j, lo ≤ j → j < lo + m → f j = true
theorem range_split {P : Nat → Prop} {a b c : Nat}
    (h1 : ∀ i, a ≤ i → i < b → P i) (h2 : ∀ i, b ≤ i → i < c → P i) :
    ∀ i, a ≤ i → i < c → P i := fun i ha hc =>
  if h : i < b then h1 i ha h else h2 i (by omega) hc

def mkCutF (u : Bool) (zAt : Nat → SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := zAt c.1
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2) c.2)

structure FTabs where
  nCuts : Nat
  cutAt : Nat → CutV
  posRows : List (Nat × Nat)
  nKws : Nat
  kwAt : Nat → KwD
  nPerms : Nat
  permAt : Nat → List Nat

def sortN (l : List Nat) : List Nat := l.foldr ins []
theorem mem_sortN {v : Nat} {l : List Nat} : v ∈ sortN l ↔ v ∈ l := by
  induction l with
  | nil => simp [sortN]
  | cons x xs ih =>
    change v ∈ ins x (sortN xs) ↔ _
    rw [mem_ins,ih]
    simp

inductive BTree (α : Type) where
  | l (vs : List α)
  | n (a b : BTree α)
abbrev TL {α : Type} (vs : List α) : BTree α := BTree.l vs
abbrev TN {α : Type} (a b : BTree α) : BTree α := BTree.n a b
def BTree.go {α : Type} : BTree α → Nat → List α
  | .l vs, _ => vs
  | .n a b, k => bif Nat.beq (k % 2) 0 then a.go (k / 2) else b.go (k / 2)
def BTree.get {α : Type} (d : α) (t : BTree α) (i : Nat) : α :=
  (t.go (i / 8)).getD (i % 8) d

def hintOK (u : Bool) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 2000 then
    Nat.blt i t.nCuts && cutEval u k rest a b z ka kb (t.cutAt i)
  else bif Nat.blt i 5000 then
    let j := i - 2000
    let kd := kidN rest a b z ka kb
    !u && Nat.blt j t.nKws && Nat.beq kd.length (k+1) && kwList kd (t.kwAt j)
  else
    let code := i - 5000
    let pi := code % t.nPerms
    let nj := code / t.nPerms
    Nat.blt pi t.nPerms && Nat.blt nj nextN &&
      let pl := t.permAt pi
      let kd := kidN rest a b z ka kb
      beqL (bif pl.isEmpty then kd else sortN (kd.map (permN pl))) (nextAt nj)

def unpackW (swAt : Nat → Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | n + 1, x, acc =>
    let v := x % 4096
    bif Nat.beq v 0 then acc else swAt (v - 1) :: unpackW swAt n (x / 4096) acc
def getW (swAt : Nat → Nat) (p : Nat × Nat) : List Nat :=
  unpackW swAt 5 p.1 (unpackW swAt 5 p.2 [])
def unpackSh1 : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x =>
    let v := x % 4096
    bif Nat.beq v 0 then [] else (v - 1) :: unpackSh1 n (x / 4096)
def takeSh : List Nat → List Nat × List Nat
  | [] => ([], [])
  | w :: ws =>
    let h := unpackSh1 5 w
    bif w.testBit 60 then
      let r := takeSh ws
      (h ++ r.1, r.2)
    else (h, ws)
def unpackSp : List Nat → List (Nat × Nat × Nat)
  | [] => []
  | w :: ws =>
    let v0 := w % 1073741824
    let v1 := (w / 1073741824) % 1073741824
    let h0 := v0 / 2048
    let h1 := v1 / 2048
    let rest := unpackSp ws
    let r1 := bif Nat.beq h1 0 then rest else (v1 % 64, (v1 / 64) % 32, h1 - 1) :: rest
    bif Nat.beq h0 0 then r1 else (v0 % 64, (v0 / 64) % 32, h0 - 1) :: r1
def splitIdx (idx : Nat) : List (Nat × Nat × Nat) → List (Nat × Nat) × List (Nat × Nat × Nat)
  | [] => ([], [])
  | (p, cid, h) :: xs =>
    bif Nat.beq p idx then
      let r := splitIdx idx xs
      ((cid, h) :: r.1, r.2)
    else ([], (p, cid, h) :: xs)
def allPairsIdx (f : Nat × Nat × List Nat → List (Nat × Nat) → Bool) :
    Nat → List (Nat × Nat × List Nat) → List (Nat × Nat × Nat) → Bool
  | _, [], _ => true
  | idx, p :: ps, sp =>
    let r := splitIdx idx sp
    f p r.1 && allPairsIdx f (idx + 1) ps r.2
theorem allPairsIdx_ok {f idx ps sp} (h : allPairsIdx f idx ps sp = true) :
    ∀ p ∈ ps, ∃ hs, f p hs = true := by
  induction ps generalizing idx sp with
  | nil => intro p hp; cases hp
  | cons q ps ih =>
    intro p hp
    simp only [allPairsIdx, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_, h.1⟩
    · exact ih h.2 p hp

def keepsIdx : List (Bool × Bool × Nat) := [(true,true,0),(true,false,1),(false,true,2),(false,false,3)]
def kidOK (u : Bool) (T : Nat) (k rlen : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (shCuts : List CutV) (rest : List Nat) (hints : List (Nat × Nat)) (a b z oBase : Nat) (kk : Bool × Bool × Nat) : Bool :=
  Nat.blt k (Nat.add rlen (Nat.add (bl kk.1) (bl kk.2.1))) ||
  hints.any (fun ch => (Nat.beq ch.1 0 || Nat.beq ch.1 (Nat.add oBase kk.2.2)) &&
    hintOK u k nextN nextAt t rest a b z kk.1 kk.2.1 ch.2) ||
  shCuts.any (cutEval u k rest a b z kk.1 kk.2.1) ||
  sepAuto u T t.posRows rest a b z kk.1 kk.2.1

def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (T : Nat) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (shCuts : List CutV) (s : List Nat) (p : Nat × Nat × List Nat) (hints : List (Nat × Nat)) : Bool :=
  let rlen := p.2.2.length
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let oBase := Nat.add (Nat.mul o 4) 1
      keepsIdx.all (kidOK u T k rlen nextN nextAt t shCuts p.2.2 hints p.1 p.2.1 z oBase)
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

def stOKF (u : Bool) (T : Nat) (t : FTabs) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat)
    (s : List Nat) (hs : List Nat) : Bool :=
  let sh := takeSh hs
  let shCuts := (sh.1.filter (fun i => Nat.blt i t.nCuts)).map t.cutAt
  asc s && !(mem1 T s) && allPairsIdx (pairOK u T k nextN nextAt t shCuts s) 0 (pairs s) (unpackSp sh.2)

abbrev FTabsP (u : Bool) (R : List Nat) (T : Nat) (t : FTabs) : Prop :=
  (∀ i < t.nCuts, CutP u R T (t.cutAt i)) ∧
  t.posRows.all (posOK T) = true ∧
  (∀ i < t.nKws, kwOK T (t.kwAt i) = true) ∧
  (∀ i < t.nPerms, symOK T (t.permAt i) = true)
theorem FTabsP.c {u R T t} (h : FTabsP u R T t) : ∀ i < t.nCuts, CutP u R T (t.cutAt i) := h.1
theorem FTabsP.s {u R T t} (h : FTabsP u R T t) : t.posRows.all (posOK T) = true := h.2.1
theorem FTabsP.k {u R T t} (h : FTabsP u R T t) : ∀ i < t.nKws, kwOK T (t.kwAt i) = true := h.2.2.1
theorem FTabsP.p {u R T t} (h : FTabsP u R T t) : ∀ i < t.nPerms, symOK T (t.permAt i) = true := h.2.2.2

def LevelNF (u : Bool) (T k n : Nat) (stAt : Nat → List Nat) : Prop :=
  ∀ j < n, Impossible u (W T) k ((stAt j).map W).toFinset

theorem cutsGoodF {u R T nZ nC} {zAt : Nat → SliceD} {cAt : Nat → Nat × List (Nat × Nat × Nat)}
    (hZ : ∀ i < nZ, SliceN u R T (zAt i))
    (hC : span (fun i => Nat.blt (cAt i).1 nZ) nC 0 = true) :
    ∀ i < nC, CutP u R T (mkCutF u zAt (cAt i)) := by
  intro i hi
  have hlt : (cAt i).1 < nZ := by simpa only [Nat.blt_eq] using span_ok hC i (Nat.zero_le i) (by omega)
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ (cAt i).1 hlt
  have ps : PS u f (roots.map observe) (initPool (zAt (cAt i).1).1 (zAt (cAt i).1).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok (cAt i).2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCutF] using b1

theorem stStepF {u R T E t k nextN nextAt s hs} (hB : baseOK T R E = true) (ht : FTabsP u R T t)
    (hn : LevelNF u T k nextN nextAt)
    (h : stOKF u T t k nextN nextAt s hs = true) : Impossible u (W T) (k+1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOKF,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ s.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x s = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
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
  obtain ⟨x,hx⟩ := allPairsIdx_ok hz p hp

  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ s ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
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
    have hki : ∃ ki, (ja, jb, ki) ∈ keepsIdx := by
      cases ja <;> cases jb
      · exact ⟨3, by simp [keepsIdx]⟩
      · exact ⟨2, by simp [keepsIdx]⟩
      · exact ⟨1, by simp [keepsIdx]⟩
      · exact ⟨0, by simp [keepsIdx]⟩
    obtain ⟨ki, hkim⟩ := hki
    have hk := List.all_eq_true.mp hf (ja, jb, ki) hkim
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
    rcases hk with ((hk | hk) | hk) | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) := hk
      omega
    · obtain ⟨ch,_,hch⟩ := List.any_eq_true.mp hk
      have hi := (Bool.and_eq_true _ _ |>.mp hch).2
      let i := ch.2
      change hintOK u k nextN nextAt t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb i = true at hi
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ s := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h1 : Nat.blt i 2000
      · rw [h1,Bool.cond_false] at hi
        cases h2 : Nat.blt i 5000
        · rw [h2,Bool.cond_false] at hi
          simp only [Bool.and_eq_true, Nat.blt_eq] at hi
          obtain ⟨⟨hpi, hnj⟩, he⟩ := hi
          rw [←kid_fin]
          cases hpl : (t.permAt ((i - 5000) % t.nPerms)).isEmpty
          · rw [hpl, Bool.cond_false] at he
            apply perm_sound (t.permAt ((i - 5000) % t.nPerms)) (ht.p _ hpi)
            have : (((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map (permN (t.permAt ((i - 5000) % t.nPerms)))).map W).toFinset = ((nextAt ((i - 5000) / t.nPerms)).map W).toFinset := by
              rw [←beqL_ok he]
              ext v
              simp only [List.mem_toFinset,List.mem_map,mem_sortN]
            rw [this]
            exact hn _ hnj
          · rw [hpl, Bool.cond_true] at he
            rw [beqL_ok he]
            exact hn _ hnj
        · rw [h2,Bool.cond_true] at hi
          simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hi
          obtain ⟨⟨⟨hu, hlt_kw⟩, hlen⟩, hkw⟩ := hi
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
          exact kw_sound nd' sz sub (t.kwAt (i - 2000)) (ht.k _ hlt_kw) hkw
      · rw [h1,Bool.cond_true] at hi
        simp only [Bool.and_eq_true, Nat.blt_eq] at hi
        exact cut_sound (ht.c _ hi.1) (opk ho4) nk hi.2
    · obtain ⟨c, hc, hce⟩ := List.any_eq_true.mp hk
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      have hlt : i < t.nCuts := Nat.blt_eq.mp (List.mem_filter.mp hi).2
      exact cut_sound (ht.c i hlt) (opk ho4) nk hce
    · exact sepAuto_sound b.lt ht.s hk
  have rp : (((s.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (s.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((s.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (s.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (s.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r

theorem levelStepF {u R T E t k nextN nextAt curN} {curSt : Nat → List Nat} {curH : Nat → List Nat}
    (hB : baseOK T R E = true) (ht : FTabsP u R T t)
    (hI : LevelNF u T k nextN nextAt)
    (h : ∀ j, 0 ≤ j → j < curN → stOKF u T t k nextN nextAt (curSt j) (curH j) = true) :
    LevelNF u T (k+1) curN curSt :=
  fun j hj => stStepF hB ht hI (h j (Nat.zero_le j) hj)

theorem lowSearchF {u R T E K curN} {curSt : Nat → List Nat} (hB : baseOK T R E = true)
    (hI : LevelNF u T K curN curSt) (h0 : 0 < curN) (heq : beqL (curSt 0) (R.map xN) = true) :
    LowN u R T (K+1) := by
  apply lowOf hB
  have h := hI 0 h0
  rw [beqL_ok heq] at h
  simpa only [rootsW,List.map_map,Function.comp_def] using h

noncomputable def swT : BTree Nat := TN (TN (TN (TN (
  TL [dup64 0xaaaaaaaaaaaaaaaa,dup64 0xcccccccccccccccc,dup64 0xf0f0f0f0f0f0f0f0,dup64 0xff00ff00ff00ff00,dup64 0xffff0000ffff0000,dup64 0xaa00aa00aa00aa,dup64 0xffffffff00000000,dup64 0xf8f8f8f8f8f8f8f8]) (
  TL [dup64 0xffff0000cc000000,dup64 0xffffffffcc00cc00,dup64 0xffaaaaaaffaaaaaa,dup64 0xff00ff00cc00cc00,mk128 0xfcccfcccfcccfccc 0xf000f000f000f000,mk128 0xfcfcfcfccccccccc 0xf0f0f0f000000000,mk128 0xffccccccffcccccc 0xff000000ff000000,mk128 0xffffcccccccccccc 0xffff000000000000])) (TN (
  TL [dup64 0xf0f0f0f0a000a000,dup64 0xff000000ff000000,dup64 0xffaaffaaff00ff00,dup64 0xffff0000cccc0000,mk128 0xffffaaaaffaaaaaa 0xffff0000ff000000,dup64 0xcccc0000cccc0000,mk128 0xcccccccccccccccc 0,dup64 0xffffaaaaaaaaaaaa]) (
  TL [dup64 0xffccffccffccffcc,dup64 0xff00ff0000000000,mk128 0xff00ff00ff00ff00 0xaa00aa00aa00aa00,dup64 0xeaeaeaeaeaeaeaea,dup64 0xffffffffc0c0c0c0,dup64 0xeeaaeeaaeeaaeeaa,dup64 0xaa88aa88aa88aa88,dup64 0xf0c0f0c0f0c0f0c0]))) (TN (TN (
  TL [dup64 0x5050f0f05050f0f0,dup64 0xa0a0a0a0a0a0a0a0,dup64 0x5050505050505050,dup64 0xaaaa0000aaaa0000,dup64 0x5555000055550000,dup64 0xffffffffaa00aa00,mk128 0xffffffffffffffff 0,0xcccccccccccccccc]) (
  TL [mk128 0xffffffffffffffff 0xffff0000ff000000,dup64 0xf0f0a0a0a0a0a0a0,mk128 0xaaaaaaaaaaaaaaaa 0xaaaa000000000000,dup64 0xffffffff88888888,dup64 0xe0e0e0e0e0e0e0e0,dup64 0xee00ee00ee00ee00,dup64 0xeeee0000eeee0000,dup64 0xa000a000a000a000])) (TN (
  TL [dup64 0xffffffffa000a000,dup64 0xffffffffaa000000,mk128 0xaaaaaaaaaaaaaaaa 0,dup64 0xffff0000aa000000,dup64 0xf0a0f0a0f0a0f0a0,dup64 0xffaa0000ffaa0000,dup64 0xffaaffaa00000000,dup64 0xffffffffcccccccc]) (
  TL [dup64 0xfafafafaaaaaaaaa,mk128 0xffffffffffffffff 0xf0f0f0f000000000,dup64 0xffffffffff000000,mk128 0xffffffffffffffff 0xff000000ff000000,dup64 0xffaaffaaaaaaaaaa,mk128 0xaaaaaaaaaaaaaaaa 0xaa00aa00aa00aa00,mk128 0xaaaaaaaaaaaaaaaa 0xaaaaaaaa00000000,mk128 0xff00ff00ff00ff00 0xff00ff0000000000])))) (TN (TN (TN (
  TL [dup64 0xff88ff88ff88ff88,dup64 0xe0e0e0e0e0e0e0e,dup64 0xee00ee00ee00ee,dup64 0x8888888888888888,dup64 0xeeeeeeeeeeeeeeee,dup64 0x2222222222222222,dup64 0x4444444444444444,dup64 0x5f5f00005f5f0000]) (
  TL [mk128 0xaaaaaaaaaaaaaaaa 0xa000a000a000a000,mk128 0xaaaaaaaaaaaaaaaa 0xa0a0a0a000000000,dup64 0xf0f0f0f000000000,dup64 0xf0a0a0a0f0a0a0a0,mk128 0xaaaaaaaaaaaaaaaa 0xaa000000aa000000,mk128 0xffffffffffffffff 0xffff000000000000,dup64 0xf0a0f0a0a0a0a0a0,mk128 0xffffffffffffffff 0xf0f0f0f0f000f000])) (TN (
  TL [mk128 0xfcfcfcfcfcccfccc 0xf0f0f0f0f000f000,dup64 0xaaaaaaaaaa00aa00,dup64 0xfcfcfcfccccccccc,dup64 0xf0f0f0f0f000f000,dup64 0xffff000000000000,mk128 0xcccccccccccccccc 0xcccc0000cc000000,dup64 0xffff0000ff000000,dup64 0xffffffffee00ee00]) (
  TL [dup64 0xeeeeaaaaeeeeaaaa,dup64 0xffffffffcccc0000,dup64 0xeeeeeeeeaaaaaaaa,dup64 0xaaaaaaaa88888888,dup64 0xf0f0f0f0c0c0c0c0,dup64 0xfaaafaaafaaafaaa,dup64 0xfffffffff000f000,mk128 0xffffffffffffffff 0xf000f000f000f000]))) (TN (TN (
  TL [dup64 0xaa00aa00aa00aa00,dup64 0x5500550055005500,dup64 0xf0f0f0f0a0a0a0a0,mk128 0xaaaaaaaaaaaaaaaa 0x2222222222222222,dup64 0xffffffffaaaaaaaa,dup64 0xaaaaaaaa,0xaaaaaaaaaaaaaaaa,dup64 0xff00ff00]) (
  TL [dup64 0xffffffffa0a0a0a0,dup64 0xf000f000f000f000,dup64 0xaa000000aa000000,dup64 0xffaaffaaffaaffaa,dup64 0xcc88cc88cc88cc88,dup64 0xffffffffaaaa0000,dup64 0xff00ff00aa00aa00,dup64 0xffff0000aaaa0000])) (TN (
  TL [dup64 0xaaaaaaaa00000000,mk128 0xffffffffaaaaaaaa 0,dup64 0xffffffffff00ff00,dup64 0xffcc0000ffcc0000,mk128 0xfaaafaaafaaafaaa 0xf000f000f000f000,mk128 0xfafafafaaaaaaaaa 0xf0f0f0f000000000,mk128 0xffaaaaaaffaaaaaa 0xff000000ff000000,mk128 0xffffaaaaaaaaaaaa 0xffff000000000000]) (
  TL [mk128 0xffffffffffffffff 0xaaaaaaaaaaaaaaaa,dup64 0xc0c0c0c0c0c0c0c0,dup64 0xcc00cc00cc00cc00,dup64 0xcccccccc00000000,mk128 0xffffffffffffffff 0xcccccccccccccccc,mk128 0xffffffffffffffff 0xff00ff00ff00ff00,mk128 0xffffffffffffffff 0xffffffff00000000]))))
noncomputable def swAt (i : Nat) : Nat := swT.get 0 i

def s34_T : Nat := dup64 0xe8e8e8e8e8e8e8e8
def s34_R : List Nat := [0, 1, 2]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
def s34_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s34_Y : ∀ i < 0, SliceN true s34_R s34_T (s34_zAt i) := by omega
noncomputable def s34_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s34_cutAt (i : Nat) : CutV := mkCutF true s34_zAt (s34_cAt i)
noncomputable def s34_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s34_permAt (_ : Nat) : List Nat := []
noncomputable def s34_t : FTabs := ⟨0, s34_cutAt, [(3,8),(5,32),(6,64)], 0, s34_kwAt, 0, s34_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s34_W : FTabsP true s34_R s34_T s34_t :=
  ⟨cutsGoodF s34_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s34_T (s34_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s34_T (s34_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s34_st2 (_ : Nat) : List Nat := []
theorem s34_I2 : LevelNF true s34_T 2 0 s34_st2 := by intro j hj; omega
noncomputable def s34_stT3 : BTree (Nat × Nat) := 
  TL [(50339841,0)]
noncomputable def s34_st3 (i : Nat) : List Nat := getW swAt (s34_stT3.get (0,0) i)
noncomputable def s34_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s34_h3 (i : Nat) : List Nat := s34_hT3.get [] i
noncomputable def s34_chk3 (j : Nat) : Bool := stOKF true s34_T s34_t 2 0 s34_st2 (s34_st3 j) (s34_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s34_C3 : sp s34_chk3 1 0 := span_ok (by decide +kernel)
theorem s34_I3 : LevelNF true s34_T 3 1 s34_st3 := levelStepF s34_B s34_W s34_I2 s34_C3
theorem s34_L : LowN true s34_R s34_T 4 := lowSearchF s34_B s34_I3 (by omega) (by decide +kernel)

def s33_T : Nat := dup64 0xe8a8e8a8e8a8e8a8
def s33_R : List Nat := [0, 1, 2, 3]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
theorem s33_S0 : SliceN true s33_R s33_T (dup64 0xff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) s33_B s34_B s34_L (by decide +kernel)
def s33_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff00,4,[0,1,2])
  | _ => (0,0,[])
theorem s33_Y : ∀ i < 1, SliceN true s33_R s33_T (s33_zAt i) := by
  intro i hi; interval_cases i
  · exact s33_S0
noncomputable def s33_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s33_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s33_cT.get (0,[]) i
noncomputable def s33_cutAt (i : Nat) : CutV := mkCutF true s33_zAt (s33_cAt i)
noncomputable def s33_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s33_permAt (_ : Nat) : List Nat := []
noncomputable def s33_t : FTabs := ⟨1, s33_cutAt, [(3,8),(5,32),(14,16384),(11,2048),(13,8192)], 0, s33_kwAt, 0, s33_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s33_W : FTabsP true s33_R s33_T s33_t :=
  ⟨cutsGoodF s33_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s33_T (s33_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s33_T (s33_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s33_st3 (_ : Nat) : List Nat := []
theorem s33_I3 : LevelNF true s33_T 3 0 s33_st3 := by intro j hj; omega
noncomputable def s33_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s33_st4 (i : Nat) : List Nat := getW swAt (s33_stT4.get (0,0) i)
noncomputable def s33_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s33_h4 (i : Nat) : List Nat := s33_hT4.get [] i
noncomputable def s33_chk4 (j : Nat) : Bool := stOKF true s33_T s33_t 3 0 s33_st3 (s33_st4 j) (s33_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s33_C4 : sp s33_chk4 1 0 := span_ok (by decide +kernel)
theorem s33_I4 : LevelNF true s33_T 4 1 s33_st4 := levelStepF s33_B s33_W s33_I3 s33_C4
theorem s33_L : LowN true s33_R s33_T 5 := lowSearchF s33_B s33_I4 (by omega) (by decide +kernel)

def s50_T : Nat := dup64 0xa8808880a8808880
def s50_R : List Nat := [0, 1, 2, 3, 4]
def s50_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,13,29)]
theorem s50_B : baseOK s50_T s50_R s50_E = true := by decide +kernel
theorem s50_S0 : SliceN true s50_R s50_T (dup64 0xaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) s50_B s33_B s33_L (by decide +kernel)
def s50_zAt : Nat → SliceD
  | 0 => (dup64 0xaaaaaaaaaaaaaaaa,5,[1,2,3,4])
  | _ => (0,0,[])
theorem s50_Y : ∀ i < 1, SliceN true s50_R s50_T (s50_zAt i) := by
  intro i hi; interval_cases i
  · exact s50_S0
noncomputable def s50_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s50_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s50_cT.get (0,[]) i
noncomputable def s50_cutAt (i : Nat) : CutV := mkCutF true s50_zAt (s50_cAt i)
noncomputable def s50_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s50_permAt (_ : Nat) : List Nat := []
noncomputable def s50_t : FTabs := ⟨1, s50_cutAt, [(7,128),(11,2048),(29,0x20000000),(23,8388608),(27,0x8000000)], 0, s50_kwAt, 0, s50_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s50_W : FTabsP true s50_R s50_T s50_t :=
  ⟨cutsGoodF s50_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s50_T (s50_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s50_T (s50_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s50_st4 (_ : Nat) : List Nat := []
theorem s50_I4 : LevelNF true s50_T 4 0 s50_st4 := by intro j hj; omega
noncomputable def s50_stT5 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s50_st5 (i : Nat) : List Nat := getW swAt (s50_stT5.get (0,0) i)
noncomputable def s50_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s50_h5 (i : Nat) : List Nat := s50_hT5.get [] i
noncomputable def s50_chk5 (j : Nat) : Bool := stOKF true s50_T s50_t 4 0 s50_st4 (s50_st5 j) (s50_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s50_C5 : sp s50_chk5 1 0 := span_ok (by decide +kernel)
theorem s50_I5 : LevelNF true s50_T 5 1 s50_st5 := levelStepF s50_B s50_W s50_I4 s50_C5
theorem s50_L : LowN true s50_R s50_T 6 := lowSearchF s50_B s50_I5 (by omega) (by decide +kernel)

def s23_T : Nat := dup64 0xeac8e0c0eac8e0c0
def s23_R : List Nat := [0, 1, 2, 3, 4]
def s23_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,5,13),(4,3,19)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s23_Y : ∀ i < 0, SliceN true s23_R s23_T (s23_zAt i) := by omega
noncomputable def s23_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s23_cutAt (i : Nat) : CutV := mkCutF true s23_zAt (s23_cAt i)
noncomputable def s23_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s23_permAt (_ : Nat) : List Nat := []
noncomputable def s23_t : FTabs := ⟨0, s23_cutAt, [(6,64),(13,8192),(19,524288),(7,128)], 0, s23_kwAt, 0, s23_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s23_W : FTabsP true s23_R s23_T s23_t :=
  ⟨cutsGoodF s23_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s23_T (s23_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s23_T (s23_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s23_st3 (_ : Nat) : List Nat := []
theorem s23_I3 : LevelNF true s23_T 3 0 s23_st3 := by intro j hj; omega
noncomputable def s23_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s23_st4 (i : Nat) : List Nat := getW swAt (s23_stT4.get (0,0) i)
noncomputable def s23_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s23_h4 (i : Nat) : List Nat := s23_hT4.get [] i
noncomputable def s23_chk4 (j : Nat) : Bool := stOKF true s23_T s23_t 3 0 s23_st3 (s23_st4 j) (s23_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s23_C4 : sp s23_chk4 1 0 := span_ok (by decide +kernel)
theorem s23_I4 : LevelNF true s23_T 4 1 s23_st4 := levelStepF s23_B s23_W s23_I3 s23_C4
theorem s23_L : LowN true s23_R s23_T 5 := lowSearchF s23_B s23_I4 (by omega) (by decide +kernel)

def s15_T : Nat := dup64 0xeac8eac0eac8eac0
def s15_R : List Nat := [0, 1, 2, 3, 4]
def s15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s15_Y : ∀ i < 0, SliceN true s15_R s15_T (s15_zAt i) := by omega
noncomputable def s15_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s15_cutAt (i : Nat) : CutV := mkCutF true s15_zAt (s15_cAt i)
noncomputable def s15_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s15_permAt (_ : Nat) : List Nat := []
noncomputable def s15_t : FTabs := ⟨0, s15_cutAt, [(6,64),(9,512),(19,524288),(7,128)], 0, s15_kwAt, 0, s15_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s15_W : FTabsP true s15_R s15_T s15_t :=
  ⟨cutsGoodF s15_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s15_T (s15_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s15_T (s15_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s15_st3 (_ : Nat) : List Nat := []
theorem s15_I3 : LevelNF true s15_T 3 0 s15_st3 := by intro j hj; omega
noncomputable def s15_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s15_st4 (i : Nat) : List Nat := getW swAt (s15_stT4.get (0,0) i)
noncomputable def s15_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s15_h4 (i : Nat) : List Nat := s15_hT4.get [] i
noncomputable def s15_chk4 (j : Nat) : Bool := stOKF true s15_T s15_t 3 0 s15_st3 (s15_st4 j) (s15_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s15_C4 : sp s15_chk4 1 0 := span_ok (by decide +kernel)
theorem s15_I4 : LevelNF true s15_T 4 1 s15_st4 := levelStepF s15_B s15_W s15_I3 s15_C4
theorem s15_L : LowN true s15_R s15_T 5 := lowSearchF s15_B s15_I4 (by omega) (by decide +kernel)

def s17_T : Nat := dup64 0xeac8eac8eac8eac8
def s17_R : List Nat := [0, 1, 2, 3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s17_Y : ∀ i < 0, SliceN true s17_R s17_T (s17_zAt i) := by omega
noncomputable def s17_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s17_cutAt (i : Nat) : CutV := mkCutF true s17_zAt (s17_cAt i)
noncomputable def s17_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s17_permAt (_ : Nat) : List Nat := []
noncomputable def s17_t : FTabs := ⟨0, s17_cutAt, [(3,8),(6,64),(9,512)], 0, s17_kwAt, 0, s17_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s17_W : FTabsP true s17_R s17_T s17_t :=
  ⟨cutsGoodF s17_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s17_T (s17_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s17_T (s17_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s17_st2 (_ : Nat) : List Nat := []
theorem s17_I2 : LevelNF true s17_T 2 0 s17_st2 := by intro j hj; omega
noncomputable def s17_stT3 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s17_st3 (i : Nat) : List Nat := getW swAt (s17_stT3.get (0,0) i)
noncomputable def s17_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s17_h3 (i : Nat) : List Nat := s17_hT3.get [] i
noncomputable def s17_chk3 (j : Nat) : Bool := stOKF true s17_T s17_t 2 0 s17_st2 (s17_st3 j) (s17_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s17_C3 : sp s17_chk3 1 0 := span_ok (by decide +kernel)
theorem s17_I3 : LevelNF true s17_T 3 1 s17_st3 := levelStepF s17_B s17_W s17_I2 s17_C3
theorem s17_L : LowN true s17_R s17_T 4 := lowSearchF s17_B s17_I3 (by omega) (by decide +kernel)

def s24_T : Nat := dup64 0xeaeaeac8eaeaeac8
def s24_R : List Nat := [0, 1, 2, 3, 4]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
theorem s24_S0 : SliceN true s24_R s24_T (dup64 0xff00ff00ff00ff,4,[0, 1, 2, 4]) := mkSlice (w:=0) s24_B s17_B s17_L (by decide +kernel)
def s24_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,4,[0,1,2,4])
  | _ => (0,0,[])
theorem s24_Y : ∀ i < 1, SliceN true s24_R s24_T (s24_zAt i) := by
  intro i hi; interval_cases i
  · exact s24_S0
noncomputable def s24_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s24_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s24_cT.get (0,[]) i
noncomputable def s24_cutAt (i : Nat) : CutV := mkCutF true s24_zAt (s24_cAt i)
noncomputable def s24_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s24_permAt (_ : Nat) : List Nat := []
noncomputable def s24_t : FTabs := ⟨1, s24_cutAt, [(3,8),(6,64),(9,512),(17,131072)], 0, s24_kwAt, 0, s24_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_W : FTabsP true s24_R s24_T s24_t :=
  ⟨cutsGoodF s24_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s24_T (s24_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s24_T (s24_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s24_st3 (_ : Nat) : List Nat := []
theorem s24_I3 : LevelNF true s24_T 3 0 s24_st3 := by intro j hj; omega
noncomputable def s24_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s24_st4 (i : Nat) : List Nat := getW swAt (s24_stT4.get (0,0) i)
noncomputable def s24_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s24_h4 (i : Nat) : List Nat := s24_hT4.get [] i
noncomputable def s24_chk4 (j : Nat) : Bool := stOKF true s24_T s24_t 3 0 s24_st3 (s24_st4 j) (s24_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C4 : sp s24_chk4 1 0 := span_ok (by decide +kernel)
theorem s24_I4 : LevelNF true s24_T 4 1 s24_st4 := levelStepF s24_B s24_W s24_I3 s24_C4
theorem s24_L : LowN true s24_R s24_T 5 := lowSearchF s24_B s24_I4 (by omega) (by decide +kernel)

def s22_T : Nat := dup64 0xeaeaeac8eae0eac0
def s22_R : List Nat := [0, 1, 2, 3, 4, 5]
def s22_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21),(5,3,35)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
theorem s22_S0 : SliceN true s22_R s22_T (dup64 0xff00ff00ff00ff,5,[0, 1, 2, 4, 5]) := mkSlice (w:=0) s22_B s23_B s23_L (by decide +kernel)
theorem s22_S1 : SliceN true s22_R s22_T (dup64 0xffff0000ffff,5,[0, 1, 2, 3, 5]) := mkSlice (w:=0) s22_B s15_B s15_L (by decide +kernel)
theorem s22_S2 : SliceN true s22_R s22_T (dup64 0xffff0000ffff0000,5,[0, 2, 1, 3, 5]) := mkSlice (w:=16) s22_B s24_B s24_L (by decide +kernel)
theorem s22_S3 : SliceN true s22_R s22_T (dup64 0xffffffff,5,[0, 2, 1, 3, 4]) := mkSlice (w:=0) s22_B s15_B s15_L (by decide +kernel)
theorem s22_S4 : SliceN true s22_R s22_T (dup64 0xffffffff00000000,5,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s22_B s24_B s24_L (by decide +kernel)
def s22_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,5,[0,1,2,4,5])
  | 1 => (dup64 0xffff0000ffff,5,[0,1,2,3,5])
  | 2 => (dup64 0xffff0000ffff0000,5,[0,2,1,3,5])
  | 3 => (dup64 0xffffffff,5,[0,2,1,3,4])
  | 4 => (dup64 0xffffffff00000000,5,[0,1,2,3,4])
  | _ => (0,0,[])
theorem s22_Y : ∀ i < 5, SliceN true s22_R s22_T (s22_zAt i) := by
  intro i hi; interval_cases i
  · exact s22_S0
  · exact s22_S1
  · exact s22_S2
  · exact s22_S3
  · exact s22_S4
noncomputable def s22_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
noncomputable def s22_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s22_cT.get (0,[]) i
noncomputable def s22_cutAt (i : Nat) : CutV := mkCutF true s22_zAt (s22_cAt i)
noncomputable def s22_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s22_permAt : Nat → List Nat
  | 0 => []
  | _ => []
noncomputable def s22_t : FTabs := ⟨5, s22_cutAt, [(6,64),(9,512),(21,2097152),(35,0x800000000),(7,128),(49,0x2000000000000),(11,2048),(13,8192),(14,16384),(25,33554432),(41,0x20000000000),(22,4194304),(38,0x4000000000)], 0, s22_kwAt, 1, s22_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_W : FTabsP true s22_R s22_T s22_t :=
  ⟨cutsGoodF s22_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s22_T (s22_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s22_T (s22_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s22_st4 (_ : Nat) : List Nat := []
theorem s22_I4 : LevelNF true s22_T 4 0 s22_st4 := by intro j hj; omega
noncomputable def s22_stT5 : BTree (Nat × Nat) := 
  TL [(0x5003002001006,7)]
noncomputable def s22_st5 (i : Nat) : List Nat := getW swAt (s22_stT5.get (0,0) i)
noncomputable def s22_hT5 : BTree (List Nat) := 
  TL [[]]
noncomputable def s22_h5 (i : Nat) : List Nat := s22_hT5.get [] i
noncomputable def s22_chk5 (j : Nat) : Bool := stOKF true s22_T s22_t 4 0 s22_st4 (s22_st5 j) (s22_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C5 : sp s22_chk5 1 0 := span_ok (by decide +kernel)
theorem s22_I5 : LevelNF true s22_T 5 1 s22_st5 := levelStepF s22_B s22_W s22_I4 s22_C5
noncomputable def s22_stT6 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,7)]
noncomputable def s22_st6 (i : Nat) : List Nat := getW swAt (s22_stT6.get (0,0) i)
noncomputable def s22_hT6 : BTree (List Nat) := 
  TL [[0x5004003002001,10242690]]
noncomputable def s22_h6 (i : Nat) : List Nat := s22_hT6.get [] i
noncomputable def s22_chk6 (j : Nat) : Bool := stOKF true s22_T s22_t 5 1 s22_st5 (s22_st6 j) (s22_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C6 : sp s22_chk6 1 0 := span_ok (by decide +kernel)
theorem s22_I6 : LevelNF true s22_T 6 1 s22_st6 := levelStepF s22_B s22_W s22_I5 s22_C6
theorem s22_L : LowN true s22_R s22_T 7 := lowSearchF s22_B s22_I6 (by omega) (by decide +kernel)

def s36_T : Nat := dup64 0xeee8eee8eee8eee8
def s36_R : List Nat := [0, 1, 2, 3]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
theorem s36_S0 : SliceN true s36_R s36_T (dup64 0xf0f0f0f0f0f0f0f,4,[0, 1, 3]) := mkSlice (w:=0) s36_B s34_B s34_L (by decide +kernel)
def s36_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f,4,[0,1,3])
  | _ => (0,0,[])
theorem s36_Y : ∀ i < 1, SliceN true s36_R s36_T (s36_zAt i) := by
  intro i hi; interval_cases i
  · exact s36_S0
noncomputable def s36_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s36_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s36_cT.get (0,[]) i
noncomputable def s36_cutAt (i : Nat) : CutV := mkCutF true s36_zAt (s36_cAt i)
noncomputable def s36_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s36_permAt (_ : Nat) : List Nat := []
noncomputable def s36_t : FTabs := ⟨1, s36_cutAt, [(3,8),(5,32),(9,512),(6,64),(10,1024)], 0, s36_kwAt, 0, s36_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s36_W : FTabsP true s36_R s36_T s36_t :=
  ⟨cutsGoodF s36_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s36_T (s36_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s36_T (s36_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s36_st3 (_ : Nat) : List Nat := []
theorem s36_I3 : LevelNF true s36_T 3 0 s36_st3 := by intro j hj; omega
noncomputable def s36_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s36_st4 (i : Nat) : List Nat := getW swAt (s36_stT4.get (0,0) i)
noncomputable def s36_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s36_h4 (i : Nat) : List Nat := s36_hT4.get [] i
noncomputable def s36_chk4 (j : Nat) : Bool := stOKF true s36_T s36_t 3 0 s36_st3 (s36_st4 j) (s36_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s36_C4 : sp s36_chk4 1 0 := span_ok (by decide +kernel)
theorem s36_I4 : LevelNF true s36_T 4 1 s36_st4 := levelStepF s36_B s36_W s36_I3 s36_C4
theorem s36_L : LowN true s36_R s36_T 5 := lowSearchF s36_B s36_I4 (by omega) (by decide +kernel)

def s32_T : Nat := dup64 0xeee8eae8eee8eae8
def s32_R : List Nat := [0, 1, 2, 3, 4]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,10,26)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
theorem s32_S0 : SliceN true s32_R s32_T (dup64 0xf0f0f0f0f0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) s32_B s33_B s33_L (by decide +kernel)
theorem s32_S1 : SliceN true s32_R s32_T (dup64 0xff000000ff,4,[0, 1, 2]) := mkSlice (w:=0) s32_B s34_B s34_L (by decide +kernel)
theorem s32_S2 : SliceN true s32_R s32_T (dup64 0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s32_B s36_B s36_L (by decide +kernel)
def s32_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f,5,[0,1,3,4])
  | 1 => (dup64 0xff000000ff,4,[0,1,2])
  | 2 => (dup64 0xffff0000ffff0000,5,[0,1,2,3])
  | _ => (0,0,[])
theorem s32_Y : ∀ i < 3, SliceN true s32_R s32_T (s32_zAt i) := by
  intro i hi; interval_cases i
  · exact s32_S0
  · exact s32_S1
  · exact s32_S2
noncomputable def s32_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[])]
noncomputable def s32_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s32_cT.get (0,[]) i
noncomputable def s32_cutAt (i : Nat) : CutV := mkCutF true s32_zAt (s32_cAt i)
noncomputable def s32_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s32_permAt : Nat → List Nat
  | 0 => []
  | _ => []
noncomputable def s32_t : FTabs := ⟨3, s32_cutAt, [(3,8),(5,32),(9,512),(6,64),(26,67108864),(19,524288),(21,2097152),(25,33554432),(14,16384),(22,4194304),(11,2048)], 0, s32_kwAt, 1, s32_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s32_W : FTabsP true s32_R s32_T s32_t :=
  ⟨cutsGoodF s32_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s32_T (s32_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s32_T (s32_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s32_st3 (_ : Nat) : List Nat := []
theorem s32_I3 : LevelNF true s32_T 3 0 s32_st3 := by intro j hj; omega
noncomputable def s32_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004008002001,0),(0x5009003002001,0),(0x500400200100a,0),(0x500300200100b,0)]
noncomputable def s32_st4 (i : Nat) : List Nat := getW swAt (s32_stT4.get (0,0) i)
noncomputable def s32_hT4 : BTree (List Nat) := 
  TL [[],[],[],[]]
noncomputable def s32_h4 (i : Nat) : List Nat := s32_hT4.get [] i
noncomputable def s32_chk4 (j : Nat) : Bool := stOKF true s32_T s32_t 3 0 s32_st3 (s32_st4 j) (s32_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s32_C4 : sp s32_chk4 4 0 := span_ok (by decide +kernel)
theorem s32_I4 : LevelNF true s32_T 4 4 s32_st4 := levelStepF s32_B s32_W s32_I3 s32_C4
noncomputable def s32_stT5 : BTree (Nat × Nat) := 
  TL [(0x400300200100c,5),(0x400300d002001,5),(0x400300200100e,5),(0x400300200100f,5)]
noncomputable def s32_st5 (i : Nat) : List Nat := getW swAt (s32_stT5.get (0,0) i)
noncomputable def s32_hT5 : BTree (List Nat) := 
  TL [[50335746,0x271480c09c4a02],[50335746,0x2718c2809c5b09],[8195],[12290]]
noncomputable def s32_h5 (i : Nat) : List Nat := s32_hT5.get [] i
noncomputable def s32_chk5 (j : Nat) : Bool := stOKF true s32_T s32_t 4 4 s32_st4 (s32_st5 j) (s32_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s32_C5 : sp s32_chk5 4 0 := span_ok (by decide +kernel)
theorem s32_I5 : LevelNF true s32_T 5 4 s32_st5 := levelStepF s32_B s32_W s32_I4 s32_C5
noncomputable def s32_stT6 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s32_st6 (i : Nat) : List Nat := getW swAt (s32_stT6.get (0,0) i)
noncomputable def s32_hT6 : BTree (List Nat) := 
  TL [[50335746,0x271450009c4840,0x2718d0009c5a40]]
noncomputable def s32_h6 (i : Nat) : List Nat := s32_hT6.get [] i
noncomputable def s32_chk6 (j : Nat) : Bool := stOKF true s32_T s32_t 5 4 s32_st5 (s32_st6 j) (s32_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s32_C6 : sp s32_chk6 1 0 := span_ok (by decide +kernel)
theorem s32_I6 : LevelNF true s32_T 6 1 s32_st6 := levelStepF s32_B s32_W s32_I5 s32_C6
theorem s32_L : LowN true s32_R s32_T 7 := lowSearchF s32_B s32_I6 (by omega) (by decide +kernel)

def s30_T : Nat := dup64 0xeaeaea88eac8ea88
def s30_R : List Nat := [0, 1, 2, 3, 4, 5]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,1,9),(4,6,22),(5,17,49)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
theorem s30_S0 : SliceN true s30_R s30_T (dup64 0xf0f0f0f0f0f0f0f0,7,[1, 0, 3, 4, 5]) := mkSlice (w:=4) s30_B s32_B s32_L (by decide +kernel)
def s30_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f0,7,[1,0,3,4,5])
  | _ => (0,0,[])
theorem s30_Y : ∀ i < 1, SliceN true s30_R s30_T (s30_zAt i) := by
  intro i hi; interval_cases i
  · exact s30_S0
noncomputable def s30_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s30_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s30_cT.get (0,[]) i
noncomputable def s30_cutAt (i : Nat) : CutV := mkCutF true s30_zAt (s30_cAt i)
noncomputable def s30_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s30_permAt (_ : Nat) : List Nat := []
noncomputable def s30_t : FTabs := ⟨1, s30_cutAt, [(3,8),(9,512),(14,16384),(22,4194304),(49,0x2000000000000),(7,128),(19,524288),(35,0x800000000),(13,8192),(41,0x20000000000),(46,0x400000000000),(25,33554432),(53,0x20000000000000)], 0, s30_kwAt, 0, s30_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s30_W : FTabsP true s30_R s30_T s30_t :=
  ⟨cutsGoodF s30_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s30_T (s30_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s30_T (s30_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s30_st6 (_ : Nat) : List Nat := []
theorem s30_I6 : LevelNF true s30_T 6 0 s30_st6 := by intro j hj; omega
noncomputable def s30_stT7 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,7)]
noncomputable def s30_st7 (i : Nat) : List Nat := getW swAt (s30_stT7.get (0,0) i)
noncomputable def s30_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s30_h7 (i : Nat) : List Nat := s30_hT7.get [] i
noncomputable def s30_chk7 (j : Nat) : Bool := stOKF true s30_T s30_t 6 0 s30_st6 (s30_st7 j) (s30_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s30_C7 : sp s30_chk7 1 0 := span_ok (by decide +kernel)
theorem s30_I7 : LevelNF true s30_T 7 1 s30_st7 := levelStepF s30_B s30_W s30_I6 s30_C7
theorem s30_L : LowN true s30_R s30_T 8 := lowSearchF s30_B s30_I7 (by omega) (by decide +kernel)

def s41_T : Nat := dup64 0xeee0eae0eee0eae0
def s41_R : List Nat := [0, 1, 2, 3, 4]
def s41_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,10,26)]
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
def s41_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s41_Y : ∀ i < 0, SliceN true s41_R s41_T (s41_zAt i) := by omega
noncomputable def s41_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s41_cutAt (i : Nat) : CutV := mkCutF true s41_zAt (s41_cAt i)
noncomputable def s41_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s41_permAt (_ : Nat) : List Nat := []
noncomputable def s41_t : FTabs := ⟨0, s41_cutAt, [(5,32),(6,64),(9,512),(21,2097152),(22,4194304),(25,33554432)], 0, s41_kwAt, 0, s41_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s41_W : FTabsP true s41_R s41_T s41_t :=
  ⟨cutsGoodF s41_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s41_T (s41_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s41_T (s41_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s41_st3 (_ : Nat) : List Nat := []
theorem s41_I3 : LevelNF true s41_T 3 0 s41_st3 := by intro j hj; omega
noncomputable def s41_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s41_st4 (i : Nat) : List Nat := getW swAt (s41_stT4.get (0,0) i)
noncomputable def s41_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s41_h4 (i : Nat) : List Nat := s41_hT4.get [] i
noncomputable def s41_chk4 (j : Nat) : Bool := stOKF true s41_T s41_t 3 0 s41_st3 (s41_st4 j) (s41_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s41_C4 : sp s41_chk4 1 0 := span_ok (by decide +kernel)
theorem s41_I4 : LevelNF true s41_T 4 1 s41_st4 := levelStepF s41_B s41_W s41_I3 s41_C4
theorem s41_L : LowN true s41_R s41_T 5 := lowSearchF s41_B s41_I4 (by omega) (by decide +kernel)

def s40_T : Nat := dup64 0xeee0eae0eec0eac0
def s40_R : List Nat := [0, 1, 2, 3, 4, 5]
def s40_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,10,26),(5,5,37)]
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
theorem s40_S0 : SliceN true s40_R s40_T (dup64 0xffff0000ffff0000,5,[1, 0, 3, 2, 5]) := mkSlice (w:=16) s40_B s41_B s41_L (by decide +kernel)
theorem s40_S1 : SliceN true s40_R s40_T (dup64 0xffff0000ffff,5,[0, 2, 1, 3, 5]) := mkSlice (w:=0) s40_B s15_B s15_L (by decide +kernel)
theorem s40_S2 : SliceN true s40_R s40_T (dup64 0xffffffff,5,[1, 3, 0, 2, 4]) := mkSlice (w:=0) s40_B s15_B s15_L (by decide +kernel)
theorem s40_S3 : SliceN true s40_R s40_T (dup64 0xffffffff00000000,5,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s40_B s41_B s41_L (by decide +kernel)
def s40_zAt : Nat → SliceD
  | 0 => (dup64 0xffff0000ffff0000,5,[1,0,3,2,5])
  | 1 => (dup64 0xffff0000ffff,5,[0,2,1,3,5])
  | 2 => (dup64 0xffffffff,5,[1,3,0,2,4])
  | 3 => (dup64 0xffffffff00000000,5,[0,1,2,3,4])
  | _ => (0,0,[])
theorem s40_Y : ∀ i < 4, SliceN true s40_R s40_T (s40_zAt i) := by
  intro i hi; interval_cases i
  · exact s40_S0
  · exact s40_S1
  · exact s40_S2
  · exact s40_S3
noncomputable def s40_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[])]
noncomputable def s40_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s40_cT.get (0,[]) i
noncomputable def s40_cutAt (i : Nat) : CutV := mkCutF true s40_zAt (s40_cAt i)
noncomputable def s40_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s40_permAt (_ : Nat) : List Nat := []
noncomputable def s40_t : FTabs := ⟨4, s40_cutAt, [(6,64),(9,512),(37,0x2000000000),(26,67108864),(7,128),(22,4194304),(25,33554432),(11,2048),(13,8192),(14,16384),(38,0x4000000000),(41,0x20000000000),(53,0x20000000000000),(58,0x400000000000000)], 0, s40_kwAt, 0, s40_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_W : FTabsP true s40_R s40_T s40_t :=
  ⟨cutsGoodF s40_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s40_T (s40_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s40_T (s40_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s40_st5 (_ : Nat) : List Nat := []
theorem s40_I5 : LevelNF true s40_T 5 0 s40_st5 := by intro j hj; omega
noncomputable def s40_stT6 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,7)]
noncomputable def s40_st6 (i : Nat) : List Nat := getW swAt (s40_stT6.get (0,0) i)
noncomputable def s40_hT6 : BTree (List Nat) := 
  TL [[0x4003002001]]
noncomputable def s40_h6 (i : Nat) : List Nat := s40_hT6.get [] i
noncomputable def s40_chk6 (j : Nat) : Bool := stOKF true s40_T s40_t 5 0 s40_st5 (s40_st6 j) (s40_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s40_C6 : sp s40_chk6 1 0 := span_ok (by decide +kernel)
theorem s40_I6 : LevelNF true s40_T 6 1 s40_st6 := levelStepF s40_B s40_W s40_I5 s40_C6
theorem s40_L : LowN true s40_R s40_T 7 := lowSearchF s40_B s40_I6 (by omega) (by decide +kernel)

def s25_T : Nat := dup64 0xa888a080a888a000
def s25_R : List Nat := [0, 1, 2, 3, 4, 5]
def s25_E : List (Nat × Nat × Nat) := [(0,12,13),(1,17,19),(2,9,13),(3,5,13),(4,3,19),(5,7,39)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s25_Y : ∀ i < 0, SliceN true s25_R s25_T (s25_zAt i) := by omega
noncomputable def s25_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s25_cutAt (i : Nat) : CutV := mkCutF true s25_zAt (s25_cAt i)
noncomputable def s25_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s25_permAt (_ : Nat) : List Nat := []
noncomputable def s25_t : FTabs := ⟨0, s25_cutAt, [(13,8192),(19,524288),(39,0x8000000000),(15,32768)], 0, s25_kwAt, 0, s25_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_W : FTabsP true s25_R s25_T s25_t :=
  ⟨cutsGoodF s25_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s25_T (s25_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s25_T (s25_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s25_st4 (_ : Nat) : List Nat := []
theorem s25_I4 : LevelNF true s25_T 4 0 s25_st4 := by intro j hj; omega
noncomputable def s25_stT5 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,7)]
noncomputable def s25_st5 (i : Nat) : List Nat := getW swAt (s25_stT5.get (0,0) i)
noncomputable def s25_hT5 : BTree (List Nat) := 
  TL [[]]
noncomputable def s25_h5 (i : Nat) : List Nat := s25_hT5.get [] i
noncomputable def s25_chk5 (j : Nat) : Bool := stOKF true s25_T s25_t 4 0 s25_st4 (s25_st5 j) (s25_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C5 : sp s25_chk5 1 0 := span_ok (by decide +kernel)
theorem s25_I5 : LevelNF true s25_T 5 1 s25_st5 := levelStepF s25_B s25_W s25_I4 s25_C5
theorem s25_L : LowN true s25_R s25_T 6 := lowSearchF s25_B s25_I5 (by omega) (by decide +kernel)

def s1_T : Nat := dup64 0xeeeaeee0eeeaccc0
def s1_R : List Nat := [0, 1, 2, 3, 4, 5]
def s1_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,2,10),(4,1,17),(5,5,37)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_S0 : SliceN true s1_R s1_T (dup64 0xf0f0f0f0f0f0f0f,5,[0, 3, 1, 4, 5]) := mkSlice (w:=0) s1_B s15_B s15_L (by decide +kernel)
def s1_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f,5,[0,3,1,4,5])
  | _ => (0,0,[])
theorem s1_Y : ∀ i < 1, SliceN true s1_R s1_T (s1_zAt i) := by
  intro i hi; interval_cases i
  · exact s1_S0
noncomputable def s1_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s1_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s1_cT.get (0,[]) i
noncomputable def s1_cutAt (i : Nat) : CutV := mkCutF true s1_zAt (s1_cAt i)
noncomputable def s1_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s1_permAt (_ : Nat) : List Nat := []
noncomputable def s1_t : FTabs := ⟨1, s1_cutAt, [(6,64),(10,1024),(17,131072),(37,0x2000000000),(7,128),(11,2048)], 0, s1_kwAt, 0, s1_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_W : FTabsP true s1_R s1_T s1_t :=
  ⟨cutsGoodF s1_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s1_T (s1_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s1_T (s1_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s1_st4 (_ : Nat) : List Nat := []
theorem s1_I4 : LevelNF true s1_T 4 0 s1_st4 := by intro j hj; omega
noncomputable def s1_stT5 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,7)]
noncomputable def s1_st5 (i : Nat) : List Nat := getW swAt (s1_stT5.get (0,0) i)
noncomputable def s1_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s1_h5 (i : Nat) : List Nat := s1_hT5.get [] i
noncomputable def s1_chk5 (j : Nat) : Bool := stOKF true s1_T s1_t 4 0 s1_st4 (s1_st5 j) (s1_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C5 : sp s1_chk5 1 0 := span_ok (by decide +kernel)
theorem s1_I5 : LevelNF true s1_T 5 1 s1_st5 := levelStepF s1_B s1_W s1_I4 s1_C5
theorem s1_L : LowN true s1_R s1_T 6 := lowSearchF s1_B s1_I5 (by omega) (by decide +kernel)

def s43_T : Nat := dup64 0xeee0e8e0eee0a8a0
def s43_R : List Nat := [0, 1, 2, 3, 4, 5]
def s43_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,6,22),(5,6,38)]
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
theorem s43_S0 : SliceN true s43_R s43_T (dup64 0xff00ff00ff00ff00,7,[0, 1, 4, 2, 5]) := mkSlice (w:=8) s43_B s32_B s32_L (by decide +kernel)
def s43_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff00,7,[0,1,4,2,5])
  | _ => (0,0,[])
theorem s43_Y : ∀ i < 1, SliceN true s43_R s43_T (s43_zAt i) := by
  intro i hi; interval_cases i
  · exact s43_S0
noncomputable def s43_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s43_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s43_cT.get (0,[]) i
noncomputable def s43_cutAt (i : Nat) : CutV := mkCutF true s43_zAt (s43_cAt i)
noncomputable def s43_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s43_permAt (_ : Nat) : List Nat := []
noncomputable def s43_t : FTabs := ⟨1, s43_cutAt, [(5,32),(11,2048),(22,4194304),(38,0x4000000000),(25,33554432),(7,128),(21,2097152),(37,0x2000000000),(13,8192),(26,67108864),(43,0x80000000000),(46,0x400000000000),(57,0x200000000000000)], 0, s43_kwAt, 0, s43_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s43_W : FTabsP true s43_R s43_T s43_t :=
  ⟨cutsGoodF s43_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s43_T (s43_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s43_T (s43_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s43_st6 (_ : Nat) : List Nat := []
theorem s43_I6 : LevelNF true s43_T 6 0 s43_st6 := by intro j hj; omega
noncomputable def s43_stT7 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,7)]
noncomputable def s43_st7 (i : Nat) : List Nat := getW swAt (s43_stT7.get (0,0) i)
noncomputable def s43_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s43_h7 (i : Nat) : List Nat := s43_hT7.get [] i
noncomputable def s43_chk7 (j : Nat) : Bool := stOKF true s43_T s43_t 6 0 s43_st6 (s43_st7 j) (s43_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s43_C7 : sp s43_chk7 1 0 := span_ok (by decide +kernel)
theorem s43_I7 : LevelNF true s43_T 7 1 s43_st7 := levelStepF s43_B s43_W s43_I6 s43_C7
theorem s43_L : LowN true s43_R s43_T 8 := lowSearchF s43_B s43_I7 (by omega) (by decide +kernel)

def s29_T : Nat := dup64 0xa888a080a888a080
def s29_R : List Nat := [0, 1, 2, 3, 4]
def s29_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s29_Y : ∀ i < 0, SliceN true s29_R s29_T (s29_zAt i) := by omega
noncomputable def s29_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s29_cutAt (i : Nat) : CutV := mkCutF true s29_zAt (s29_cAt i)
noncomputable def s29_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s29_permAt (_ : Nat) : List Nat := []
noncomputable def s29_t : FTabs := ⟨0, s29_cutAt, [(7,128),(13,8192),(19,524288)], 0, s29_kwAt, 0, s29_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_W : FTabsP true s29_R s29_T s29_t :=
  ⟨cutsGoodF s29_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s29_T (s29_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s29_T (s29_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s29_st3 (_ : Nat) : List Nat := []
theorem s29_I3 : LevelNF true s29_T 3 0 s29_st3 := by intro j hj; omega
noncomputable def s29_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s29_st4 (i : Nat) : List Nat := getW swAt (s29_stT4.get (0,0) i)
noncomputable def s29_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s29_h4 (i : Nat) : List Nat := s29_hT4.get [] i
noncomputable def s29_chk4 (j : Nat) : Bool := stOKF true s29_T s29_t 3 0 s29_st3 (s29_st4 j) (s29_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C4 : sp s29_chk4 1 0 := span_ok (by decide +kernel)
theorem s29_I4 : LevelNF true s29_T 4 1 s29_st4 := levelStepF s29_B s29_W s29_I3 s29_C4
theorem s29_L : LowN true s29_R s29_T 5 := lowSearchF s29_B s29_I4 (by omega) (by decide +kernel)

def s48_T : Nat := dup64 0xeaeaea00eac8ea00
def s48_R : List Nat := [0, 1, 2, 3, 4, 5]
def s48_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,3,19),(5,17,49)]
theorem s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
def s48_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s48_Y : ∀ i < 0, SliceN true s48_R s48_T (s48_zAt i) := by omega
noncomputable def s48_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s48_cutAt (i : Nat) : CutV := mkCutF true s48_zAt (s48_cAt i)
noncomputable def s48_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s48_permAt (_ : Nat) : List Nat := []
noncomputable def s48_t : FTabs := ⟨0, s48_cutAt, [(9,512),(14,16384),(19,524288),(11,2048),(13,8192),(41,0x20000000000),(46,0x400000000000),(49,0x2000000000000)], 0, s48_kwAt, 0, s48_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s48_W : FTabsP true s48_R s48_T s48_t :=
  ⟨cutsGoodF s48_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s48_T (s48_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s48_T (s48_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s48_st4 (_ : Nat) : List Nat := []
theorem s48_I4 : LevelNF true s48_T 4 0 s48_st4 := by intro j hj; omega
noncomputable def s48_stT5 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,7)]
noncomputable def s48_st5 (i : Nat) : List Nat := getW swAt (s48_stT5.get (0,0) i)
noncomputable def s48_hT5 : BTree (List Nat) := 
  TL [[]]
noncomputable def s48_h5 (i : Nat) : List Nat := s48_hT5.get [] i
noncomputable def s48_chk5 (j : Nat) : Bool := stOKF true s48_T s48_t 4 0 s48_st4 (s48_st5 j) (s48_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s48_C5 : sp s48_chk5 1 0 := span_ok (by decide +kernel)
theorem s48_I5 : LevelNF true s48_T 5 1 s48_st5 := levelStepF s48_B s48_W s48_I4 s48_C5
theorem s48_L : LowN true s48_R s48_T 6 := lowSearchF s48_B s48_I5 (by omega) (by decide +kernel)

def s37_T : Nat := dup64 0xe8a8c888e8a8c888
def s37_R : List Nat := [0, 1, 2, 3, 4]
def s37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
theorem s37_S0 : SliceN true s37_R s37_T (dup64 0xff00ff00ff00ff00,5,[1, 0, 2, 4]) := mkSlice (w:=8) s37_B s33_B s33_L (by decide +kernel)
def s37_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff00,5,[1,0,2,4])
  | _ => (0,0,[])
theorem s37_Y : ∀ i < 1, SliceN true s37_R s37_T (s37_zAt i) := by
  intro i hi; interval_cases i
  · exact s37_S0
noncomputable def s37_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s37_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s37_cT.get (0,[]) i
noncomputable def s37_cutAt (i : Nat) : CutV := mkCutF true s37_zAt (s37_cAt i)
noncomputable def s37_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s37_permAt (_ : Nat) : List Nat := []
noncomputable def s37_t : FTabs := ⟨1, s37_cutAt, [(3,8),(14,16384),(21,2097152),(7,128),(11,2048),(19,524288),(29,0x20000000),(30,0x40000000)], 0, s37_kwAt, 0, s37_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s37_W : FTabsP true s37_R s37_T s37_t :=
  ⟨cutsGoodF s37_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s37_T (s37_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s37_T (s37_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s37_st4 (_ : Nat) : List Nat := []
theorem s37_I4 : LevelNF true s37_T 4 0 s37_st4 := by intro j hj; omega
noncomputable def s37_stT5 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s37_st5 (i : Nat) : List Nat := getW swAt (s37_stT5.get (0,0) i)
noncomputable def s37_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s37_h5 (i : Nat) : List Nat := s37_hT5.get [] i
noncomputable def s37_chk5 (j : Nat) : Bool := stOKF true s37_T s37_t 4 0 s37_st4 (s37_st5 j) (s37_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s37_C5 : sp s37_chk5 1 0 := span_ok (by decide +kernel)
theorem s37_I5 : LevelNF true s37_T 5 1 s37_st5 := levelStepF s37_B s37_W s37_I4 s37_C5
theorem s37_L : LowN true s37_R s37_T 6 := lowSearchF s37_B s37_I5 (by omega) (by decide +kernel)

def s47_T : Nat := dup64 0xe8a8c888e0a0c000
def s47_R : List Nat := [0, 1, 2, 3, 4, 5]
def s47_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21),(5,3,35)]
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
theorem s47_S0 : SliceN true s47_R s47_T (dup64 0xff00ff00ff00ff00,6,[1, 2, 0, 4, 5]) := mkSlice (w:=8) s47_B s37_B s37_L (by decide +kernel)
def s47_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff00,6,[1,2,0,4,5])
  | _ => (0,0,[])
theorem s47_Y : ∀ i < 1, SliceN true s47_R s47_T (s47_zAt i) := by
  intro i hi; interval_cases i
  · exact s47_S0
noncomputable def s47_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s47_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s47_cT.get (0,[]) i
noncomputable def s47_cutAt (i : Nat) : CutV := mkCutF true s47_zAt (s47_cAt i)
noncomputable def s47_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s47_permAt (_ : Nat) : List Nat := []
noncomputable def s47_t : FTabs := ⟨1, s47_cutAt, [(14,16384),(21,2097152),(35,0x800000000),(15,32768),(23,8388608),(29,0x20000000),(30,0x40000000),(46,0x400000000000),(39,0x8000000000),(43,0x80000000000),(51,0x8000000000000),(53,0x20000000000000)], 0, s47_kwAt, 0, s47_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s47_W : FTabsP true s47_R s47_T s47_t :=
  ⟨cutsGoodF s47_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s47_T (s47_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s47_T (s47_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s47_st5 (_ : Nat) : List Nat := []
theorem s47_I5 : LevelNF true s47_T 5 0 s47_st5 := by intro j hj; omega
noncomputable def s47_stT6 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,7)]
noncomputable def s47_st6 (i : Nat) : List Nat := getW swAt (s47_stT6.get (0,0) i)
noncomputable def s47_hT6 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s47_h6 (i : Nat) : List Nat := s47_hT6.get [] i
noncomputable def s47_chk6 (j : Nat) : Bool := stOKF true s47_T s47_t 5 0 s47_st5 (s47_st6 j) (s47_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s47_C6 : sp s47_chk6 1 0 := span_ok (by decide +kernel)
theorem s47_I6 : LevelNF true s47_T 6 1 s47_st6 := levelStepF s47_B s47_W s47_I5 s47_C6
theorem s47_L : LowN true s47_R s47_T 7 := lowSearchF s47_B s47_I6 (by omega) (by decide +kernel)

def s45_T : Nat := dup64 0xa880a880a880a880
def s45_R : List Nat := [0, 1, 2, 3]
def s45_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
theorem s45_S0 : SliceN true s45_R s45_T (dup64 0xaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s45_B s34_B s34_L (by decide +kernel)
def s45_zAt : Nat → SliceD
  | 0 => (dup64 0xaaaaaaaaaaaaaaaa,4,[1,2,3])
  | _ => (0,0,[])
theorem s45_Y : ∀ i < 1, SliceN true s45_R s45_T (s45_zAt i) := by
  intro i hi; interval_cases i
  · exact s45_S0
noncomputable def s45_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s45_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s45_cT.get (0,[]) i
noncomputable def s45_cutAt (i : Nat) : CutV := mkCutF true s45_zAt (s45_cAt i)
noncomputable def s45_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s45_permAt (_ : Nat) : List Nat := []
noncomputable def s45_t : FTabs := ⟨1, s45_cutAt, [(7,128),(11,2048),(13,8192)], 0, s45_kwAt, 0, s45_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s45_W : FTabsP true s45_R s45_T s45_t :=
  ⟨cutsGoodF s45_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s45_T (s45_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s45_T (s45_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s45_st3 (_ : Nat) : List Nat := []
theorem s45_I3 : LevelNF true s45_T 3 0 s45_st3 := by intro j hj; omega
noncomputable def s45_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s45_st4 (i : Nat) : List Nat := getW swAt (s45_stT4.get (0,0) i)
noncomputable def s45_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s45_h4 (i : Nat) : List Nat := s45_hT4.get [] i
noncomputable def s45_chk4 (j : Nat) : Bool := stOKF true s45_T s45_t 3 0 s45_st3 (s45_st4 j) (s45_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s45_C4 : sp s45_chk4 1 0 := span_ok (by decide +kernel)
theorem s45_I4 : LevelNF true s45_T 4 1 s45_st4 := levelStepF s45_B s45_W s45_I3 s45_C4
theorem s45_L : LowN true s45_R s45_T 5 := lowSearchF s45_B s45_I4 (by omega) (by decide +kernel)

def s46_T : Nat := dup64 0xeee0e8e0eee0e8e0
def s46_R : List Nat := [0, 1, 2, 3, 4]
def s46_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,3,11),(4,9,25)]
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
theorem s46_S0 : SliceN true s46_R s46_T (dup64 0xf0f0f0f0f0f0f0f,5,[3, 0, 1, 4]) := mkSlice (w:=0) s46_B s45_B s45_L (by decide +kernel)
def s46_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f,5,[3,0,1,4])
  | _ => (0,0,[])
theorem s46_Y : ∀ i < 1, SliceN true s46_R s46_T (s46_zAt i) := by
  intro i hi; interval_cases i
  · exact s46_S0
noncomputable def s46_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s46_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s46_cT.get (0,[]) i
noncomputable def s46_cutAt (i : Nat) : CutV := mkCutF true s46_zAt (s46_cAt i)
noncomputable def s46_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s46_permAt (_ : Nat) : List Nat := []
noncomputable def s46_t : FTabs := ⟨1, s46_cutAt, [(5,32),(11,2048),(6,64),(25,33554432),(21,2097152),(26,67108864),(22,4194304),(13,8192)], 0, s46_kwAt, 0, s46_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s46_W : FTabsP true s46_R s46_T s46_t :=
  ⟨cutsGoodF s46_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s46_T (s46_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s46_T (s46_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s46_st4 (_ : Nat) : List Nat := []
theorem s46_I4 : LevelNF true s46_T 4 0 s46_st4 := by intro j hj; omega
noncomputable def s46_stT5 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s46_st5 (i : Nat) : List Nat := getW swAt (s46_stT5.get (0,0) i)
noncomputable def s46_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s46_h5 (i : Nat) : List Nat := s46_hT5.get [] i
noncomputable def s46_chk5 (j : Nat) : Bool := stOKF true s46_T s46_t 4 0 s46_st4 (s46_st5 j) (s46_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s46_C5 : sp s46_chk5 1 0 := span_ok (by decide +kernel)
theorem s46_I5 : LevelNF true s46_T 5 1 s46_st5 := levelStepF s46_B s46_W s46_I4 s46_C5
theorem s46_L : LowN true s46_R s46_T 6 := lowSearchF s46_B s46_I5 (by omega) (by decide +kernel)

def s51_T : Nat := dup64 0xeaeaea00ea88ea00
def s51_R : List Nat := [0, 1, 2, 3, 4, 5]
def s51_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,3,19),(5,17,49)]
theorem s51_B : baseOK s51_T s51_R s51_E = true := by decide +kernel
theorem s51_S0 : SliceN true s51_R s51_T (dup64 0xf0f0f0f0f0f0f0f0,6,[0, 1, 3, 4, 5]) := mkSlice (w:=4) s51_B s46_B s46_L (by decide +kernel)
def s51_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f0,6,[0,1,3,4,5])
  | _ => (0,0,[])
theorem s51_Y : ∀ i < 1, SliceN true s51_R s51_T (s51_zAt i) := by
  intro i hi; interval_cases i
  · exact s51_S0
noncomputable def s51_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s51_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s51_cT.get (0,[]) i
noncomputable def s51_cutAt (i : Nat) : CutV := mkCutF true s51_zAt (s51_cAt i)
noncomputable def s51_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s51_permAt (_ : Nat) : List Nat := []
noncomputable def s51_t : FTabs := ⟨1, s51_cutAt, [(9,512),(14,16384),(19,524288),(49,0x2000000000000),(54,0x40000000000000),(11,2048),(13,8192),(41,0x20000000000),(46,0x400000000000),(23,8388608),(25,33554432),(30,0x40000000),(53,0x20000000000000)], 0, s51_kwAt, 0, s51_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s51_W : FTabsP true s51_R s51_T s51_t :=
  ⟨cutsGoodF s51_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s51_T (s51_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s51_T (s51_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s51_st5 (_ : Nat) : List Nat := []
theorem s51_I5 : LevelNF true s51_T 5 0 s51_st5 := by intro j hj; omega
noncomputable def s51_stT6 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,7)]
noncomputable def s51_st6 (i : Nat) : List Nat := getW swAt (s51_stT6.get (0,0) i)
noncomputable def s51_hT6 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s51_h6 (i : Nat) : List Nat := s51_hT6.get [] i
noncomputable def s51_chk6 (j : Nat) : Bool := stOKF true s51_T s51_t 5 0 s51_st5 (s51_st6 j) (s51_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s51_C6 : sp s51_chk6 1 0 := span_ok (by decide +kernel)
theorem s51_I6 : LevelNF true s51_T 6 1 s51_st6 := levelStepF s51_B s51_W s51_I5 s51_C6
theorem s51_L : LowN true s51_R s51_T 7 := lowSearchF s51_B s51_I6 (by omega) (by decide +kernel)

def s44_T : Nat := dup64 0xeae8ea00eae8ea00
def s44_R : List Nat := [0, 1, 2, 3, 4]
def s44_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,3,19)]
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
theorem s44_S0 : SliceN true s44_R s44_T (dup64 0xff00ff00ff00ff,5,[4, 0, 1, 2]) := mkSlice (w:=0) s44_B s45_B s45_L (by decide +kernel)
def s44_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,5,[4,0,1,2])
  | _ => (0,0,[])
theorem s44_Y : ∀ i < 1, SliceN true s44_R s44_T (s44_zAt i) := by
  intro i hi; interval_cases i
  · exact s44_S0
noncomputable def s44_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s44_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s44_cT.get (0,[]) i
noncomputable def s44_cutAt (i : Nat) : CutV := mkCutF true s44_zAt (s44_cAt i)
noncomputable def s44_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s44_permAt (_ : Nat) : List Nat := []
noncomputable def s44_t : FTabs := ⟨1, s44_cutAt, [(9,512),(14,16384),(19,524288),(21,2097152),(11,2048),(13,8192),(22,4194304),(25,33554432)], 0, s44_kwAt, 0, s44_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s44_W : FTabsP true s44_R s44_T s44_t :=
  ⟨cutsGoodF s44_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s44_T (s44_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s44_T (s44_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s44_st4 (_ : Nat) : List Nat := []
theorem s44_I4 : LevelNF true s44_T 4 0 s44_st4 := by intro j hj; omega
noncomputable def s44_stT5 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s44_st5 (i : Nat) : List Nat := getW swAt (s44_stT5.get (0,0) i)
noncomputable def s44_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s44_h5 (i : Nat) : List Nat := s44_hT5.get [] i
noncomputable def s44_chk5 (j : Nat) : Bool := stOKF true s44_T s44_t 4 0 s44_st4 (s44_st5 j) (s44_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s44_C5 : sp s44_chk5 1 0 := span_ok (by decide +kernel)
theorem s44_I5 : LevelNF true s44_T 5 1 s44_st5 := levelStepF s44_B s44_W s44_I4 s44_C5
theorem s44_L : LowN true s44_R s44_T 6 := lowSearchF s44_B s44_I5 (by omega) (by decide +kernel)

def s35_T : Nat := dup64 0xeae8eae8eae8eae8
def s35_R : List Nat := [0, 1, 2, 3]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
theorem s35_S0 : SliceN true s35_R s35_T (dup64 0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s35_B s34_B s34_L (by decide +kernel)
def s35_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s35_Y : ∀ i < 1, SliceN true s35_R s35_T (s35_zAt i) := by
  intro i hi; interval_cases i
  · exact s35_S0
noncomputable def s35_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s35_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s35_cT.get (0,[]) i
noncomputable def s35_cutAt (i : Nat) : CutV := mkCutF true s35_zAt (s35_cAt i)
noncomputable def s35_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s35_permAt (_ : Nat) : List Nat := []
noncomputable def s35_t : FTabs := ⟨1, s35_cutAt, [(3,8),(5,32),(6,64),(9,512),(14,16384)], 0, s35_kwAt, 0, s35_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_W : FTabsP true s35_R s35_T s35_t :=
  ⟨cutsGoodF s35_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s35_T (s35_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s35_T (s35_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s35_st3 (_ : Nat) : List Nat := []
theorem s35_I3 : LevelNF true s35_T 3 0 s35_st3 := by intro j hj; omega
noncomputable def s35_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s35_st4 (i : Nat) : List Nat := getW swAt (s35_stT4.get (0,0) i)
noncomputable def s35_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s35_h4 (i : Nat) : List Nat := s35_hT4.get [] i
noncomputable def s35_chk4 (j : Nat) : Bool := stOKF true s35_T s35_t 3 0 s35_st3 (s35_st4 j) (s35_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s35_C4 : sp s35_chk4 1 0 := span_ok (by decide +kernel)
theorem s35_I4 : LevelNF true s35_T 4 1 s35_st4 := levelStepF s35_B s35_W s35_I3 s35_C4
theorem s35_L : LowN true s35_R s35_T 5 := lowSearchF s35_B s35_I4 (by omega) (by decide +kernel)

def s38_T : Nat := dup64 0xeac8e8c8eac8e8c8
def s38_R : List Nat := [0, 1, 2, 3, 4]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13),(4,9,25)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
theorem s38_S0 : SliceN true s38_R s38_T (dup64 0xff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) s38_B s35_B s35_L (by decide +kernel)
def s38_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff00,5,[0,1,2,4])
  | _ => (0,0,[])
theorem s38_Y : ∀ i < 1, SliceN true s38_R s38_T (s38_zAt i) := by
  intro i hi; interval_cases i
  · exact s38_S0
noncomputable def s38_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s38_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s38_cT.get (0,[]) i
noncomputable def s38_cutAt (i : Nat) : CutV := mkCutF true s38_zAt (s38_cAt i)
noncomputable def s38_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s38_permAt (_ : Nat) : List Nat := []
noncomputable def s38_t : FTabs := ⟨1, s38_cutAt, [(3,8),(13,8192),(6,64),(25,33554432),(11,2048),(19,524288),(22,4194304)], 0, s38_kwAt, 0, s38_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s38_W : FTabsP true s38_R s38_T s38_t :=
  ⟨cutsGoodF s38_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s38_T (s38_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s38_T (s38_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s38_st4 (_ : Nat) : List Nat := []
theorem s38_I4 : LevelNF true s38_T 4 0 s38_st4 := by intro j hj; omega
noncomputable def s38_stT5 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s38_st5 (i : Nat) : List Nat := getW swAt (s38_stT5.get (0,0) i)
noncomputable def s38_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s38_h5 (i : Nat) : List Nat := s38_hT5.get [] i
noncomputable def s38_chk5 (j : Nat) : Bool := stOKF true s38_T s38_t 4 0 s38_st4 (s38_st5 j) (s38_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s38_C5 : sp s38_chk5 1 0 := span_ok (by decide +kernel)
theorem s38_I5 : LevelNF true s38_T 5 1 s38_st5 := levelStepF s38_B s38_W s38_I4 s38_C5
theorem s38_L : LowN true s38_R s38_T 6 := lowSearchF s38_B s38_I5 (by omega) (by decide +kernel)

def s49_T : Nat := dup64 0xeac8e0c0ea00a000
def s49_R : List Nat := [0, 1, 2, 3, 4, 5]
def s49_E : List (Nat × Nat × Nat) := [(0,12,13),(1,28,30),(2,9,13),(3,5,13),(4,9,25),(5,6,38)]
theorem s49_B : baseOK s49_T s49_R s49_E = true := by decide +kernel
theorem s49_S0 : SliceN true s49_R s49_T (dup64 0xcccccccccccccccc,6,[2, 0, 4, 5, 3]) := mkSlice (w:=2) s49_B s44_B s44_L (by decide +kernel)
theorem s49_S1 : SliceN true s49_R s49_T (dup64 0xffff0000ffff0000,5,[1, 0, 3, 2, 5]) := mkSlice (w:=16) s49_B s23_B s23_L (by decide +kernel)
theorem s49_S2 : SliceN true s49_R s49_T (dup64 0xf0f0f0f0f0f0f0f0,5,[1, 3, 0, 5, 4]) := mkSlice (w:=4) s49_B s15_B s15_L (by decide +kernel)
theorem s49_S3 : SliceN true s49_R s49_T (dup64 0xff00ff00ff00ff00,6,[2, 0, 4, 1, 5]) := mkSlice (w:=8) s49_B s38_B s38_L (by decide +kernel)
theorem s49_S4 : SliceN true s49_R s49_T (dup64 0xffffffff,6,[3, 0, 2, 4, 1]) := mkSlice (w:=0) s49_B s50_B s50_L (by decide +kernel)
theorem s49_S5 : SliceN true s49_R s49_T (dup64 0xf0f00000f0f00000,4,[1, 3, 0, 5]) := mkSlice (w:=20) s49_B s17_B s17_L (by decide +kernel)
def s49_zAt : Nat → SliceD
  | 0 => (dup64 0xcccccccccccccccc,6,[2,0,4,5,3])
  | 1 => (dup64 0xffff0000ffff0000,5,[1,0,3,2,5])
  | 2 => (dup64 0xf0f0f0f0f0f0f0f0,5,[1,3,0,5,4])
  | 3 => (dup64 0xff00ff00ff00ff00,6,[2,0,4,1,5])
  | 4 => (dup64 0xffffffff,6,[3,0,2,4,1])
  | 5 => (dup64 0xf0f00000f0f00000,4,[1,3,0,5])
  | _ => (0,0,[])
theorem s49_Y : ∀ i < 6, SliceN true s49_R s49_T (s49_zAt i) := by
  intro i hi; interval_cases i
  · exact s49_S0
  · exact s49_S1
  · exact s49_S2
  · exact s49_S3
  · exact s49_S4
  · exact s49_S5
noncomputable def s49_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
noncomputable def s49_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s49_cT.get (0,[]) i
noncomputable def s49_cutAt (i : Nat) : CutV := mkCutF true s49_zAt (s49_cAt i)
noncomputable def s49_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s49_permAt : Nat → List Nat
  | 0 => []
  | _ => []
noncomputable def s49_t : FTabs := ⟨6, s49_cutAt, [(13,8192),(25,33554432),(30,0x40000000),(38,0x4000000000),(15,32768),(51,0x8000000000000),(39,0x8000000000),(27,0x8000000),(45,0x200000000000),(46,0x400000000000),(54,0x40000000000000)], 0, s49_kwAt, 1, s49_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s49_W : FTabsP true s49_R s49_T s49_t :=
  ⟨cutsGoodF s49_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s49_T (s49_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s49_T (s49_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s49_st4 (_ : Nat) : List Nat := []
theorem s49_I4 : LevelNF true s49_T 4 0 s49_st4 := by intro j hj; omega
noncomputable def s49_stT5 : BTree (Nat × Nat) := 
  TL [(0x4003002001010,7),(0x5004002001011,7)]
noncomputable def s49_st5 (i : Nat) : List Nat := getW swAt (s49_stT5.get (0,0) i)
noncomputable def s49_hT5 : BTree (List Nat) := 
  TL [[],[]]
noncomputable def s49_h5 (i : Nat) : List Nat := s49_hT5.get [] i
noncomputable def s49_chk5 (j : Nat) : Bool := stOKF true s49_T s49_t 4 0 s49_st4 (s49_st5 j) (s49_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s49_C5 : sp s49_chk5 2 0 := span_ok (by decide +kernel)
theorem s49_I5 : LevelNF true s49_T 5 2 s49_st5 := levelStepF s49_B s49_W s49_I4 s49_C5
noncomputable def s49_stT6 : BTree (Nat × Nat) := 
  TL [(0x4003002001012,28677),(0x4003002001013,28677),(0x4003002001014,28677),(0x4003002001015,28677)]
noncomputable def s49_st6 (i : Nat) : List Nat := getW swAt (s49_stT6.get (0,0) i)
noncomputable def s49_hT6 : BTree (List Nat) := 
  TL [[2,10243076],[],[3,10245122],[]]
noncomputable def s49_h6 (i : Nat) : List Nat := s49_hT6.get [] i
noncomputable def s49_chk6 (j : Nat) : Bool := stOKF true s49_T s49_t 5 2 s49_st5 (s49_st6 j) (s49_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s49_C6 : sp s49_chk6 4 0 := span_ok (by decide +kernel)
theorem s49_I6 : LevelNF true s49_T 6 4 s49_st6 := levelStepF s49_B s49_W s49_I5 s49_C6
noncomputable def s49_stT7 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,7)]
noncomputable def s49_st7 (i : Nat) : List Nat := getW swAt (s49_stT7.get (0,0) i)
noncomputable def s49_hT7 : BTree (List Nat) := 
  TL [[0x1002003005004001,6,0x2714d0409c4841,0x2718d0c09c5843]]
noncomputable def s49_h7 (i : Nat) : List Nat := s49_hT7.get [] i
noncomputable def s49_chk7 (j : Nat) : Bool := stOKF true s49_T s49_t 6 4 s49_st6 (s49_st7 j) (s49_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s49_C7 : sp s49_chk7 1 0 := span_ok (by decide +kernel)
theorem s49_I7 : LevelNF true s49_T 7 1 s49_st7 := levelStepF s49_B s49_W s49_I6 s49_C7
theorem s49_L : LowN true s49_R s49_T 8 := lowSearchF s49_B s49_I7 (by omega) (by decide +kernel)

def s39_T : Nat := dup64 0xeaeaea88eaeaea88
def s39_R : List Nat := [0, 1, 2, 3, 4]
def s39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,1,9),(4,1,17)]
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
theorem s39_S0 : SliceN true s39_R s39_T (dup64 0xf0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) s39_B s36_B s36_L (by decide +kernel)
def s39_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f0,5,[0,1,3,4])
  | _ => (0,0,[])
theorem s39_Y : ∀ i < 1, SliceN true s39_R s39_T (s39_zAt i) := by
  intro i hi; interval_cases i
  · exact s39_S0
noncomputable def s39_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s39_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s39_cT.get (0,[]) i
noncomputable def s39_cutAt (i : Nat) : CutV := mkCutF true s39_zAt (s39_cAt i)
noncomputable def s39_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s39_permAt (_ : Nat) : List Nat := []
noncomputable def s39_t : FTabs := ⟨1, s39_cutAt, [(3,8),(14,16384),(9,512),(17,131072),(22,4194304),(7,128),(13,8192),(21,2097152)], 0, s39_kwAt, 0, s39_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s39_W : FTabsP true s39_R s39_T s39_t :=
  ⟨cutsGoodF s39_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s39_T (s39_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s39_T (s39_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s39_st4 (_ : Nat) : List Nat := []
theorem s39_I4 : LevelNF true s39_T 4 0 s39_st4 := by intro j hj; omega
noncomputable def s39_stT5 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s39_st5 (i : Nat) : List Nat := getW swAt (s39_stT5.get (0,0) i)
noncomputable def s39_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s39_h5 (i : Nat) : List Nat := s39_hT5.get [] i
noncomputable def s39_chk5 (j : Nat) : Bool := stOKF true s39_T s39_t 4 0 s39_st4 (s39_st5 j) (s39_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s39_C5 : sp s39_chk5 1 0 := span_ok (by decide +kernel)
theorem s39_I5 : LevelNF true s39_T 5 1 s39_st5 := levelStepF s39_B s39_W s39_I4 s39_C5
theorem s39_L : LowN true s39_R s39_T 6 := lowSearchF s39_B s39_I5 (by omega) (by decide +kernel)

def s0_T : Nat := mk128 0xfca8a8a8ec88a888 0xfca8a0a0ec00a000
def s0_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def s0_E : List (Nat × Nat × Nat) := [(0,12,13),(1,24,26),(2,9,13),(3,5,13),(4,10,26),(5,5,37),(6,3,67)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
theorem s0_S0 : SliceN true s0_R s0_T (0x3333333333333333,6,[2, 0, 3, 5, 4]) := mkSlice (w:=0) s0_B s50_B s50_L (by decide +kernel)
theorem s0_S1 : SliceN true s0_R s0_T (dup64 0xcccccccccccccccc,7,[0, 3, 4, 6, 5, 2]) := mkSlice (w:=2) s0_B s22_B s22_L (by decide +kernel)
theorem s0_S2 : SliceN true s0_R s0_T (dup64 0xf0f0f0f0f0f0f0f0,8,[0, 3, 4, 5, 1, 6]) := mkSlice (w:=4) s0_B s30_B s30_L (by decide +kernel)
theorem s0_S3 : SliceN true s0_R s0_T (dup64 0xff00ff00ff00ff00,7,[0, 4, 1, 2, 5, 6]) := mkSlice (w:=8) s0_B s40_B s40_L (by decide +kernel)
theorem s0_S4 : SliceN true s0_R s0_T (dup64 0xf0f0f0f0f0f0f0f,6,[1, 0, 4, 3, 6, 5]) := mkSlice (w:=0) s0_B s25_B s25_L (by decide +kernel)
theorem s0_S5 : SliceN true s0_R s0_T (dup64 0xaaaaaaaaaaaaaaaa,6,[1, 2, 3, 5, 6, 4]) := mkSlice (w:=1) s0_B s1_B s1_L (by decide +kernel)
theorem s0_S6 : SliceN true s0_R s0_T (dup64 0xff00ff00ff00ff,6,[0, 1, 5, 2, 6, 4]) := mkSlice (w:=0) s0_B s25_B s25_L (by decide +kernel)
theorem s0_S7 : SliceN true s0_R s0_T (dup64 0xffff0000ffff0000,8,[3, 0, 1, 2, 5, 6]) := mkSlice (w:=16) s0_B s43_B s43_L (by decide +kernel)
theorem s0_S8 : SliceN true s0_R s0_T (dup64 0xff000000ff0000,5,[0, 1, 5, 2, 6]) := mkSlice (w:=16) s0_B s29_B s29_L (by decide +kernel)
theorem s0_S9 : SliceN true s0_R s0_T (dup64 0xffffffff00000000,6,[0, 4, 3, 2, 1, 6]) := mkSlice (w:=32) s0_B s48_B s48_L (by decide +kernel)
theorem s0_S10 : SliceN true s0_R s0_T (dup64 0xaa00aa00aa00aa,5,[1, 5, 2, 6, 4]) := mkSlice (w:=1) s0_B s15_B s15_L (by decide +kernel)
theorem s0_S11 : SliceN true s0_R s0_T (dup64 0xcccccccc00000000,5,[0, 4, 3, 2, 6]) := mkSlice (w:=34) s0_B s24_B s24_L (by decide +kernel)
theorem s0_S12 : SliceN true s0_R s0_T (dup64 0xffffffff,7,[0, 1, 3, 4, 2, 6]) := mkSlice (w:=0) s0_B s47_B s47_L (by decide +kernel)
theorem s0_S13 : SliceN true s0_R s0_T (mk128 0xffffffffffffffff 0,7,[0, 3, 4, 1, 2, 5]) := mkSlice (w:=64) s0_B s51_B s51_L (by decide +kernel)
theorem s0_S14 : SliceN true s0_R s0_T (0xffffffffffffffff,8,[0, 4, 3, 2, 5, 1]) := mkSlice (w:=0) s0_B s49_B s49_L (by decide +kernel)
theorem s0_S15 : SliceN true s0_R s0_T (mk128 0xffffffff 0,6,[0, 1, 3, 4, 2]) := mkSlice (w:=64) s0_B s37_B s37_L (by decide +kernel)
theorem s0_S16 : SliceN true s0_R s0_T (0xcccccccccccccccc,5,[0, 3, 4, 5, 2]) := mkSlice (w:=2) s0_B s23_B s23_L (by decide +kernel)
theorem s0_S17 : SliceN true s0_R s0_T (dup64 0xffff0000,6,[1, 3, 0, 2, 6]) := mkSlice (w:=16) s0_B s37_B s37_L (by decide +kernel)
theorem s0_S18 : SliceN true s0_R s0_T (dup64 0xaaaaaaaa,5,[1, 3, 2, 6, 4]) := mkSlice (w:=1) s0_B s15_B s15_L (by decide +kernel)
theorem s0_S19 : SliceN true s0_R s0_T (mk128 0x3333333333333333 0,6,[2, 0, 3, 5, 4]) := mkSlice (w:=64) s0_B s50_B s50_L (by decide +kernel)
theorem s0_S20 : SliceN true s0_R s0_T (mk128 0xf0f0f0f0f0f0f0f0 0,6,[0, 3, 4, 1, 5]) := mkSlice (w:=68) s0_B s39_B s39_L (by decide +kernel)
theorem s0_S21 : SliceN true s0_R s0_T (mk128 0xffff0000ffff0000 0,6,[0, 3, 1, 2, 5]) := mkSlice (w:=80) s0_B s46_B s46_L (by decide +kernel)
theorem s0_S22 : SliceN true s0_R s0_T (mk128 0xff00ff00ff00ff00 0,5,[0, 4, 1, 2, 5]) := mkSlice (w:=72) s0_B s41_B s41_L (by decide +kernel)
def s0_zAt : Nat → SliceD
  | 0 => (0x3333333333333333,6,[2,0,3,5,4])
  | 1 => (dup64 0xcccccccccccccccc,7,[0,3,4,6,5,2])
  | 2 => (dup64 0xf0f0f0f0f0f0f0f0,8,[0,3,4,5,1,6])
  | 3 => (dup64 0xff00ff00ff00ff00,7,[0,4,1,2,5,6])
  | 4 => (dup64 0xf0f0f0f0f0f0f0f,6,[1,0,4,3,6,5])
  | 5 => (dup64 0xaaaaaaaaaaaaaaaa,6,[1,2,3,5,6,4])
  | 6 => (dup64 0xff00ff00ff00ff,6,[0,1,5,2,6,4])
  | 7 => (dup64 0xffff0000ffff0000,8,[3,0,1,2,5,6])
  | 8 => (dup64 0xff000000ff0000,5,[0,1,5,2,6])
  | 9 => (dup64 0xffffffff00000000,6,[0,4,3,2,1,6])
  | 10 => (dup64 0xaa00aa00aa00aa,5,[1,5,2,6,4])
  | 11 => (dup64 0xcccccccc00000000,5,[0,4,3,2,6])
  | 12 => (dup64 0xffffffff,7,[0,1,3,4,2,6])
  | 13 => (mk128 0xffffffffffffffff 0,7,[0,3,4,1,2,5])
  | 14 => (0xffffffffffffffff,8,[0,4,3,2,5,1])
  | 15 => (mk128 0xffffffff 0,6,[0,1,3,4,2])
  | 16 => (0xcccccccccccccccc,5,[0,3,4,5,2])
  | 17 => (dup64 0xffff0000,6,[1,3,0,2,6])
  | 18 => (dup64 0xaaaaaaaa,5,[1,3,2,6,4])
  | 19 => (mk128 0x3333333333333333 0,6,[2,0,3,5,4])
  | 20 => (mk128 0xf0f0f0f0f0f0f0f0 0,6,[0,3,4,1,5])
  | 21 => (mk128 0xffff0000ffff0000 0,6,[0,3,1,2,5])
  | 22 => (mk128 0xff00ff00ff00ff00 0,5,[0,4,1,2,5])
  | _ => (0,0,[])
theorem s0_Y : ∀ i < 23, SliceN true s0_R s0_T (s0_zAt i) := by
  intro i hi; interval_cases i
  · exact s0_S0
  · exact s0_S1
  · exact s0_S2
  · exact s0_S3
  · exact s0_S4
  · exact s0_S5
  · exact s0_S6
  · exact s0_S7
  · exact s0_S8
  · exact s0_S9
  · exact s0_S10
  · exact s0_S11
  · exact s0_S12
  · exact s0_S13
  · exact s0_S14
  · exact s0_S15
  · exact s0_S16
  · exact s0_S17
  · exact s0_S18
  · exact s0_S19
  · exact s0_S20
  · exact s0_S21
  · exact s0_S22
noncomputable def s0_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]) (
  TL [(14,[(3,0,2)]),(16,[]),(17,[]),(18,[]),(14,[]),(19,[]),(20,[]),(21,[])])) (TN (
  TL [(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[(0,0,2)]),(15,[])]) (
  TL [(22,[])]))
noncomputable def s0_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s0_cT.get (0,[]) i
noncomputable def s0_cutAt (i : Nat) : CutV := mkCutF true s0_zAt (s0_cAt i)
noncomputable def s0_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s0_permAt : Nat → List Nat
  | 0 => []
  | _ => []
noncomputable def s0_t : FTabs := ⟨25, s0_cutAt, [(13,8192),(26,67108864),(37,0x2000000000),(67,mk128 8 0),(51,0x8000000000000),(60,0x1000000000000000),(27,0x8000000),(15,32768),(39,0x8000000000),(30,0x40000000),(75,mk128 2048 0),(58,0x400000000000000),(99,mk128 0x800000000 0),(29,0x20000000),(71,mk128 128 0),(77,mk128 8192 0),(83,mk128 524288 0),(90,mk128 67108864 0),(101,mk128 0x2000000000 0),(45,0x200000000000),(122,mk128 0x400000000000000 0),(124,mk128 0x1000000000000000 0)], 0, s0_kwAt, 1, s0_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_W : FTabsP true s0_R s0_T s0_t :=
  ⟨cutsGoodF s0_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s0_T (s0_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s0_T (s0_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s0_st6 (_ : Nat) : List Nat := []
theorem s0_I6 : LevelNF true s0_T 6 0 s0_st6 := by intro j hj; omega
noncomputable def s0_stT7 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,94230),(0x3002001019018,0x7005004),(0x300200101a018,0x7005004),(0x500401b002001,94215),(0x400300200101c,28677)]
noncomputable def s0_st7 (i : Nat) : List Nat := getW swAt (s0_stT7.get (0,0) i)
noncomputable def s0_hT7 : BTree (List Nat) := 
  TL [[0x900700a00c00b],[65548],[4114],[0xb00a00c006],[73729]]
noncomputable def s0_h7 (i : Nat) : List Nat := s0_hT7.get [] i
noncomputable def s0_chk7 (j : Nat) : Bool := stOKF true s0_T s0_t 6 0 s0_st6 (s0_st7 j) (s0_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C7 : sp s0_chk7 5 0 := span_ok (by decide +kernel)
theorem s0_I7 : LevelNF true s0_T 7 5 s0_st7 := levelStepF s0_B s0_W s0_I6 s0_C7
noncomputable def s0_stT8 : BTree (Nat × Nat) := 
  TL [(0x4003002001019,0x17007005),(0x400300200101a,0x17007005),(0x5004003002001,0x1701d007),(0x400300200101e,0x17007005),(0x400300200101f,28677),(0x4003002001018,28677),(0x4003002001020,0x17007005)]
noncomputable def s0_st8 (i : Nat) : List Nat := getW swAt (s0_stT8.get (0,0) i)
noncomputable def s0_hT8 : BTree (List Nat) := 
  TL [[0x1002006001007004,0x100a009008003005,0xf00b00e00d,0x2714a4409c4a05],[0x1005002001004006,0x100d00a009008003,0x701100e,10246801],[0x100c00200100a006,0x100400700b003005,57363,10248464],[0x100c00600100d00a,0x1004007003005002,0xb01400e013008],[0x101601000b00e001,0x6018017],[0x19018017010001,0x271412009c6bc0,10246984],[0x100600100b004007,0x1009008003005002,49166]]
noncomputable def s0_h8 (i : Nat) : List Nat := s0_hT8.get [] i
noncomputable def s0_chk8 (j : Nat) : Bool := stOKF true s0_T s0_t 7 5 s0_st7 (s0_st8 j) (s0_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C8 : sp s0_chk8 7 0 := span_ok (by decide +kernel)
theorem s0_I8 : LevelNF true s0_T 8 7 s0_st8 := levelStepF s0_B s0_W s0_I7 s0_C8
noncomputable def s0_stT9 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,94215)]
noncomputable def s0_st9 (i : Nat) : List Nat := getW swAt (s0_stT9.get (0,0) i)
noncomputable def s0_hT9 : BTree (List Nat) := 
  TL [[0x1004008003002001,0xe01500d,0x2714d0809c4842,0x271891009c5944,0x271ca2809c6a85,10254928]]
noncomputable def s0_h9 (i : Nat) : List Nat := s0_hT9.get [] i
noncomputable def s0_chk9 (j : Nat) : Bool := stOKF true s0_T s0_t 8 7 s0_st8 (s0_st9 j) (s0_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C9 : sp s0_chk9 1 0 := span_ok (by decide +kernel)
theorem s0_I9 : LevelNF true s0_T 9 1 s0_st9 := levelStepF s0_B s0_W s0_I8 s0_C9
theorem s0_L : LowN true s0_R s0_T 10 := lowSearchF s0_B s0_I9 (by omega) (by decide +kernel)

def s102_T : Nat := dup64 0xa8808880a8808880
def s102_R : List Nat := [0, 1, 2, 3, 4]
def s102_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,13,29)]
theorem s102_B : baseOK s102_T s102_R s102_E = true := by decide +kernel
theorem s102_L : LowN false s102_R s102_T 6 := lower_down s50_L

def s82_T : Nat := dup64 0xeaeaea88eac8ea88
def s82_R : List Nat := [0, 1, 2, 3, 4, 5]
def s82_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,1,9),(4,6,22),(5,17,49)]
theorem s82_B : baseOK s82_T s82_R s82_E = true := by decide +kernel
theorem s82_L : LowN false s82_R s82_T 8 := lower_down s30_L

def s92_T : Nat := dup64 0xeee0eae0eec0eac0
def s92_R : List Nat := [0, 1, 2, 3, 4, 5]
def s92_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,10,26),(5,5,37)]
theorem s92_B : baseOK s92_T s92_R s92_E = true := by decide +kernel
theorem s92_L : LowN false s92_R s92_T 7 := lower_down s40_L

def s95_T : Nat := dup64 0xeee0e8e0eee0a8a0
def s95_R : List Nat := [0, 1, 2, 3, 4, 5]
def s95_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,6,22),(5,6,38)]
theorem s95_B : baseOK s95_T s95_R s95_E = true := by decide +kernel
theorem s95_L : LowN false s95_R s95_T 8 := lower_down s43_L

def s74_T : Nat := dup64 0xeaeaeac8eae0eac0
def s74_R : List Nat := [0, 1, 2, 3, 4, 5]
def s74_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21),(5,3,35)]
theorem s74_B : baseOK s74_T s74_R s74_E = true := by decide +kernel
theorem s74_L : LowN false s74_R s74_T 7 := lower_down s22_L

def s99_T : Nat := dup64 0xe8a8c888e0a0c000
def s99_R : List Nat := [0, 1, 2, 3, 4, 5]
def s99_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21),(5,3,35)]
theorem s99_B : baseOK s99_T s99_R s99_E = true := by decide +kernel
theorem s99_L : LowN false s99_R s99_T 7 := lower_down s47_L

def s77_T : Nat := dup64 0xa888a080a888a000
def s77_R : List Nat := [0, 1, 2, 3, 4, 5]
def s77_E : List (Nat × Nat × Nat) := [(0,12,13),(1,17,19),(2,9,13),(3,5,13),(4,3,19),(5,7,39)]
theorem s77_B : baseOK s77_T s77_R s77_E = true := by decide +kernel
theorem s77_L : LowN false s77_R s77_T 6 := lower_down s25_L

def s100_T : Nat := dup64 0xeaeaea00eac8ea00
def s100_R : List Nat := [0, 1, 2, 3, 4, 5]
def s100_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,3,19),(5,17,49)]
theorem s100_B : baseOK s100_T s100_R s100_E = true := by decide +kernel
theorem s100_L : LowN false s100_R s100_T 6 := lower_down s48_L

def s97_T : Nat := dup64 0xa880a880a880a880
def s97_R : List Nat := [0, 1, 2, 3]
def s97_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s97_B : baseOK s97_T s97_R s97_E = true := by decide +kernel
theorem s97_L : LowN false s97_R s97_T 5 := lower_down s45_L

def s101_T : Nat := dup64 0xeac8e0c0ea00a000
def s101_R : List Nat := [0, 1, 2, 3, 4, 5]
def s101_E : List (Nat × Nat × Nat) := [(0,12,13),(1,28,30),(2,9,13),(3,5,13),(4,9,25),(5,6,38)]
theorem s101_B : baseOK s101_T s101_R s101_E = true := by decide +kernel
theorem s101_L : LowN false s101_R s101_T 8 := lower_down s49_L

def s85_T : Nat := dup64 0xe8a8e8a8e8a8e8a8
def s85_R : List Nat := [0, 1, 2, 3]
def s85_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s85_B : baseOK s85_T s85_R s85_E = true := by decide +kernel
theorem s85_L : LowN false s85_R s85_T 5 := lower_down s33_L

def s67_T : Nat := dup64 0xeac8eac0eac8eac0
def s67_R : List Nat := [0, 1, 2, 3, 4]
def s67_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem s67_B : baseOK s67_T s67_R s67_E = true := by decide +kernel
theorem s67_L : LowN false s67_R s67_T 5 := lower_down s15_L

def s21_T : Nat := dup64 0xeeeaeee0eeeaeee0
def s21_R : List Nat := [0, 1, 2, 3, 4]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
theorem s21_S0 : SliceN true s21_R s21_T (dup64 0xf0f0f0f0f0f0f0f,4,[0, 3, 1, 4]) := mkSlice (w:=0) s21_B s17_B s17_L (by decide +kernel)
def s21_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f,4,[0,3,1,4])
  | _ => (0,0,[])
theorem s21_Y : ∀ i < 1, SliceN true s21_R s21_T (s21_zAt i) := by
  intro i hi; interval_cases i
  · exact s21_S0
noncomputable def s21_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s21_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s21_cT.get (0,[]) i
noncomputable def s21_cutAt (i : Nat) : CutV := mkCutF true s21_zAt (s21_cAt i)
noncomputable def s21_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s21_permAt (_ : Nat) : List Nat := []
noncomputable def s21_t : FTabs := ⟨1, s21_cutAt, [(5,32),(6,64),(9,512),(17,131072),(10,1024)], 0, s21_kwAt, 0, s21_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s21_W : FTabsP true s21_R s21_T s21_t :=
  ⟨cutsGoodF s21_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s21_T (s21_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s21_T (s21_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s21_st3 (_ : Nat) : List Nat := []
theorem s21_I3 : LevelNF true s21_T 3 0 s21_st3 := by intro j hj; omega
noncomputable def s21_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s21_st4 (i : Nat) : List Nat := getW swAt (s21_stT4.get (0,0) i)
noncomputable def s21_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s21_h4 (i : Nat) : List Nat := s21_hT4.get [] i
noncomputable def s21_chk4 (j : Nat) : Bool := stOKF true s21_T s21_t 3 0 s21_st3 (s21_st4 j) (s21_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s21_C4 : sp s21_chk4 1 0 := span_ok (by decide +kernel)
theorem s21_I4 : LevelNF true s21_T 4 1 s21_st4 := levelStepF s21_B s21_W s21_I3 s21_C4
theorem s21_L : LowN true s21_R s21_T 5 := lowSearchF s21_B s21_I4 (by omega) (by decide +kernel)

def s73_T : Nat := dup64 0xeeeaeee0eeeaeee0
def s73_R : List Nat := [0, 1, 2, 3, 4]
def s73_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
theorem s73_B : baseOK s73_T s73_R s73_E = true := by decide +kernel
theorem s73_L : LowN false s73_R s73_T 5 := lower_down s21_L

def s76_T : Nat := dup64 0xeaeaeac8eaeaeac8
def s76_R : List Nat := [0, 1, 2, 3, 4]
def s76_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s76_B : baseOK s76_T s76_R s76_E = true := by decide +kernel
theorem s76_L : LowN false s76_R s76_T 5 := lower_down s24_L

def s103_T : Nat := dup64 0xeaeaea00ea88ea00
def s103_R : List Nat := [0, 1, 2, 3, 4, 5]
def s103_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,3,19),(5,17,49)]
theorem s103_B : baseOK s103_T s103_R s103_E = true := by decide +kernel
theorem s103_L : LowN false s103_R s103_T 7 := lower_down s51_L

def s84_T : Nat := dup64 0xeee8eae8eee8eae8
def s84_R : List Nat := [0, 1, 2, 3, 4]
def s84_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,10,26)]
theorem s84_B : baseOK s84_T s84_R s84_E = true := by decide +kernel
theorem s84_L : LowN false s84_R s84_T 7 := lower_down s32_L

def s81_T : Nat := dup64 0xa888a080a888a080
def s81_R : List Nat := [0, 1, 2, 3, 4]
def s81_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s81_B : baseOK s81_T s81_R s81_E = true := by decide +kernel
theorem s81_L : LowN false s81_R s81_T 5 := lower_down s29_L

def s89_T : Nat := dup64 0xe8a8c888e8a8c888
def s89_R : List Nat := [0, 1, 2, 3, 4]
def s89_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21)]
theorem s89_B : baseOK s89_T s89_R s89_E = true := by decide +kernel
theorem s89_L : LowN false s89_R s89_T 6 := lower_down s37_L

def s75_T : Nat := dup64 0xeac8e0c0eac8e0c0
def s75_R : List Nat := [0, 1, 2, 3, 4]
def s75_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,5,13),(4,3,19)]
theorem s75_B : baseOK s75_T s75_R s75_E = true := by decide +kernel
theorem s75_L : LowN false s75_R s75_T 5 := lower_down s23_L

def s91_T : Nat := dup64 0xeaeaea88eaeaea88
def s91_R : List Nat := [0, 1, 2, 3, 4]
def s91_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,1,9),(4,1,17)]
theorem s91_B : baseOK s91_T s91_R s91_E = true := by decide +kernel
theorem s91_L : LowN false s91_R s91_T 6 := lower_down s39_L

def s87_T : Nat := dup64 0xeae8eae8eae8eae8
def s87_R : List Nat := [0, 1, 2, 3]
def s87_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s87_B : baseOK s87_T s87_R s87_E = true := by decide +kernel
theorem s87_L : LowN false s87_R s87_T 5 := lower_down s35_L

def s69_T : Nat := dup64 0xeac8eac8eac8eac8
def s69_R : List Nat := [0, 1, 2, 3]
def s69_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s69_B : baseOK s69_T s69_R s69_E = true := by decide +kernel
theorem s69_L : LowN false s69_R s69_T 4 := lower_down s17_L

def s93_T : Nat := dup64 0xeee0eae0eee0eae0
def s93_R : List Nat := [0, 1, 2, 3, 4]
def s93_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,10,26)]
theorem s93_B : baseOK s93_T s93_R s93_E = true := by decide +kernel
theorem s93_L : LowN false s93_R s93_T 5 := lower_down s41_L

def s86_T : Nat := dup64 0xe8e8e8e8e8e8e8e8
def s86_R : List Nat := [0, 1, 2]
def s86_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s86_B : baseOK s86_T s86_R s86_E = true := by decide +kernel
theorem s86_L : LowN false s86_R s86_T 4 := lower_down s34_L

def s52_T : Nat := mk128 0xfca8a8a8ec88a888 0xfca8a0a0ec00a000
def s52_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def s52_E : List (Nat × Nat × Nat) := [(0,12,13),(1,24,26),(2,9,13),(3,5,13),(4,10,26),(5,5,37),(6,3,67)]
theorem s52_B : baseOK s52_T s52_R s52_E = true := by decide +kernel
theorem s52_S0 : SliceN false s52_R s52_T (0x3333333333333333,6,[2, 0, 3, 5, 4]) := mkSlice (w:=0) s52_B s102_B s102_L (by decide +kernel)
theorem s52_S1 : SliceN false s52_R s52_T (dup64 0xf0f0f0f0f0f0f0f0,8,[0, 3, 4, 5, 1, 6]) := mkSlice (w:=4) s52_B s82_B s82_L (by decide +kernel)
theorem s52_S2 : SliceN false s52_R s52_T (dup64 0xff00ff00ff00ff00,7,[0, 4, 1, 2, 5, 6]) := mkSlice (w:=8) s52_B s92_B s92_L (by decide +kernel)
theorem s52_S3 : SliceN false s52_R s52_T (dup64 0xffff0000ffff0000,8,[3, 0, 1, 2, 5, 6]) := mkSlice (w:=16) s52_B s95_B s95_L (by decide +kernel)
theorem s52_S4 : SliceN false s52_R s52_T (dup64 0xcccccccccccccccc,7,[0, 3, 4, 6, 5, 2]) := mkSlice (w:=2) s52_B s74_B s74_L (by decide +kernel)
theorem s52_S5 : SliceN false s52_R s52_T (dup64 0xffffffff,7,[0, 1, 3, 4, 2, 6]) := mkSlice (w:=0) s52_B s99_B s99_L (by decide +kernel)
theorem s52_S6 : SliceN false s52_R s52_T (dup64 0xf0f0f0f0f0f0f0f,6,[1, 0, 4, 3, 6, 5]) := mkSlice (w:=0) s52_B s77_B s77_L (by decide +kernel)
theorem s52_S7 : SliceN false s52_R s52_T (dup64 0xffffffff00000000,6,[0, 4, 3, 2, 1, 6]) := mkSlice (w:=32) s52_B s100_B s100_L (by decide +kernel)
theorem s52_S8 : SliceN false s52_R s52_T (dup64 0xff00ff00ff00ff,6,[0, 1, 5, 2, 6, 4]) := mkSlice (w:=0) s52_B s77_B s77_L (by decide +kernel)
theorem s52_S9 : SliceN false s52_R s52_T (0x3333000033330000,5,[2, 0, 3, 5]) := mkSlice (w:=16) s52_B s97_B s97_L (by decide +kernel)
theorem s52_S10 : SliceN false s52_R s52_T (0xffffffffffffffff,8,[0, 4, 3, 2, 5, 1]) := mkSlice (w:=0) s52_B s101_B s101_L (by decide +kernel)
theorem s52_S11 : SliceN false s52_R s52_T (0x3030303030303030,5,[0, 3, 5, 4]) := mkSlice (w:=4) s52_B s85_B s85_L (by decide +kernel)
theorem s52_S12 : SliceN false s52_R s52_T (dup64 0xc0c0c0c0c0c0c0c,5,[0, 4, 3, 6, 5]) := mkSlice (w:=2) s52_B s67_B s67_L (by decide +kernel)
theorem s52_S13 : SliceN false s52_R s52_T (dup64 0xaa00aa00aa00aa,5,[1, 5, 2, 6, 4]) := mkSlice (w:=1) s52_B s67_B s67_L (by decide +kernel)
theorem s52_S14 : SliceN false s52_R s52_T (dup64 0xaaaa0000aaaa0000,5,[1, 2, 3, 5, 6]) := mkSlice (w:=17) s52_B s73_B s73_L (by decide +kernel)
theorem s52_S15 : SliceN false s52_R s52_T (dup64 0xaaaaaaaa,5,[1, 3, 2, 6, 4]) := mkSlice (w:=1) s52_B s67_B s67_L (by decide +kernel)
theorem s52_S16 : SliceN false s52_R s52_T (dup64 0xcccccccc00000000,5,[0, 4, 3, 2, 6]) := mkSlice (w:=34) s52_B s76_B s76_L (by decide +kernel)
theorem s52_S17 : SliceN false s52_R s52_T (mk128 0xffffffffffffffff 0,7,[0, 3, 4, 1, 2, 5]) := mkSlice (w:=64) s52_B s103_B s103_L (by decide +kernel)
theorem s52_S18 : SliceN false s52_R s52_T (mk128 0x3333333333333333 0,6,[2, 0, 3, 5, 4]) := mkSlice (w:=64) s52_B s102_B s102_L (by decide +kernel)
theorem s52_S19 : SliceN false s52_R s52_T (dup64 0xf0f00000f0f00000,7,[3, 0, 5, 1, 6]) := mkSlice (w:=20) s52_B s84_B s84_L (by decide +kernel)
theorem s52_S20 : SliceN false s52_R s52_T (dup64 0xf0f0f0f00000000,5,[1, 0, 4, 3, 6]) := mkSlice (w:=32) s52_B s81_B s81_L (by decide +kernel)
theorem s52_S21 : SliceN false s52_R s52_T (dup64 0xf0f0f0f0,6,[0, 3, 1, 4, 6]) := mkSlice (w:=4) s52_B s89_B s89_L (by decide +kernel)
theorem s52_S22 : SliceN false s52_R s52_T (0xffffffff00000000,5,[4, 0, 2, 3, 1]) := mkSlice (w:=32) s52_B s75_B s75_L (by decide +kernel)
theorem s52_S23 : SliceN false s52_R s52_T (dup64 0xf0f00000,5,[3, 0, 1, 6]) := mkSlice (w:=20) s52_B s85_B s85_L (by decide +kernel)
theorem s52_S24 : SliceN false s52_R s52_T (mk128 0xf0f0f0f0f0f0f0f0 0,6,[0, 3, 4, 1, 5]) := mkSlice (w:=68) s52_B s91_B s91_L (by decide +kernel)
theorem s52_S25 : SliceN false s52_R s52_T (0xff00ff00ff00ff00,5,[2, 4, 1, 0, 5]) := mkSlice (w:=8) s52_B s67_B s67_L (by decide +kernel)
theorem s52_S26 : SliceN false s52_R s52_T (0xf0f00000f0f00000,5,[3, 0, 5, 1]) := mkSlice (w:=20) s52_B s87_B s87_L (by decide +kernel)
theorem s52_S27 : SliceN false s52_R s52_T (mk128 0xf0f0f0f0 0,5,[0, 1, 3, 4]) := mkSlice (w:=68) s52_B s85_B s85_L (by decide +kernel)
theorem s52_S28 : SliceN false s52_R s52_T (dup64 0xff000000ff0000,5,[0, 1, 5, 2, 6]) := mkSlice (w:=16) s52_B s81_B s81_L (by decide +kernel)
theorem s52_S29 : SliceN false s52_R s52_T (dup64 0xaa000000aa0000,4,[1, 5, 2, 6]) := mkSlice (w:=17) s52_B s69_B s69_L (by decide +kernel)
theorem s52_S30 : SliceN false s52_R s52_T (dup64 0xff00ff0000000000,5,[2, 1, 4, 0, 6]) := mkSlice (w:=40) s52_B s93_B s93_L (by decide +kernel)
theorem s52_S31 : SliceN false s52_R s52_T (0xcccccccccccccccc,5,[0, 3, 4, 5, 2]) := mkSlice (w:=2) s52_B s75_B s75_L (by decide +kernel)
theorem s52_S32 : SliceN false s52_R s52_T (mk128 0xffff0000 0,5,[1, 0, 3, 2]) := mkSlice (w:=80) s52_B s85_B s85_L (by decide +kernel)
theorem s52_S33 : SliceN false s52_R s52_T (mk128 0xff00ff00ff00ff00 0,5,[0, 4, 1, 2, 5]) := mkSlice (w:=72) s52_B s93_B s93_L (by decide +kernel)
theorem s52_S34 : SliceN false s52_R s52_T (0xff00ff0000000000,4,[2, 4, 1, 0]) := mkSlice (w:=40) s52_B s69_B s69_L (by decide +kernel)
theorem s52_S35 : SliceN false s52_R s52_T (dup64 0xcccccccc,5,[0, 3, 4, 6, 2]) := mkSlice (w:=2) s52_B s67_B s67_L (by decide +kernel)
theorem s52_S36 : SliceN false s52_R s52_T (0xcccccccc00000000,4,[0, 4, 3, 2]) := mkSlice (w:=34) s52_B s69_B s69_L (by decide +kernel)
theorem s52_S37 : SliceN false s52_R s52_T (mk128 0x3333000033330000 0,5,[2, 0, 3, 5]) := mkSlice (w:=80) s52_B s97_B s97_L (by decide +kernel)
theorem s52_S38 : SliceN false s52_R s52_T (dup64 0xc0c0c0c0c0c0c0c0,5,[0, 3, 4, 5, 6]) := mkSlice (w:=6) s52_B s76_B s76_L (by decide +kernel)
theorem s52_S39 : SliceN false s52_R s52_T (dup64 0xc0c0c0c00000000,4,[0, 4, 3, 6]) := mkSlice (w:=34) s52_B s69_B s69_L (by decide +kernel)
theorem s52_S40 : SliceN false s52_R s52_T (mk128 0xf0f00000 0,4,[0, 1, 3]) := mkSlice (w:=84) s52_B s86_B s86_L (by decide +kernel)
theorem s52_S41 : SliceN false s52_R s52_T (dup64 0xff00ff00,5,[0, 1, 4, 2, 6]) := mkSlice (w:=8) s52_B s67_B s67_L (by decide +kernel)
def s52_zAt : Nat → SliceD
  | 0 => (0x3333333333333333,6,[2,0,3,5,4])
  | 1 => (dup64 0xf0f0f0f0f0f0f0f0,8,[0,3,4,5,1,6])
  | 2 => (dup64 0xff00ff00ff00ff00,7,[0,4,1,2,5,6])
  | 3 => (dup64 0xffff0000ffff0000,8,[3,0,1,2,5,6])
  | 4 => (dup64 0xcccccccccccccccc,7,[0,3,4,6,5,2])
  | 5 => (dup64 0xffffffff,7,[0,1,3,4,2,6])
  | 6 => (dup64 0xf0f0f0f0f0f0f0f,6,[1,0,4,3,6,5])
  | 7 => (dup64 0xffffffff00000000,6,[0,4,3,2,1,6])
  | 8 => (dup64 0xff00ff00ff00ff,6,[0,1,5,2,6,4])
  | 9 => (0x3333000033330000,5,[2,0,3,5])
  | 10 => (0xffffffffffffffff,8,[0,4,3,2,5,1])
  | 11 => (0x3030303030303030,5,[0,3,5,4])
  | 12 => (dup64 0xc0c0c0c0c0c0c0c,5,[0,4,3,6,5])
  | 13 => (dup64 0xaa00aa00aa00aa,5,[1,5,2,6,4])
  | 14 => (dup64 0xaaaa0000aaaa0000,5,[1,2,3,5,6])
  | 15 => (dup64 0xaaaaaaaa,5,[1,3,2,6,4])
  | 16 => (dup64 0xcccccccc00000000,5,[0,4,3,2,6])
  | 17 => (mk128 0xffffffffffffffff 0,7,[0,3,4,1,2,5])
  | 18 => (mk128 0x3333333333333333 0,6,[2,0,3,5,4])
  | 19 => (dup64 0xf0f00000f0f00000,7,[3,0,5,1,6])
  | 20 => (dup64 0xf0f0f0f00000000,5,[1,0,4,3,6])
  | 21 => (dup64 0xf0f0f0f0,6,[0,3,1,4,6])
  | 22 => (0xffffffff00000000,5,[4,0,2,3,1])
  | 23 => (dup64 0xf0f00000,5,[3,0,1,6])
  | 24 => (mk128 0xf0f0f0f0f0f0f0f0 0,6,[0,3,4,1,5])
  | 25 => (0xff00ff00ff00ff00,5,[2,4,1,0,5])
  | 26 => (0xf0f00000f0f00000,5,[3,0,5,1])
  | 27 => (mk128 0xf0f0f0f0 0,5,[0,1,3,4])
  | 28 => (dup64 0xff000000ff0000,5,[0,1,5,2,6])
  | 29 => (dup64 0xaa000000aa0000,4,[1,5,2,6])
  | 30 => (dup64 0xff00ff0000000000,5,[2,1,4,0,6])
  | 31 => (0xcccccccccccccccc,5,[0,3,4,5,2])
  | 32 => (mk128 0xffff0000 0,5,[1,0,3,2])
  | 33 => (mk128 0xff00ff00ff00ff00 0,5,[0,4,1,2,5])
  | 34 => (0xff00ff0000000000,4,[2,4,1,0])
  | 35 => (dup64 0xcccccccc,5,[0,3,4,6,2])
  | 36 => (0xcccccccc00000000,4,[0,4,3,2])
  | 37 => (mk128 0x3333000033330000 0,5,[2,0,3,5])
  | 38 => (dup64 0xc0c0c0c0c0c0c0c0,5,[0,3,4,5,6])
  | 39 => (dup64 0xc0c0c0c00000000,4,[0,4,3,6])
  | 40 => (mk128 0xf0f00000 0,4,[0,1,3])
  | 41 => (dup64 0xff00ff00,5,[0,1,4,2,6])
  | _ => (0,0,[])
theorem s52_Y : ∀ i < 42, SliceN false s52_R s52_T (s52_zAt i) := by
  intro i hi; interval_cases i
  · exact s52_S0
  · exact s52_S1
  · exact s52_S2
  · exact s52_S3
  · exact s52_S4
  · exact s52_S5
  · exact s52_S6
  · exact s52_S7
  · exact s52_S8
  · exact s52_S9
  · exact s52_S10
  · exact s52_S11
  · exact s52_S12
  · exact s52_S13
  · exact s52_S14
  · exact s52_S15
  · exact s52_S16
  · exact s52_S17
  · exact s52_S18
  · exact s52_S19
  · exact s52_S20
  · exact s52_S21
  · exact s52_S22
  · exact s52_S23
  · exact s52_S24
  · exact s52_S25
  · exact s52_S26
  · exact s52_S27
  · exact s52_S28
  · exact s52_S29
  · exact s52_S30
  · exact s52_S31
  · exact s52_S32
  · exact s52_S33
  · exact s52_S34
  · exact s52_S35
  · exact s52_S36
  · exact s52_S37
  · exact s52_S38
  · exact s52_S39
  · exact s52_S40
  · exact s52_S41
noncomputable def s52_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]) (
  TL [(30,[]),(10,[(0,0,2)]),(31,[]),(19,[(0,0,1)]),(1,[(1,0,1)]),(32,[]),(33,[]),(19,[(1,0,1)])])) (TN (
  TL [(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[])]) (
  TL [(41,[])]))) (TN (TN (
  TL [(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[])]) (
  TL [(34,[]),(10,[(0,0,4)]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[])])) (
  TL [(24,[]),(25,[]),(26,[]),(27,[]),(1,[(0,0,1)]),(28,[]),(1,[(0,0,1),(1,6,3)]),(29,[])]))
noncomputable def s52_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s52_cT.get (0,[]) i
noncomputable def s52_cutAt (i : Nat) : CutV := mkCutF false s52_zAt (s52_cAt i)
noncomputable def s52_kwT : BTree KwD := TN (TN (
  TL [(13,114,12,67,5,26),(60,11,56,13,44,26),(26,69,24,67,23,13),(51,28,49,26,19,60),(60,19,56,13,52,26),(60,19,56,37,52,26),(60,11,56,13,52,26),(60,11,56,13,108,26)]) (
  TL [(13,52,44,37,5,60),(60,35,56,37,44,51)])) (
  TL [(60,19,52,26,28,51),(51,44,50,37,35,60),(51,46,50,37,43,26),(37,28,44,13,5,60),(13,50,44,51,5,26),(51,28,50,13,49,26),(51,28,50,13,11,60),(51,69,49,67,19,37)])
noncomputable def s52_kwAt (i : Nat) : KwD := s52_kwT.get (0,0,0,0,0,0) i
def s52_permAt : Nat → List Nat
  | 0 => []
  | _ => []
noncomputable def s52_t : FTabs := ⟨49, s52_cutAt, [(13,8192),(26,67108864),(67,mk128 8 0),(37,0x2000000000),(60,0x1000000000000000),(51,0x8000000000000)], 18, s52_kwAt, 1, s52_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s52_W : FTabsP false s52_R s52_T s52_t :=
  ⟨cutsGoodF s52_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s52_T (s52_kwAt j)) 18 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s52_T (s52_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s52_st5 (_ : Nat) : List Nat := []
theorem s52_I5 : LevelNF false s52_T 5 0 s52_st5 := by intro j hj; omega
noncomputable def s52_stT6 : BTree (Nat × Nat) := TN (
  TL [(0x5022021002001,94230),(0x502301b002001,23),(0x24023003002001,23),(0x25004003002001,7),(0x4003027026001,28712),(0x5004029002001,7),(0x402b00300102a,94213),(0x2d02202c002001,23)]) (
  TL [(0x2f00400302e001,7)])
noncomputable def s52_st6 (i : Nat) : List Nat := getW swAt (s52_stT6.get (0,0) i)
noncomputable def s52_hT6 : BTree (List Nat) := TN (
  TL [[0,4106514],[0x2900e021],[135209],[0,0xfa222c03e88c7],[40973],[0,0xfa833003ea0c7,4104334],[180230],[98352,0xfa822003ea084]]) (
  TL [[0xa026030,0xfa262003ef183]])
noncomputable def s52_h6 (i : Nat) : List Nat := s52_hT6.get [] i
noncomputable def s52_chk6 (j : Nat) : Bool := stOKF false s52_T s52_t 5 0 s52_st5 (s52_st6 j) (s52_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C6 : sp s52_chk6 9 0 := span_ok (by decide +kernel)
theorem s52_I6 : LevelNF false s52_T 6 9 s52_st6 := levelStepF s52_B s52_W s52_I5 s52_C6
noncomputable def s52_stT7 : BTree (Nat × Nat) := TN (TN (TN (TN (
  TL [(0x5004003002001,94256),(0x5004003002001,94257),(0x500401b002001,94215),(0x500402b001012,94215),(0x5004003002001,94258),(0x5004021002001,94215),(0x5022003002001,0x17016007),(0x2d004003002001,0x17016005)]) (
  TL [(0x400300200104d,28677),(0x2200300200102a,0x17007005),(0x502202c002001,94215),(0x2d022003002001,94267),(0x4022003002001,319495),(0x500404f002001,94215),(0x400300200102a,0x1700502d),(0x500402c002001,327687)])) (
  TL [(0x403d003002001,28677),(0x403e003002001,28677),(0x402b003001033,28677),(0x3f004003002001,28677),(0x400300203302a,28677),(0x402c002001033,28677),(0x4003002001033,28719),(0x5004003002001,28736)])) (TN (
  TL [(0x4035002027001,28677),(0x4003002027001,28726),(0x4003002027001,20535),(0x5023003002001,94237),(0x23003002001033,28677),(0x5023003002001,94264),(0x23003002027001,28677),(0x401b002001039,94213)]) (
  TL [(0x5022003002001,0x1703b038),(0x5044003002001,94267),(0x24004003002001,94267),(0x4045003002001,28677),(0x4046003002001,28677),(0x47004003002001,28677),(0x402c002027001,28677),(0x4003002027001,28719)]))) (TN (TN (TN (
  TL [(0x4003002001033,90117),(0x4003002027001,90117),(0x5004021002001,94230),(0x5022003002001,94230),(0x34004003002001,0x17016005),(0x4035002001033,28677),(0x4003002001033,28726),(0x4003002001033,20535)]) (
  TL [(0x2d00402c002001,94213),(0x2f004003002001,331783),(0x5004052002001,94215),(0x4003002001053,28677)])) (
  TL [(0x41004003002001,94215),(0x41004003002001,94274),(0x22003027026001,28676),(0x4003027026001,28717),(0x4003002026001,0x17007043),(0x22003002026001,0x1703b007),(0x4003002026001,0x1703b02d),(0x4003002026001,0x17007028)])) (TN (
  TL [(0x4003002001039,94244),(0x401b002001033,28677),(0x401b002027001,28677),(0x500401b002001,237575),(0x500401b002001,94267),(0x5004003002001,94230),(0x4003002001033,28732),(0x4003002001033,28708)]) (
  TL [(0x4003002027001,0x7028005),(0x5004003002001,28744),(0x4003002001049,28677),(0x500402b003001,94267),(0x400300200104a,28677),(0x304b00200102a,0x17005004),(0x400304b002001,94255),(0x500404c002001,94215)])))
noncomputable def s52_st7 (i : Nat) : List Nat := getW swAt (s52_stT7.get (0,0) i)
noncomputable def s52_hT7 : BTree (List Nat) := TN (TN (TN (TN (
  TL [[0x901100e008],[0x900700d00e],[0x800d00e],[0x701501000d],[69646],[0x1700800d007,0xfaa33c03e9084,4108434],[0,0xfae45803ea910],[0,0xfae44c03eb110,4112920]]) (
  TL [[131073],[36880,0xfae46403ef10c],[196632,0xfa821403e9083,0xfa822803ea888,10256658],[0x26031018,0xfae21403eb884,0x272043403eb88a],[0x2600a018,0xfa421403eb883],[53262],[57350,0xfae45c03ef10c],[0x1c03000d,4104325]])) (
  TL [[4110],[4112,4116883],[0x2c02301000c],[16818190,0xfbc35003ef1d1],[0xe01a012017,0xfbc34803ed091,4124820],[23,0xfa834803ea1c2,4104340],[23,0x271881003e89c4,4116625],[16818192,0xfbc64403ef08f]])) (TN (
  TL [[26,4098253],[26,4104397],[155674],[0x1801602902100e,10244365],[0x2900e01c01001a],[0x1800e016029021,10246418],[0x2601c02901a],[65550,0xfa423809c5203]]) (
  TL [[9,4126998],[0x901100800e],[0x11017021008,0xfc033c03e9084],[0x1b00100c00d,4104322],[0x102f00101c00d00c,27,4100226],[1,4100227],[0x1100d017,0xfa833409c7207,0xfa825003ea0d2],[0x2f011017,0xfa233403e89c9]]))) (TN (TN (TN (
  TL [[57367],[69655,0xfa834803ea0cd],[0x15017008011,0x271233c03e9084,4108434],[0x1e00e009,0xfa822803ec888,0xfae34809c48cd],[0,0xfae44c03eb110,4112920],[61466],[0x1000f01a,4102343],[0x1001c00f01a]]) (
  TL [[0x1601803101c,0xfac22403ea085,0x272044003ea08a],[38,0xfa421403ef183,0x272242803e880a],[0x700d00e],[0x10019026001,4100242]])) (
  TL [[0x2d01500800a,4098180],[0x2d00801500a,4098180],[0x2601b00d00500a,0xfa821003ea183,4125140],[0x1b00d00502600a,0xfbc64c09c6984],[0x1800400d028,4104465],[24,0xfaa45003ef111],[8,0xfac45003ef111],[16397,10250513]])) (TN (
  TL [[0x2b021018,0xfa422809c5a03],[0xf01700e],[0xd011017,0xfba33403e9085],[0x801100e],[0x1100800e],[0x900801100e],[10],[94218,4100234]]) (
  TL [[0xa00d001,10250511],[0xa01b00101c,0xfbc23c03e9084,4125073],[0x1c020001],[0x100c02c010015011,24,10254468],[155649],[24590,0x271e83403ed10c],[0x2602f015,4116613],[0x700e00d]])))
noncomputable def s52_h7 (i : Nat) : List Nat := s52_hT7.get [] i
noncomputable def s52_chk7 (j : Nat) : Bool := stOKF false s52_T s52_t 6 9 s52_st6 (s52_st7 j) (s52_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C7_0 : sp s52_chk7 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C7_1 : sp s52_chk7 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C7_2 : sp s52_chk7 12 64 := span_ok (by decide +kernel)
private theorem s52_C7 : sp s52_chk7 76 0 := (range_split s52_C7_0 (range_split s52_C7_1 s52_C7_2))
theorem s52_I7 : LevelNF false s52_T 7 76 s52_st7 := levelStepF s52_B s52_W s52_I6 s52_C7
noncomputable def s52_stT8 : BTree (Nat × Nat) := TN (TN (TN (TN (
  TL [(0x5004003002001,0x17054007),(0x300d002001033,0x7005004),(0x4003055002001,0x17007005),(0x4003056002001,0x17007005),(0x4003057002001,0x17007005),(0x4003002001058,0x17007005),(0x5004003002001,0x17059007),(0x3002001033012,0x7005004)]) (
  TL [(0x5004003002001,0x1706a007),(0x4003027026001,28677),(0x22003002026001,0x17007004),(0x4003002026001,0x1703b007005),(0x4003002026001,0x1700702d),(0x400306b002001,0x17007005),(0x400300200106c,0x17007005),(0x400306d002001,0x17007005)])) (TN (
  TL [(0x4003002001039,0x1701d005),(0x3002001033039,0x7005004),(0x4003002001039,0x17038005),(0x3002027001039,0x7005004),(0x4003002001033,0x1d007005),(0x4003002027001,0x1d007005),(0x400301b002001,0x17007005),(0x500401b002001,0x1701d007)]) (
  TL [(0x5022003002001,0x1703b007),(0x4022003002001,0x1700702d),(0x75004003002001,0x17007005),(0x400300200102a,0x17007005),(0x400302c002001,0x17007005),(0x500402c002001,94215),(0x2d004003002001,0x1703b005),(0x2f004003002001,0x17007005)]))) (TN (TN (
  TL [(0x3002027001019,0x7005004),(0x22003002001019,0x17007005),(0x4003002001019,0x1700700502d),(0x4003002001033,0x700505c),(0x500400305d001,94215),(0x4003002027001,0x700505c),(0x4003035002001,0x17007005),(0x5004035002001,94215)]) (
  TL [(0x62003002027001,0x7005004),(0x4003002027001,0x3b007005),(0x4003002027001,0x700502d),(0x406e003002001,0x17007005),(0x5004003002001,0x1706f007),(0x400305a002001,0x70007005),(0x5004003002001,458759),(0x404b05a002001,0x17007005)])) (
  TL [(0x304b002001033,0x7005004),(0x22003002001033,0x7005004),(0x62003002001033,0x7005004),(0x4003002001033,0x3b007005),(0x4003002001033,0x700502d),(0x4063003002001,0x17007005),(0x4003064002001,0x17007005),(0x5004003002001,0x17065007)]))) (TN (TN (TN (
  TL [(0x3002027001012,0x7005004),(0x405a002001012,0x17007005),(0x404b002001012,0x17007005),(0x400300200105b,0x17007005),(0x4003002001019,0x17016005),(0x5004003002001,0x17016007),(0x5004003002001,94230),(0x3002001033019,0x7005004)]) (
  TL [(0x4022003002001,0x17038007005),(0x5004003002001,0x1703b038),(0x4044003002001,0x17007005),(0x24004003002001,0x17007005),(0x24004003002001,94215),(0x305a002027001,0x7005004),(0x304b002027001,0x7005004),(0x22003002027001,0x7005004)])) (TN (
  TL [(0x500401b002001,94215),(0x5004003002001,0x1703b01d),(0x405f003002001,0x17007005),(0x60004003002001,0x17007005),(0x5004003002001,0x1d03a007),(0x4003002001033,0x7005061),(0x4003002001033,0x38007005),(0x305a002001033,0x7005004)]) (
  TL [(0x2f004003002001,94215),(0x4003002001076,0x17007005),(0x5004003002001,0x17007028),(0x5004003002001,319495),(0x4003002001077,0x17007005),(0x4078003002001,0x17007005)]))) (TN (TN (
  TL [(0x36004003002001,0x17007005),(0x36004003002001,94215),(0x37004003002001,94213),(0x5004003002001,0x1705e007),(0x3002001033014,0x7005004),(0x3002027001014,0x7005004),(0x22003002001014,0x17007004),(0x5023003002001,94215)]) (
  TL [(0x4071003002001,0x17007005),(0x500402b003001,94215),(0x5004003002001,466951),(0x400304b002001,0x1703b005),(0x43004003002001,0x17007005),(0x5004003002001,0x17073007),(0x4022003002001,0x74007005),(0x5004003002001,475143)])) (
  TL [(0x4003066002001,0x17007005),(0x5004003002001,0x17042007),(0x5004003002001,94274),(0x4003002001067,0x17007005),(0x4003068002001,0x17007005),(0x3c004003002001,0x17007005),(0x3c004003002001,94215),(0x4003069002001,0x17007005)])))
noncomputable def s52_st8 (i : Nat) : List Nat := getW swAt (s52_stT8.get (0,0) i)
noncomputable def s52_hT8 : BTree (List Nat) := TN (TN (TN (TN (
  TL [[0x1002007006005001,0xa003009008,4098180],[0x1000a00e00c001],[0x100200c005001007,0x8006004003],[0x100300500e001009,0x1008006004002007,18,10242576],[0x100700400500a001,0x1008006003009002,0x1000e00d],[0x1006004005001007,0x900d00e012008,10244613],[0x1006002016001008,0x1009007011005017,98307,10246416],[0x101000e00101b00c,0x1c01701a,4102607]]) (
  TL [[0x1002007018008001,83898377,4098181],[0x2600a00c001,0xfba51403ea003,0xfbc54c09d9892,10330324],[0x100d00300501400a,184344,0xfb221009da983,0x276c76409d9911],[0x3001008016,0xfb246003ef114,0x276e47809db11a,4098335],[0x1400d00501800a,0x276844409dc184,10336663],[0x1003009002007001,0x600500a],[0x1009002007005001,0xd006003,0xfa401803e8804,0xfa423003e90c9],[0x100e00500100c007,0x15002004003016]])) (TN (
  TL [[0xf01600600e,0xfa424409ce203,10289428],[0x102300100e02a010,0x1c02600a01a00c,0xfa433c09cea04,4100501],[0x102100601600e02b,98323,0xfa423009cf203,10291481],[0x100d00500102a01c,0x2b02600a01a00c,0xfa463009cfa04],[0x101700f00e,0x274445403e9815],[0x100d005001017011,41001,0xfba33c03e9085,0xfa226809d1915],[0x100d001002016007,0x100300500e006008,0x1500f012004,4102278],[0x1700f00801100e,10297627]]) (
  TL [[0x100900e010003018,38,0x279421403e9083,0x276c22403ef086,0xfbc23009dc98a,0x279845809e5910],[0x100302600a014018,49,0xfbc21803eb883,0xfbc65003ef08c,0x279a86809e6217],[0x102900500100600e,0xf003009007,10383630],[0x1002007005003001,0xe012006004,0xfa401403e88c4,0xfa431c09d3205,0x275a43003e900c,0xfa424403e9190,0x279435809e3094,10385561],[0x100200d001016007,0x100400500e008003,98322,4104326],[0x1016018008007003,0x1100d01c017,0xfa850403e9000,0x275c21403e9043,0x277e22803ec808,0x279633c09e818e,10389650],[0x101100e010031006,98326,0xfbc21809e7885,0xfbc23009db88a,0x279844c09e8910],[0x100500e003001018,0x1008004015002007,94246,0xfa221003e8883,0xfa202803ee086,4098188]]))) (TN (TN (
  TL [[0x100c00d005001022,114698,0xfa401803e88c5,0xfa835009c9206,4104409],[0x401e00e009,0x272881409c79c5,0xfa824403ec88f,4110553],[6,0x272081803eda04,0xfb088003eb91b],[0x101a01000f00e,0xfa604c03e98c8,0x272e46409cb113,10273050],[0x1000c00a003001],[0x1c00d00101a,0x273244c03ea0d0,0x273446403ea0d9,10279194],[0x100d00100e002007,0x1008006004005003,0x2501500f012,4102278],[0x101a01000f007003,0x2701500e00d,0x272c21403e9000,0x273222803e8808]]) (
  TL [[0x102600500101c029,0x1a00a00c00d],[0x102f00101a017011,13,0xfbc33c03e9006,0xfbc35809df915,0xfa226803ef099,10354970],[0x100d00500101c00a,0x1a01b00c,0x278482809e0984,0xfbc25c09da110,4125080],[0x100200500300100e,24591,4104332],[0x1017018003001008,0x1002009007011005,22,4132869],[0x100c00d00900e007,86043],[0x101200900d00700c,0x1501b02000e01c,10360965],[0x101601501400c007,12301,4116614]])) (
  TL [[0x101a00e00100c010,10,0x275683409d5202,0xfb466803ed0d6],[0x1700c00100a00e,0xfbc76809d6203,4124891],[0x102302000102900e,40972],[0x1000e001017,0x275a43003e900c,0xfa825403ed094,0xfbc35809d7115,0xfb826803ef099,10320154],[0x100e00c00101000a,26,0xfbc25c09d8204,4125080],[0x100500e003009001,0x1006004002007013,73736],[0x1003009002005001,0x800600a],[0x1002005016008001,0xa003009,4098181]]))) (TN (TN (TN (
  TL [[0x101a00500100d00c,69642],[0x300d00e00c007],[0x1500d00c010007,0x271883409c5a02],[0x1002007005009001,0xe012008006,0xfa224409c6a05],[0xe01e01f011009,0xfa424403e91c6,4100308],[0x1001011017003008,0x1007015005006009,4,0x271c44003e9004,0x272025809c78d2,4098199],[0x100e011017015009,0x2102000801f01e,0xfa401003e9000,0xfb202009c8885,0x272633409c908a,0x272a14809ca0cf],[0x100c02300102200e,0x2001700a,0xfa434409c8a06]]) (
  TL [[0xa013005009008,0xfc047c09dca1b],[0x1015017021011008,4105,0x277234803e9085,0xfc025809dd113,10344726],[0x100700500100e009,0x8012003004002,10342935],[0x100e01800500100a,0x100300900d002007,4,0xfa221003e8883,0xfc065003f0013],[0x100d00a008005018,135206,0xfa210c03e9002,0x274221003f0143,0xfc003c09d4085,10344848],[0x100a00500100d00c,110609,0x277882003ea182],[0x100501c00100c00d,0x1b02f00a01a,0x277a82003f0982],[0x100c00d00500100a,0x1101c01b,0xfa860c03e8883,0xfa421403ea084,0x277c82403ea1c9,0xfbc76809d9910,4124891]])) (TN (
  TL [[0x101000f00800700e,0x2101c00d017,0x274021003e9000,0xfba02009d1085,0x274a64009d188a],[0x100901501100e008,32,0x274c46409d290f],[0x100600100e003009,0x1004002007029005,73736,10301972],[0x100500600100400f,0x100e003009002007,32800,0xfa223003e888a],[0x101500101100800e,15,10297617],[0x101000a01a00c001,23,0x274e46403e900a],[0xa00e00c017001,0xfa403003e908b,10305818],[0x1700a00100e00c,0xfb436009d4a02]]) (
  TL [[0x1011017018015003,155656,0xfa210c03e9000,0x275e21403ef143,0x278022803e8808,0x27a464c09e388d],[0x1007005001012022,0x1008006026003002,77852],[0x100700500100600e,0xf003009,0x278223009dc089,10393871],[0x101801601200a006,65555,0x27a821403ec002,10381455],[0x100501201302a001,0x1026003009002007,0x19015006,4100297],[0x101300500e009001,0x6003004002007]]))) (TN (TN (
  TL [[0x100e00400100300f,0x1006028002007005,0x1a010008,0xfa823003ee00a],[0x102100f01a010003,0x2800e027,0xfa600403e9000,0xfa411809cb885,0x273422803ee008,4102156],[0x101801a016006003,0x1c00e00f,0x273021403e9000,10279050],[0x100600400800100f,0x1009002007011005,3],[0x100f00e01b00100a,16],[0x100c00d00500100a,0x1101c01a,0xfa426403e88c4],[0x100300f01400a00e,131096,0xfa476403e9091],[0x101a018016006003,114704,0x273861003e9000,0x273c62409ce885,10287242]]) (
  TL [[0x100700500100600e,0xf003009,0x271643403f088c],[0x101800700600500c,114704,0xfb410809c6080,0x278864009d5885],[0x101200d00700600c,65560,0x278a21403ed042],[0x101000e018006015,0x2f00c011,0xfb421809e3085,0x278e46409e2207],[0x100902800f00100e,0x6003010004007,0xfa823009da88a,10371342],[0x1005017003001008,0x1009002007015011,98308,4098181],[0x101e02d02600e009,102410],[0x101c01901200900a,0x2000e013,10373253]])) (
  TL [[0x100500200700a001,0x8006003],[0x100700c00a008001,0x3005009002,0xfa221403e8884,10324247],[0x100800c00a009001,14,0x276434803e8844],[0x1003002007005001,0x2b00d008006004,0xfa401803e88c4,4100236],[0x100e00500c001007,0x8006004002],[0x100e00300100500a,0x100800600d002007,43,0xfa221003e8883],[0x100d00a011005003,0x2b02e027,0xfa650c03e8843,10303621],[0x100900200700e001,0x8006004005003]])))
noncomputable def s52_h8 (i : Nat) : List Nat := s52_hT8.get [] i
noncomputable def s52_chk8 (j : Nat) : Bool := stOKF false s52_T s52_t 7 76 s52_st7 (s52_st8 j) (s52_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C8_0 : sp s52_chk8 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C8_1 : sp s52_chk8 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C8_2 : sp s52_chk8 32 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C8_3 : sp s52_chk8 14 96 := span_ok (by decide +kernel)
private theorem s52_C8 : sp s52_chk8 110 0 := (range_split s52_C8_0 (range_split s52_C8_1 (range_split s52_C8_2 s52_C8_3)))
theorem s52_I8 : LevelNF false s52_T 8 110 s52_st8 := levelStepF s52_B s52_W s52_I7 s52_C8
noncomputable def s52_stT9 : BTree (Nat × Nat) := TN (TN (
  TL [(0x400300200100c,0x17007005),(0x400300d002001,0x17007005),(0x4003002001012,0x17007005),(0x4003002001019,0x17007005),(0x5c004003002001,0x17007005),(0x4003002001014,0x17007005),(0x4003002001039,0x17007005),(0x5004003002001,0x1701d007)]) (
  TL [(0x4003002027001,28677),(0x5004003002001,0x7d017007),(0x400305a002001,0x17007005),(0x400304b002001,0x17007005),(0x4022003002001,0x17007005),(0x4062003002001,0x17007005),(0x5004003002001,0x1703b007),(0x5004003002001,0x7e017007)])) (TN (
  TL [(0x4003002001033,28677),(0x5004003002001,0x79017007),(0x400300207a001,0x17007005),(0x400300207b001,0x17007005),(0x61004003002001,0x17007005),(0x4003002026001,0x17007005),(0x400300207c001,0x17007005),(0x5004003002001,0x17038007)]) (
  TL [(0x2d004003002001,0x17007005),(0x5004003002001,0x7f017007)]))
noncomputable def s52_st9 (i : Nat) : List Nat := getW swAt (s52_stT9.get (0,0) i)
noncomputable def s52_hT9 : BTree (List Nat) := TN (TN (
  TL [[0x100300200c00a001,45060,0xfa402409c49c5,0xfa405c03e900b],[0x100e00c00d005001,0x100600f01101000a,77835,0x271633409c5086,0x271a33c09c60ce],[0x100d00700201400c,0x1005016001019015,24579,0xfa650c09c70c3,0xfa802409c79c5,0x272224409c808c,0x272635009c90d2],[0x101e01d022003009,0x1012006004005001,0x2400e020,0x271c30803e9141,0xfa451409ca0c4,0x272c71409ca985,0xfa451809cba05,0xfa802003e9007,0x273023003e900b,0xfb203c03e904d,0x273224403e9010,0xfb405003e9151,0x273616409cd0d6,4100443],[0x102100f01a010003,0x102802700e001025,45062,0xfa600403e9000,0xfa411c09ce086,0xfb802809ce909,0x273e23809cf08c,0x274235809d010e,0x274645c09d1116],[0x101800401400f00a,0x12003005026020,0x274871409ca0c3,0xfa453809d288c,0x274c24403e8950,0xfa455c09d3896],[0x100501c018016006,0x12004003002,0xfa401c09d4203,0x275262c03e9009,0xfa403809d508c,0x275824409d5990],[0x100800f01500600e,0x1005016001011017,0xb00401c003002,0x275221003e9000,0xfba02409d6886,0x275e24009d708c,0x276244009d80d0,0x276625009d9193,0x276a26c09da097,37339]]) (
  TL [[0x100c00a00b005001,27,0x273210c09c8842,0x274c11009cf143,0x275c51409d6045,0x27ac13c09e50cd,0x27b014809eb851,0x27b454c09ec853,10410068],[0x100501c00c00a001,67121154,4100098],[0x101400900700200c,0x101500100e00300d,0x19006005016,0x27b860409c7081,0x277021809c9082,0x27ba74009eb08c,0x27be84409ef191,10420436],[0x101400d00200c006,0x1004003005019010,18,0x272620809f0981,0x277221803ed043,0x27ae23009f1207,0x27c034809f1a11,10428823],[0x100400301400a009,0x100501802600100e,6,0x27ca60809ca082,0x274e21009cd083,0xfb852009dd086,0x27a252c09e588a,0xfbc55009ec08c,0x27ce65409f31d4,0x27d275c09f4215,10440921],[0x1018016009003006,0x1200400200501c,0x27d660803e9000,0x27b223009dd886],[0x1016015008006003,0x1c001018011017,0xfa410c03e9000,0x27d821409d9184,0x279812409de086,0x27b423009e918a,0x27da24009f208f,0x27d234809f7110,0x27e025c09f7896,10455319],[0x101300b019003001,0x100c01200a01c026,6,10457222]])) (TN (
  TL [[0x1b00c00a00b001,0x272011c09c5146,0x273852009cc048,0x275412809d2849,0x276c53009d694a,0x277013c09db94e,0x277414809dc851,0x277854c09dd853,10348628],[0x100a01000b00e001,0x101201300f00c019,0x602600301c005,10350741],[0x101501600a002001,16387,0xfa400c09df980,10355147],[0x100a00300c009001,16386,0xfa401409e0980,0x278682c09e11cb],[0x100d00a005003001,0x100601301102b00c,11,0xfa411009e2083,0x278a23809db086,0x278e45809e30d6],[0x100201800400c001,3,0xfb210c09e4180,0xfba51403ee143,0x279444409e49cb,0x279855c09e5896,10381529],[0x100200c00a006001,16387,0xfa400c09e7180],[0x100600a008005001,0xb01300c00d,0xfa210c03e9002,0x279e21409d5884,0x27a024009db886,0x27a464c09e8852,0x27a825c09e9894,10397975]]) (
  TL [[0x101001400400a006,0x101c00300200502b,18,0x27e660c09cd842,0x279a22809de886,0x27d424c09ed88c,0x27e886009f7994],[0x100b006008012001,0x101100a02600c015,83963929,0x27ea21803e9002,10465429]]))
noncomputable def s52_h9 (i : Nat) : List Nat := s52_hT9.get [] i
noncomputable def s52_chk9 (j : Nat) : Bool := stOKF false s52_T s52_t 8 110 s52_st8 (s52_st9 j) (s52_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C9 : sp s52_chk9 26 0 := span_ok (by decide +kernel)
theorem s52_I9 : LevelNF false s52_T 9 26 s52_st9 := levelStepF s52_B s52_W s52_I8 s52_C9
noncomputable def s52_stT10 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,94215)]
noncomputable def s52_st10 (i : Nat) : List Nat := getW swAt (s52_stT10.get (0,0) i)
noncomputable def s52_hT10 : BTree (List Nat) := 
  TL [[0x1400400200b,0x271450009c4840,0x271810809c5841,0x271c10c09c6942,0x272051009c7844,0x272451409c8885,0x272811c09c9846,0x272c12009ca947,0x273052409cb849,0x273452809cc88a,0x273813409cd84b,0x273c14009ce84f,0x274054409cf950,0x274455009d0852]]
noncomputable def s52_h10 (i : Nat) : List Nat := s52_hT10.get [] i
noncomputable def s52_chk10 (j : Nat) : Bool := stOKF false s52_T s52_t 9 26 s52_st9 (s52_st10 j) (s52_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C10 : sp s52_chk10 1 0 := span_ok (by decide +kernel)
theorem s52_I10 : LevelNF false s52_T 10 1 s52_st10 := levelStepF s52_B s52_W s52_I9 s52_C10
theorem s52_L : LowN false s52_R s52_T 11 := lowSearchF s52_B s52_I10 (by omega) (by decide +kernel)

def stopT : Nat := s0_T
theorem stopB : baseOK stopT [0, 1, 2, 3, 4, 5, 6] s0_E = true := s0_B
theorem stopL : LowN true [0, 1, 2, 3, 4, 5, 6] stopT 10 := s0_L
def target : (Fin 7 → Bool) → Bool := fun x => (mk128 240757136587970423 240765967049646079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W stopT
theorem graph_proper : proper graph := (baseOK_ok stopB).prop
def sample (r : Row) (i : Fin 7) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 7 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [←theList,List.map_ofFn]; rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r (neg graph) = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]; rfl
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stopB
  have goalEq : (execute C.gates theInputs).getD C.output zero = neg graph := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [goalEq] at out; unfold Repr at out; rw [nrm_neg] at out
  have pg : bit 0 graph = false := by change bit 0 (W stopT) = false; have := b.plain; unfold plainWord at this; simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩ := b.ess a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] stopT L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit; omega
theorem mtopL : LowN false [0, 1, 2, 3, 4, 5, 6] stopT 11 := s52_L
theorem hmon_step (r1 r2 : Row) (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hnm : ∀ g ∈ gs, isNot g = false)
    (hw : ∀ a ∈ w, bit r1 a = true → bit r2 a = true) :
    ∀ a ∈ execute gs w, bit r1 a = true → bit r2 a = true := by
  induction gs generalizing w with
  | nil => exact hw
  | cons g gs ih =>
    apply ih (w ++ [gv w g]) (fun x hx => hleg x (by simp [hx])) (fun x hx => hnm x (by simp [hx]))
    intro a ha h1; rcases List.mem_append.mp ha with ha | ha
    · exact hw a ha h1
    · rw [List.mem_singleton.mp ha] at h1 ⊢
      have hgl := hleg g (by simp); have hgn := hnm g (by simp)
      have hgd : ∀ i, bit r1 (w.getD i zero) = true → bit r2 (w.getD i zero) = true := by
        intro i hi; rw [List.getD_eq_getElem?_getD] at hi ⊢; cases hx : w[i]? with
        | none => rw [hx] at hi; simp [bit_zero] at hi
        | some v => rw [hx] at hi; exact hw v (List.mem_of_getElem? hx) hi
      obtain ⟨op, ins⟩ := g; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgl
      rcases hgl.1 with rfl | rfl | rfl
      · rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · simp [gv, bit_one]
        · simp [gv, bit_prime, bit_one] at h1 ⊢; exact hgd i h1
        · simp [gv, bit_prime, bit_one] at h1 ⊢; exact ⟨hgd i h1.1, hgd j h1.2⟩
        · have := hgl.2; simp at this
      · rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · simp [gv, bit_zero] at h1
        · simp [gv, bit_prime, bit_zero] at h1 ⊢; exact hgd i h1
        · simp [gv, bit_prime, bit_zero] at h1 ⊢; rcases h1 with h1 | h1; exact Or.inl (hgd i h1); exact Or.inr (hgd j h1)
        · have := hgl.2; simp at this
      · simp [isNot] at hgn
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) := by
  induction gs1 generalizing w with
  | nil => rfl
  | cons g gs1 ih => exact ih (w ++ [gv w g])
theorem split_one_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧ (∀ q ∈ pre, isNot q = false) ∧ (∀ q ∈ post, isNot q = false) := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    cases hg : isNot g
    · rw [List.countP_cons, hg] at h; simp at h
      obtain ⟨pre, g', post, rfl, hg', hpre, hpost⟩ := ih h
      refine ⟨g :: pre, g', post, rfl, hg', ?_, hpost⟩
      intro q hq; rcases List.mem_cons.mp hq with rfl | hq; exact hg; exact hpre q hq
    · rw [List.countP_cons, hg] at h; simp at h
      refine ⟨[], g, gs, rfl, hg, by simp, ?_⟩
      exact h
theorem getD_mon {w : List Sig} {r1 r2 : Row} {i : Nat}
    (hw : ∀ a ∈ w, bit r1 a = true → bit r2 a = true) (h1 : bit r1 (w.getD i zero) = true) :
    bit r2 (w.getD i zero) = true := by
  rw [List.getD_eq_getElem?_getD] at h1 ⊢; cases hx : w[i]? with
  | none => rw [hx] at h1; simp [bit_zero] at h1
  | some v => rw [hx] at h1; exact hw v (List.mem_of_getElem? hx) h1
theorem in_0_false : ∀ a ∈ theInputs, bit ⟨0,by omega⟩ a = false := by
  intro a ha; simp only [theInputs, rootsW, List.map, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [bit_W]; decide)
theorem in_0_le (r : Row) : ∀ a ∈ theInputs, bit ⟨0,by omega⟩ a = true → bit r a = true := fun a ha h1 => by rw [in_0_false a ha] at h1; exact Bool.noConfusion h1
theorem in_127_true : ∀ a ∈ theInputs, bit ⟨127,by omega⟩ a = true := by
  intro a ha; simp only [theInputs, rootsW, List.map, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [bit_W]; decide)
theorem in_le_127 (r : Row) : ∀ a ∈ theInputs, bit r a = true → bit ⟨127,by omega⟩ a = true := fun a ha _ => in_127_true a ha
theorem g_bit0 : bit ⟨0,by omega⟩ graph = false := by unfold graph; rw [bit_W]; decide
theorem g_bit127 : bit ⟨127,by omega⟩ graph = true := by unfold graph; rw [bit_W]; decide
theorem tooSmall (h : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11) : False := by
  classical
  obtain ⟨C,legal,hs,correct⟩ := h
  have hs' : C.gates.length ≤ 11 := hs
  have goalEq : (execute C.gates theInputs).getD C.output zero = neg graph := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((correct (sample r)).trans (theTable r).symm)
  have hsum : C.gates.countP isNot + C.gates.countP (fun g => !isNot g) = C.gates.length := by
    induction C.gates with
    | nil => rfl
    | cons g gs ih => cases hg : isNot g <;> simp [List.countP_cons, hg] <;> omega
  by_cases hge2 : 2 ≤ C.gates.countP isNot
  · obtain ⟨k,hk,run⟩ := physical_true C legal correct
    exact excludes (u:=true) (L:=10) stopL k (by omega) run
  · by_cases h0 : C.gates.countP isNot = 0
    · have hnm : ∀ g ∈ C.gates, isNot g = false := by
        intro g hg; cases hgn : isNot g; rfl; exfalso
        have := List.countP_pos_iff.mpr ⟨g, hg, hgn⟩; omega
      have hout := hmon_step ⟨0,by omega⟩ ⟨127,by omega⟩ C.gates theInputs legal hnm (in_0_le ⟨127,by omega⟩)
      have h1 : bit ⟨0,by omega⟩ ((execute C.gates theInputs).getD C.output zero) = true := by rw [goalEq, bit_neg, g_bit0]; rfl
      have h2 := getD_mon hout h1; rw [goalEq, bit_neg, g_bit127] at h2; exact Bool.noConfusion h2
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, hgs, hgn, hpre, hpost⟩ := split_one_not C.gates h1
      have hlen_pre : pre.length ≤ 10 := by
        have := congrArg List.length hgs; simp at this; omega
      have hleg_pre : ∀ q ∈ pre, q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 := fun q hq => legal q (hgs ▸ by simp [hq])
      have hleg_post : ∀ q ∈ post, q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 := fun q hq => legal q (hgs ▸ by simp [hq])
      have hleg_g : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := legal g (hgs ▸ by simp)
      have hg_op : g.op = GateOp.not := by cases ho : g.op <;> simp [isNot, ho] at hgn ⊢
      have hex : execute C.gates theInputs = execute post (execute pre theInputs ++ [gv (execute pre theInputs) g]) := by
        rw [hgs, execute_append]; rfl
      obtain ⟨op, ins⟩ := g; simp only [] at hg_op; subst hg_op
      cases ins with
      | nil =>
        have hstep : ∀ a ∈ execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, []⟩], bit ⟨0,by omega⟩ a = true → bit ⟨127,by omega⟩ a = true := by
          intro a ha h0a; rcases List.mem_append.mp ha with ha | ha
          · exact hmon_step ⟨0,by omega⟩ ⟨127,by omega⟩ pre theInputs hleg_pre hpre (in_0_le ⟨127,by omega⟩) a ha h0a
          · rw [List.mem_singleton.mp ha]; simp [gv, neg_laws, bit_one]
        have hout := hmon_step ⟨0,by omega⟩ ⟨127,by omega⟩ post _ hleg_post hpost hstep
        have hb1 : bit ⟨0,by omega⟩ ((execute post (execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, []⟩])).getD C.output zero) = true := by
          rw [←hex, goalEq, bit_neg, g_bit0]; rfl
        have hb2 := getD_mon hout hb1; rw [←hex, goalEq, bit_neg, g_bit127] at hb2; exact Bool.noConfusion hb2
      | cons i rest =>
        have hgv : gv (execute pre theInputs) ⟨.not, i :: rest⟩ = neg ((execute pre theInputs).getD i zero) := rfl
        have heq_a : (execute pre theInputs).getD i zero = graph := by
          apply bit_ext; intro r
          have h0r := hmon_step ⟨0,by omega⟩ r pre theInputs hleg_pre hpre (in_0_le r)
          have hr63 := hmon_step r ⟨127,by omega⟩ pre theInputs hleg_pre hpre (in_le_127 r)
          cases hgr : bit r graph
          · cases har : bit r ((execute pre theInputs).getD i zero)
            · rfl
            · exfalso
              have ha63 := getD_mon hr63 har
              have hstep : ∀ v ∈ execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩], bit r v = true → bit ⟨127,by omega⟩ v = true := by
                intro v hv hrv; rcases List.mem_append.mp hv with hv | hv
                · exact hr63 v hv hrv
                · rw [List.mem_singleton.mp hv, hgv, bit_neg, har] at hrv; exact Bool.noConfusion hrv
              have hout := hmon_step r ⟨127,by omega⟩ post _ hleg_post hpost hstep
              have hb1 : bit r ((execute post (execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩])).getD C.output zero) = true := by
                rw [←hex, goalEq, bit_neg, hgr]; rfl
              have hb2 := getD_mon hout hb1; rw [←hex, goalEq, bit_neg, g_bit127] at hb2; exact Bool.noConfusion hb2
          · cases har : bit r ((execute pre theInputs).getD i zero)
            · exfalso
              have ha0 : bit ⟨0,by omega⟩ ((execute pre theInputs).getD i zero) = false := by
                cases h0a : bit ⟨0,by omega⟩ ((execute pre theInputs).getD i zero)
                · rfl
                · have := getD_mon h0r h0a; rw [har] at this; exact Bool.noConfusion this
              have hstep : ∀ v ∈ execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩], bit ⟨0,by omega⟩ v = true → bit r v = true := by
                intro v hv h0v; rcases List.mem_append.mp hv with hv | hv
                · exact h0r v hv h0v
                · rw [List.mem_singleton.mp hv, hgv, bit_neg, har]; rfl
              have hout := hmon_step ⟨0,by omega⟩ r post _ hleg_post hpost hstep
              have hb1 : bit ⟨0,by omega⟩ ((execute post (execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩])).getD C.output zero) = true := by
                rw [←hex, goalEq, bit_neg, g_bit0]; rfl
              have hb2 := getD_mon hout hb1; rw [←hex, goalEq, bit_neg, hgr] at hb2; exact Bool.noConfusion hb2
            · rfl
        have b := baseOK_ok stopB
        have out := get_rep (u:=false) (execute pre theInputs) i
        rw [heq_a] at out; unfold Repr at out; simp only [nrm_false] at out
        obtain ⟨k, S, hk, run, sub⟩ := extract (u:=false) pre theInputs hleg_pre (fun _ => hpre) graph_proper (out.resolve_right (fun h => h graph_proper))
        have ns : theInputs.all plainWord = true := b.plainR
        rw [nrm_map ns] at sub
        have eq : S = theInputs.toFinset := by
          ext a; constructor
          · exact fun h => List.mem_toFinset.mpr (sub a h)
          · intro ha; obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
        have le := List.countP_le_length (p := fun g => !isNot g) (l := pre)
        exact excludes (u:=false) (L:=11) mtopL k (by omega) (eq ▸ run)

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [17]⟩], 18⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 12 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by unfold target; decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 12 ≤ t := by
  intro t h
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  exact tooSmall ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_95580__k12_aux

theorem PEqualNP.Outside.V_meta_95580__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4441185282557424459144845985849499647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4441185282557424459144845985849499647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_95580__k12_aux.upper, PEqualNP.Outside.V_meta_95580__k12_aux.lower⟩
