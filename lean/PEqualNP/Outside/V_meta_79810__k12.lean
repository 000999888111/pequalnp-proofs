import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_79810__k12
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
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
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
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [←rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]
    exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
    exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [←Nat.eq_of_beq_eq_true h]
    exact hP x hx
  · have e := hP x hx
    rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := avail_inv hu e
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
  | 0 => 0x22222222222222222222222222222222
  | 1 => 0x0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 2 => 0x00f000f000f000f000f000f000f000f0
  | 3 => 0x0000ff000000ff000000ff000000ff00
  | _ => 0x00000000ffff000000000000ffff0000
def loM : Nat → Nat
  | 0 => 0x44444444444444444444444444444444
  | 1 => 0x30303030303030303030303030303030
  | 2 => 0x0f000f000f000f000f000f000f000f00
  | 3 => 0x00ff000000ff000000ff000000ff0000
  | _ => 0x0000ffff000000000000ffff00000000
def keM : Nat → Nat
  | 0 => 0x99999999999999999999999999999999
  | 1 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
  | 2 => 0xf00ff00ff00ff00ff00ff00ff00ff00f
  | 3 => 0xff0000ffff0000ffff0000ffff0000ff
  | _ => 0xffff00000000ffffffff00000000ffff
def shM : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.shiftLeft (Nat.land v (hiM i)) (shM i))) (Nat.shiftRight (Nat.land v (loM i)) (shM i))
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 128 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 128 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts
  decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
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
def sigL (l : List Nat) (r : Row) : Row := l.foldr (fun i r => sig i r) r
theorem sigL_surj (l : List Nat) (hl : ∀ i ∈ l, i < 5) : Function.Surjective (sigL l) := by
  induction l with
  | nil => intro r; exact ⟨r, rfl⟩
  | cons i l ih =>
    have hi : i < 5 := hl i (by simp)
    have ih' := ih (fun j hj => hl j (by simp [hj]))
    intro r
    obtain ⟨r', hr'⟩ := ih' (sig i r)
    exact ⟨r', by change sig i (sigL l r') = r; rw [hr', (swap_facts ⟨i, hi⟩ r).2]⟩
theorem permN_ok (l : List Nat) (hl : ∀ i ∈ l, i < 5) (v : Nat) : W (permN l v) = rename (sigL l) (W v) := by
  induction l generalizing v with
  | nil =>
    apply bit_ext; intro r; rw [bit_rename]; rfl
  | cons i l ih =>
    have hi : i < 5 := hl i (by simp)
    have ih' := ih (fun j hj => hl j (by simp [hj])) (swapN i v)
    change W (permN l (swapN i v)) = _
    rw [ih', swap_ok i hi v]
    apply bit_ext; intro r; rw [bit_rename, bit_rename, bit_rename]; rfl
def symOK (T : Nat) (l : List Nat) : Bool := (l.all fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  obtain ⟨hl, heq⟩ := hT
  intro k' hk run
  have r2 := live_rename run (sigL l) (sigL_surj l hl)
  rw [←permN_ok l hl T, Nat.eq_of_beq_eq_true heq] at r2
  apply h k' hk
  have : ((s.map (permN l)).map W).toFinset = (s.map W).toFinset.image (rename (sigL l)) := by
    ext v
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, permN_ok l hl]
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
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
abbrev Tabs := List CutV × List (Nat × Nat) × List KwD × List (List Nat)
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.seps (t : Tabs) : List (Nat × Nat) := t.2.1
def Tabs.kws (t : Tabs) : List KwD := t.2.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.2
def sortN (l : List Nat) : List Nat := l.foldr ins []
theorem mem_sortN {v : Nat} {l : List Nat} : v ∈ sortN l ↔ v ∈ l := by
  induction l with
  | nil => simp [sortN]
  | cons x xs ih =>
    change v ∈ ins x (sortN xs) ↔ _
    rw [mem_ins,ih]
    simp
def hintOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 500 then (match t.seps[i]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 2500 then (match t.cuts[i-500]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 5000 then (match t.kws[i-2500]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else (match t.perms[i-5000]? with
    | some l => next.any (beqL (sortN ((kidN rest a b z ka kb).map (permN l))))
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2) ||
  next.any (beqL (kidN rest a b z kk.1 kk.2))
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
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
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (List Nat)) (st : StD) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  allZip (pairOK u k next t st.1) (pairs st.1) st.2
def levelOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (List Nat)) (D : List StD) : Bool :=
  D.all (stOK u T t k next)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.seps.all (sepOK T) = true ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true
theorem TabsP.c {u R T t} (h : TabsP u R T t) : ∀ c ∈ t.cuts, CutP u R T c := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.all (sepOK T) = true := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.all (kwOK T) = true := h.2.2.1
theorem TabsP.p {u R T t} (h : TabsP u R T t) : t.perms.all (symOK T) = true := h.2.2.2
def LevelN (u : Bool) (T k : Nat) (D : List StD) : Prop :=
  ∀ st ∈ D, Impossible u (W T) k (st.1.map W).toFinset
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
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

theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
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
  obtain ⟨x,hx⟩ := allZip_ok hz p hp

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
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [cond_true,cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h1 : Nat.blt i 500
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 2500
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 5000
          · rw [h3,cond_false] at hi
            cases hg : t.perms[i-5000]? with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some l =>
              rw [hg] at hi
              obtain ⟨s,hs',e⟩ := List.any_eq_true.mp hi
              rw [←kid_fin]
              apply perm_sound l (List.all_eq_true.mp ht.p l (List.mem_of_getElem? hg))
              have : (((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map (permN l)).map W).toFinset = (s.map W).toFinset := by
                rw [←beqL_ok e]
                ext v
                simp only [List.mem_toFinset,List.mem_map,mem_sortN]
              rw [this]
              exact hn s hs'
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-2500]? with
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
                    · rw [cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (List.all_eq_true.mp ht.k q (List.mem_of_getElem? hg)) hkw
        · rw [h2,cond_true] at hi
          cases hg : t.cuts[i-500]? with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact cut_sound (ht.c q (List.mem_of_getElem? hg)) (opk ho4) nk hi
      · rw [h1,cond_true] at hi
        cases hg : t.seps[i]? with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some q =>
          rw [hg] at hi
          exact sep_sound (List.all_eq_true.mp ht.s q (List.mem_of_getElem? hg)) hi
    · obtain ⟨s,hs',e⟩ := List.any_eq_true.mp hk
      rw [←kid_fin, beqL_ok e]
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

theorem levelStep {u R T E t k D' D} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelN u T k D') (h : levelOK u T t k (D'.map Prod.fst) D = true) : LevelN u T (k+1) D := by
  intro st hst
  refine stStep hB ht ?_ (List.all_eq_true.mp h st hst)
  intro s hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  exact hI q hq
theorem chunks {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {next : List (List Nat)} (c : Nat) (D : List StD) (n : Nat) (hc : 0 < c)
    (hl : Nat.ble D.length (n*c) = true)
    (h : ∀ i, i < n → levelOK u T t k next ((D.drop (i*c)).take c) = true) : levelOK u T t k next D = true := by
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
theorem lowSearch {u R T E K D} (hB : baseOK T R E = true) (hI : LevelN u T K D)
    (h : (D.map Prod.fst).contains (R.map xN) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨q,hq,e⟩ := List.mem_map.mp h
  have := hI q hq
  rw [e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this

def w0 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w1 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w2 : Nat := 0xcccccccccccccccccccccccccccccccc
def w3 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def w4 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def w5 : Nat := 0xffffffff00000000ffffffff00000000
def w6 : Nat := 0xffccffccffccffccffccffccffccffcc
def w7 : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0
def w8 : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w9 : Nat := 0xaa88aa88aa88aa88aa88aa88aa88aa88
def w10 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w11 : Nat := 0xfafafafafafafafafafafafafafafafa
def w12 : Nat := 0x88888888888888888888888888888888
def w13 : Nat := 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w14 : Nat := 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w15 : Nat := 0xecececececececececececececececec
def w16 : Nat := 0xeee0eee0eee0eee0eee0eee0eee0eee0
def w17 : Nat := 0xffffffffffff0000ffffffffffff0000
def w18 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w19 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def w20 : Nat := 0xffffaaaaffffaaaaffffaaaaffffaaaa
def w21 : Nat := 0xffaaffaaffaaffaaffaaffaaffaaffaa
def w22 : Nat := 0xffffa0a0ffffa0a0ffffa0a0ffffa0a0
def w23 : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0
def w24 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc
def w25 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w26 : Nat := 0xfcccfcccfcccfcccfcccfcccfcccfccc
def w27 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
def w28 : Nat := 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w29 : Nat := 0xeecceecceecceecceecceecceecceecc
def w30 : Nat := 0xeeeeeeee00000000eeeeeeee00000000
def w31 : Nat := 0xfac8fac8fac8fac8fac8fac8fac8fac8
def w32 : Nat := 0xffffff00ffffff00ffffff00ffffff00
def w33 : Nat := 0x33003300330033003300330033003300
def w34 : Nat := 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
def w35 : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w36 : Nat := 0xffffccccffffccccffffccccffffcccc
def w37 : Nat := 0xfafa0000fafa0000fafa0000fafa
def w38 : Nat := 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w39 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def w40 : Nat := 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w41 : Nat := 0xffeeffeeffeeffeeffeeffeeffeeffee
def w42 : Nat := 0xffffffffaaaaaaaaffffffffaaaaaaaa
def w43 : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0
def w44 : Nat := 0xfff00000fff00000fff00000fff00000
def w45 : Nat := 0xffffcc00ffffcc00ffffcc00ffffcc00
def w46 : Nat := 0xf000f000f000f000f000f000f000f0
def w47 : Nat := 0xaaaa8888aaaa8888aaaa8888aaaa8888
def w48 : Nat := 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000
def w49 : Nat := 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w50 : Nat := 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w51 : Nat := 0xeeeceeeceeeceeeceeeceeeceeeceeec
def w52 : Nat := 0xeeeeeeeeeeee0000eeeeeeeeeeee0000
def w53 : Nat := 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w54 : Nat := 0xfca8fca8fca8fca8fca8fca8fca8fca8
def w55 : Nat := 0xffffffffff00ff00ffffffffff00ff00
def w56 : Nat := 0xee00ee00ee00ee00ee00ee00ee00ee
def w57 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w58 : Nat := 0x22aa22aa22aa22aa22aa22aa22aa22aa
def w59 : Nat := 0xaa80aa80aa80aa80aa80aa80aa80aa80
def w60 : Nat := 0xaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8
def w61 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w62 : Nat := 0xeca0eca0eca0eca0eca0eca0eca0eca0
def w63 : Nat := 0xeeeaeeeaeeeaeeeaeeeaeeeaeeeaeeea
def w64 : Nat := 0xeeeee0e0eeeee0e0eeeee0e0eeeee0e0
def w65 : Nat := 0xfefefefefefefefefefefefefefefefe
def w66 : Nat := 0xffccaa88ffccaa88ffccaa88ffccaa88
def w67 : Nat := 0xffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0
def w68 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa
def w69 : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w70 : Nat := 0x22222222222222222222222222222222
def w71 : Nat := 0x30303030303030303030303030303030
def w72 : Nat := 0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w73 : Nat := 0x50505050505050505050505050505050
def w74 : Nat := 0xa080a080a080a080a080a080a080a080
def w75 : Nat := 0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w76 : Nat := 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w77 : Nat := 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00
def w78 : Nat := 0xaf8caf8caf8caf8caf8caf8caf8caf8c
def w79 : Nat := 0xeeeeeeeee0e0e0e0eeeeeeeee0e0e0e0
def w80 : Nat := 0xeeeeeeeeee00ee00eeeeeeeeee00ee00
def w81 : Nat := 0xf000f000f000f000f000f000f000f000
def w82 : Nat := 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w83 : Nat := 0xfafafafafafa0000fafafafafafa0000
def w84 : Nat := 0xfcecfcecfcecfcecfcecfcecfcecfcec
def w85 : Nat := 0xfcfca8a8fcfca8a8fcfca8a8fcfca8a8
def w86 : Nat := 0xfcfcfcfca8a8a8a8fcfcfcfca8a8a8a8
def w87 : Nat := 0xfcfcfcfcfcfc0000fcfcfcfcfcfc0000
def w88 : Nat := 0xff88ff88ff88ff88ff88ff88ff88ff88
def w89 : Nat := 0xffccf0c0ffccf0c0ffccf0c0ffccf0c0
def w90 : Nat := 0xffccffccffcc0000ffccffccffcc0000
def w91 : Nat := 0xffecffecffecffecffecffecffecffec
def w92 : Nat := 0xfff0aaa0fff0aaa0fff0aaa0fff0aaa0
def w93 : Nat := 0xeeee0000eeee0000eeee0000eeee
def w94 : Nat := 0xfaf80000faf80000faf80000faf8
def w95 : Nat := 0x880088008800880088008800880088
def w96 : Nat := 0xc800c800c800c800c800c800c800c8
def w97 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc
def w98 : Nat := 0xfe00fe00fe00fe00fe00fe00fe00fe
def w99 : Nat := 0xff00a000ff00a000ff00a000ff00a0
def w100 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w101 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w102 : Nat := 0xcae0cae0cae0cae0cae0cae0cae0cae
def w103 : Nat := 0x222a222a222a222a222a222a222a222a
def w104 : Nat := 0x2aaa2aaa2aaa2aaa2aaa2aaa2aaa2aaa
def w105 : Nat := 0x32323232323232323232323232323232
def w106 : Nat := 0x32fa32fa32fa32fa32fa32fa32fa32fa
def w107 : Nat := 0x33007f0033007f0033007f0033007f00
def w108 : Nat := 0x33332020333320203333202033332020
def w109 : Nat := 0x33ff20a033ff20a033ff20a033ff20a0
def w110 : Nat := 0x37003700370037003700370037003700
def w111 : Nat := 0x44444444444444444444444444444444
def w112 : Nat := 0x55445544554455445544554455445544
def w113 : Nat := 0x5f4c5f4c5f4c5f4c5f4c5f4c5f4c5f4c
def w114 : Nat := 0x73507350735073507350735073507350
def w115 : Nat := 0x77707770777077707770777077707770
def w116 : Nat := 0x80808080808080808080808080808080
def w117 : Nat := 0x88808880888088808880888088808880
def w118 : Nat := 0x88aa88aa88aa88aa88aa88aa88aa88aa
def w119 : Nat := 0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def w120 : Nat := 0xa888a888a888a888a888a888a888a888
def w121 : Nat := 0xaaaa8800aaaa8800aaaa8800aaaa8800
def w122 : Nat := 0xaaaaaa80aaaaaa80aaaaaa80aaaaaa80
def w123 : Nat := 0xaaaaaa88aaaaaa88aaaaaa88aaaaaa88
def w124 : Nat := 0xaaaaaaaaaa88aa88aaaaaaaaaa88aa88
def w125 : Nat := 0xb3a0b3a0b3a0b3a0b3a0b3a0b3a0b3a0
def w126 : Nat := 0xcc88cc88cc88cc88cc88cc88cc88cc88
def w127 : Nat := 0xcceecceecceecceecceecceecceeccee
def w128 : Nat := 0xccfcccfcccfcccfcccfcccfcccfcccfc
def w129 : Nat := 0xcececececececececececececececece
def w130 : Nat := 0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w131 : Nat := 0xeac0eac0eac0eac0eac0eac0eac0eac0
def w132 : Nat := 0xeae0eae0eae0eae0eae0eae0eae0eae0
def w133 : Nat := 0xecececececec0000ecececececec0000
def w134 : Nat := 0xee00ee00ee00ee00ee00ee00ee00ee00
def w135 : Nat := 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w136 : Nat := 0xeecceecce0c0e0c0eecceecce0c0e0c0
def w137 : Nat := 0xeee0eee0eee00000eee0eee0eee00000
def w138 : Nat := 0xeeeeececeeeeececeeeeececeeeeecec
def w139 : Nat := 0xeeeeeeeeececececeeeeeeeeecececec
def w140 : Nat := 0xeeeeeeeeeecceecceeeeeeeeeecceecc
def w141 : Nat := 0xeeeeeeeeeeeecccceeeeeeeeeeeecccc
def w142 : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w143 : Nat := 0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0
def w144 : Nat := 0xf0f0c000f0f0c000f0f0c000f0f0c000
def w145 : Nat := 0xf888f888f888f888f888f888f888f888
def w146 : Nat := 0xf8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8
def w147 : Nat := 0xf8f8a8a8f8f8a8a8f8f8a8a8f8f8a8a8
def w148 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa00
def w149 : Nat := 0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w150 : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def w151 : Nat := 0xfaeafaeafaeafaeafaeafaeafaeafaea
def w152 : Nat := 0xfaf8faf8faf8faf8faf8faf8faf8faf8
def w153 : Nat := 0xfafac800fafac800fafac800fafac800
def w154 : Nat := 0xfafac8c8fafac8c8fafac8c8fafac8c8
def w155 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc00
def w156 : Nat := 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w157 : Nat := 0xfcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8
def w158 : Nat := 0xfcfcececfcfcececfcfcececfcfcecec
def w159 : Nat := 0xfcfcfcfcececececfcfcfcfcecececec
def w160 : Nat := 0xfcfcfcfcfc00fc00fcfcfcfcfc00fc00
def w161 : Nat := 0xfcfcfcfcfcccfcccfcfcfcfcfcccfccc
def w162 : Nat := 0xfcfcfcfcfcfcccccfcfcfcfcfcfccccc
def w163 : Nat := 0xfeccfeccfeccfeccfeccfeccfeccfecc
def w164 : Nat := 0xfefefefefefe0000fefefefefefe0000
def w165 : Nat := 0xffc0aa80ffc0aa80ffc0aa80ffc0aa80
def w166 : Nat := 0xffccff80ffccff80ffccff80ffccff80
def w167 : Nat := 0xffeaffeaffeaffeaffeaffeaffeaffea
def w168 : Nat := 0xffeeffeef0e0f0e0ffeeffeef0e0f0e0
def w169 : Nat := 0xffeeffeeffee0000ffeeffeeffee0000
def w170 : Nat := 0xfff0fff0fff00000fff0fff0fff00000
def w171 : Nat := 0xfffcfffcfffcfffcfffcfffcfffcfffc
def w172 : Nat := 0xffff3030ffff3030ffff3030ffff3030
def w173 : Nat := 0xffffa080ffffa080ffffa080ffffa080
def w174 : Nat := 0xfffff000fffff000fffff000fffff000
def w175 : Nat := 0xffffffc0ffffffc0ffffffc0ffffffc0
def w176 : Nat := 0xffffffccffffffccffffffccffffffcc
def w177 : Nat := 0xffffffffa0a0a0a0ffffffffa0a0a0a0
def w178 : Nat := 0xffffffffccccccccffffffffcccccccc
def s1_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by intro s hs; cases hs
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[(3,1),(3,2),(5,1),(5,4),(6,2),(6,4)],[],[])
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGood s1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s1_D3 : List StD := [
([w1,w2,w0],[[5,3,0,1],[4,1,2,3],[2,0,4,5]])]
def s1_D2 : List StD := []
theorem s1_I2 : LevelN true s1_T 2 s1_D2 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_C3x0 : levelOK true s1_T s1_t 2 (s1_D2.map Prod.fst) ((s1_D3.drop (0*32)).take 32) = true := by decide +kernel
theorem s1_I3 : LevelN true s1_T 3 s1_D3 := levelStep s1_B s1_W s1_I2 (chunks 32 s1_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s1_C3x0
  ))
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_I3 (by decide +kernel)
def s2_T : Nat := 0xe880e880e880e880e880e880e880e880
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
theorem s2_S0 : SliceN true s2_R s2_T (0xff00000000000000ff00,4,[0,1,2]) := mkSlice (w:=8) s2_B s1_B s1_L (by decide +kernel)
theorem s2_S1 : SliceN true s2_R s2_T (0xf0f0000000000000f0f0,4,[0,1,3]) := mkSlice (w:=4) s2_B s1_B s1_L (by decide +kernel)
theorem s2_S2 : SliceN true s2_R s2_T (0xcccc000000000000cccc,4,[0,2,3]) := mkSlice (w:=2) s2_B s1_B s1_L (by decide +kernel)
theorem s2_S3 : SliceN true s2_R s2_T (0xaaaa000000000000aaaa,4,[1,2,3]) := mkSlice (w:=1) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(0xff00000000000000ff00,4,[0,1,2]),(0xf0f0000000000000f0f0,4,[0,1,3]),(0xcccc000000000000cccc,4,[0,2,3]),(0xaaaa000000000000aaaa,4,[1,2,3])]
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨s2_S0,s2_S1,s2_S2,s2_S3,by simp⟩
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(3,[]),(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[(14,6),(14,12),(14,10),(13,12),(11,3),(7,3),(7,5),(11,10),(13,5),(13,9),(7,6),(11,9)],[],[[1,2,0,1],[2],[0],[0,1],[0,2],[0,2,1],[1],[1,2,0,1,0],[2,1],[2,1,0]])
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGood s2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s2_D6 : List StD := [
([w1,w2,w0,w4],[[1,3,500,6,502],[5006,2,7,501,5,502],[5008,0,10,503,4,502],[5003,9,11,501,2,500],[5005,8,6,503,0,500],[5000,4,5,503,0,501]])]
noncomputable def s2_D5 : List StD := [
([w12,w1,w2,w0,w4],[[500],[502],[2,5,501,5000],[0,5001,4,503,5007],[500,502],[2,5,3,502],[0,5001,4,3,502],[9,5002,2,1,500],[8,5004,0,1,500],[4,5,0,2]])]
noncomputable def s2_D4 : List StD := [
([w116,w1,w2,w0,w4],[[10],[6],[5],[0,503,5009],[1,7,3],[2,3,7],[0,3,4],[9,1,2],[8,1,0],[4,2,0]]),
([w100,w1,w2,w0,w4],[[7],[1,6],[2,5],[0,4],[1,6],[2,3,5],[0,3,4],[11,1],[6,1],[5,2]]),
([w12,w10,w2,w0,w4],[[3,501,7],[6],[2,501,7],[0,7,4],[1,500,3],[5],[0,3,8],[1,2],[8,1,0],[4,2,0]])]
noncomputable def s2_D3 : List StD := [
([w104,w2,w0,w4],[[1,6],[2,3,7],[0,3,10],[9,1,2],[6,1],[5,2]]),
([w12,w10,w61,w4],[[3,501,7],[1,501,6],[0,7,4],[1,500,3],[0,3,8],[4,1,0]])]
def s2_D2 : List StD := []
theorem s2_I2 : LevelN true s2_T 2 s2_D2 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_C3x0 : levelOK true s2_T s2_t 2 (s2_D2.map Prod.fst) ((s2_D3.drop (0*32)).take 32) = true := by decide +kernel
theorem s2_I3 : LevelN true s2_T 3 s2_D3 := levelStep s2_B s2_W s2_I2 (chunks 32 s2_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s2_C3x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_C4x0 : levelOK true s2_T s2_t 3 (s2_D3.map Prod.fst) ((s2_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s2_I4 : LevelN true s2_T 4 s2_D4 := levelStep s2_B s2_W s2_I3 (chunks 32 s2_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s2_C4x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_C5x0 : levelOK true s2_T s2_t 4 (s2_D4.map Prod.fst) ((s2_D5.drop (0*32)).take 32) = true := by decide +kernel
theorem s2_I5 : LevelN true s2_T 5 s2_D5 := levelStep s2_B s2_W s2_I4 (chunks 32 s2_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s2_C5x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_C6x0 : levelOK true s2_T s2_t 5 (s2_D5.map Prod.fst) ((s2_D6.drop (0*32)).take 32) = true := by decide +kernel
theorem s2_I6 : LevelN true s2_T 6 s2_D6 := levelStep s2_B s2_W s2_I5 (chunks 32 s2_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s2_C6x0
  ))
theorem s2_L : LowN true s2_R s2_T 7 := lowSearch s2_B s2_I6 (by decide +kernel)
def s3_T : Nat := 0xa880a880a880a880a880a880a880a880
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
theorem s3_S0 : SliceN true s3_R s3_T (0xaaaa000000000000aaaa,4,[1,2,3]) := mkSlice (w:=1) s3_B s1_B s1_L (by decide +kernel)
def s3_Z : List SliceD := [(0xaaaa000000000000aaaa,4,[1,2,3])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_S0,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[(7,3),(7,5),(11,3),(11,9),(13,5),(13,9)],[],[])
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGood s3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s3_D4 : List StD := [
([w1,w2,w0,w4],[[500],[500],[500],[5,3,0,1],[4,1,2,3],[2,0,4,5]])]
def s3_D3 : List StD := []
theorem s3_I3 : LevelN true s3_T 3 s3_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s3_C4x0 : levelOK true s3_T s3_t 3 (s3_D3.map Prod.fst) ((s3_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s3_I4 : LevelN true s3_T 4 s3_D4 := levelStep s3_B s3_W s3_I3 (chunks 32 s3_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s3_C4x0
  ))
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_I4 (by decide +kernel)
def s4_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
theorem s4_S0 : SliceN true s4_R s4_T (0xff00000000000000ff,4,[0,1,2]) := mkSlice (w:=0) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceD := [(0xff00000000000000ff,4,[0,1,2])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_S0,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[(6,2),(6,4),(3,1),(3,2),(5,1),(5,4),(9,1)],[],[])
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGood s4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s4_D4 : List StD := [
([w1,w2,w0,w4],[[1,5,2,3],[0,3,4,5],[500],[4,2,0,1],[6,1,500],[6,0,500]])]
def s4_D3 : List StD := []
theorem s4_I3 : LevelN true s4_T 3 s4_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s4_C4x0 : levelOK true s4_T s4_t 3 (s4_D3.map Prod.fst) ((s4_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s4_I4 : LevelN true s4_T 4 s4_D4 := levelStep s4_B s4_W s4_I3 (chunks 32 s4_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s4_C4x0
  ))
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_I4 (by decide +kernel)
def s5_T : Nat := 0xeee8eee8eee8eee8eee8eee8eee8eee8
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
theorem s5_S0 : SliceN true s5_R s5_T (0xff00000000000000ff,4,[0,1,2]) := mkSlice (w:=0) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(0xff00000000000000ff,4,[0,1,2])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_S0,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[(5,4),(6,2),(6,4),(10,2),(3,1),(3,2),(5,1),(9,1),(9,8),(10,8)],[],[])
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGood s5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s5_D4 : List StD := [
([w1,w2,w0,w4],[[2,0,4,5],[1,5,6,0],[3,0,7,8],[6,4,1,2],[7,2,3,9],[3,1,500]])]
def s5_D3 : List StD := []
theorem s5_I3 : LevelN true s5_T 3 s5_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s5_C4x0 : levelOK true s5_T s5_t 3 (s5_D3.map Prod.fst) ((s5_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s5_I4 : LevelN true s5_T 4 s5_D4 := levelStep s5_B s5_W s5_I3 (chunks 32 s5_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s5_C4x0
  ))
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_I4 (by decide +kernel)
def s6_T : Nat := 0xeac8eac8eac8eac8eac8eac8eac8eac8
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by intro s hs; cases hs
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[(6,4),(3,1),(3,2),(6,2),(9,1),(3,10),(6,10),(6,12),(9,0),(9,12)],[],[])
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGood s6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s6_D3 : List StD := [
([w1,w2,w0,w4],[[0,1],[2,9,3],[2,5,8],[1,0],[0,7,4],[3,6,4]])]
def s6_D2 : List StD := []
theorem s6_I2 : LevelN true s6_T 2 s6_D2 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s6_C3x0 : levelOK true s6_T s6_t 2 (s6_D2.map Prod.fst) ((s6_D3.drop (0*32)).take 32) = true := by decide +kernel
theorem s6_I3 : LevelN true s6_T 3 s6_D3 := levelStep s6_B s6_W s6_I2 (chunks 32 s6_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s6_C3x0
  ))
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_I3 (by decide +kernel)
def s7_T : Nat := 0xeac8e880eac8e880eac8e880eac8e880
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
theorem s7_S0 : SliceN true s7_R s7_T (0xffff000000000000ffff,7,[0,1,2,3]) := mkSlice (w:=0) s7_B s2_B s2_L (by decide +kernel)
theorem s7_S1 : SliceN true s7_R s7_T (0xff00ff0000000000ff00ff,5,[1,0,2,4]) := mkSlice (w:=0) s7_B s3_B s3_L (by decide +kernel)
theorem s7_S2 : SliceN true s7_R s7_T (0xff00ff0000000000ff00ff00,5,[0,1,2,4]) := mkSlice (w:=8) s7_B s4_B s4_L (by decide +kernel)
theorem s7_S3 : SliceN true s7_R s7_T (0xf0f0f0f000000000f0f0f0f,5,[0,1,3,4]) := mkSlice (w:=0) s7_B s3_B s3_L (by decide +kernel)
theorem s7_S4 : SliceN true s7_R s7_T (0xf0f0f0f000000000f0f0f0f0,5,[1,0,3,4]) := mkSlice (w:=4) s7_B s4_B s4_L (by decide +kernel)
theorem s7_S5 : SliceN true s7_R s7_T (0xcccccccc00000000cccccccc,5,[0,2,3,4]) := mkSlice (w:=2) s7_B s5_B s5_L (by decide +kernel)
theorem s7_S6 : SliceN true s7_R s7_T (0xaaaaaaaa00000000aaaaaaaa,5,[1,3,2,4]) := mkSlice (w:=1) s7_B s5_B s5_L (by decide +kernel)
theorem s7_S7 : SliceN true s7_R s7_T (0xf0f0000000000000f0f0,4,[0,1,3]) := mkSlice (w:=4) s7_B s1_B s1_L (by decide +kernel)
theorem s7_S8 : SliceN true s7_R s7_T (0xcccc000000000000cccc,4,[0,2,3]) := mkSlice (w:=2) s7_B s1_B s1_L (by decide +kernel)
theorem s7_S9 : SliceN true s7_R s7_T (0xcc00cc0000000000cc00cc,4,[0,2,4]) := mkSlice (w:=2) s7_B s1_B s1_L (by decide +kernel)
theorem s7_S10 : SliceN true s7_R s7_T (0xa0a0a0a000000000a0a0a0a,4,[1,3,4]) := mkSlice (w:=1) s7_B s1_B s1_L (by decide +kernel)
theorem s7_S11 : SliceN true s7_R s7_T (0xffff000000000000ffff0000,4,[0,1,2,3]) := mkSlice (w:=16) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(0xffff000000000000ffff,7,[0,1,2,3]),(0xff00ff0000000000ff00ff,5,[1,0,2,4]),(0xff00ff0000000000ff00ff00,5,[0,1,2,4]),(0xf0f0f0f000000000f0f0f0f,5,[0,1,3,4]),(0xf0f0f0f000000000f0f0f0f0,5,[1,0,3,4]),(0xcccccccc00000000cccccccc,5,[0,2,3,4]),(0xaaaaaaaa00000000aaaaaaaa,5,[1,3,2,4]),(0xf0f0000000000000f0f0,4,[0,1,3]),(0xcccc000000000000cccc,4,[0,2,3]),(0xcc00cc0000000000cc00cc,4,[0,2,4]),(0xa0a0a0a000000000a0a0a0a,4,[1,3,4]),(0xffff000000000000ffff0000,4,[0,1,2,3])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_S0,s7_S1,s7_S2,s7_S3,s7_S4,s7_S5,s7_S6,s7_S7,s7_S8,s7_S9,s7_S10,s7_S11,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(5,[]),(4,[]),(9,[]),(6,[]),(10,[]),(0,[(0,0,2)]),(11,[]),(0,[(1,1,3),(0,0,4)]),(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(1,0,2)]),(0,[(0,2,3)]),(1,[(0,1,0)]),(0,[(0,0,3)]),(0,[(2,0,1)]),(0,[(3,1,2)]),(0,[(1,1,2)]),(0,[(2,0,3)]),(0,[(2,2,3)]),(0,[(1,0,2),(2,4,3)]),(0,[(1,0,2),(3,1,4)]),(0,[(1,1,3),(0,4,2)]),(0,[(1,2,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(3,[(2,0,3)]),(0,[(1,0,1),(0,4,2)]),(0,[(1,1,0),(2,4,3)]),(0,[(3,0,1)]),(1,[(0,0,2)]),(3,[(3,1,0)]),(7,[]),(8,[]),(1,[(0,0,1)]),(3,[(2,0,2)]),(0,[(1,1,2),(0,0,4)]),(0,[(1,2,3),(0,0,4)]),(0,[(3,0,2)]),(0,[(3,1,3),(3,4,0)]),(3,[(0,0,1)]),(4,[(1,1,3)]),(5,[(1,2,3)]),(0,[(0,0,2),(0,1,3)]),(0,[(0,0,2),(1,1,3)]),(0,[(0,0,2),(1,1,3),(0,0,5)]),(0,[(0,0,2),(2,1,3)]),(0,[(0,0,2),(3,1,3)]),(0,[(0,0,3),(0,0,1)]),(0,[(0,1,3),(2,0,3)]),(0,[(0,1,3),(3,4,0)]),(0,[(1,0,2),(1,1,3)]),(0,[(1,0,2),(2,1,3)]),(0,[(1,0,2),(3,1,3)]),(0,[(1,1,3)]),(0,[(2,0,2)]),(0,[(2,1,2),(3,4,0)]),(0,[(2,1,3),(2,0,3)]),(0,[(2,3,2),(3,4,0)]),(0,[(3,1,2),(0,0,1)]),(1,[(2,0,2)]),(2,[(1,1,3)]),(2,[(1,2,3)]),(3,[(0,0,2)]),(3,[(2,0,1)]),(3,[(3,2,0)]),(4,[(2,0,3)]),(6,[(1,2,3)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[(19,3),(14,12),(14,6),(14,10),(13,12),(7,3),(25,9),(22,6),(7,5),(11,10),(11,3),(13,5),(13,9),(7,6),(11,9),(25,24),(22,18),(22,20),(25,28),(19,18),(25,17),(22,21),(11,1),(19,17),(22,28),(7,2),(7,4),(22,26),(27,26),(29,21),(7,1),(11,2),(19,21),(19,26),(13,1),(13,4),(13,21),(13,28),(19,1),(25,1),(25,26),(29,28),(30,10)],[],[[0,2]])
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGood s7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s7_D8 : List StD := [
([w1,w2,w0,w4,w3],[[1,4,8,13,5000],[3,9,5,4,5000],[2,13,5000,10,4],[511,0,7],[5000,12,14,3,1],[5000,11,8,2,1],[511,0,6],[10,5,2,3,5000],[511,7,0],[511,6,0]])]
noncomputable def s7_D7 : List StD := [
([w12,w1,w2,w0,w4,w3],[[503],[506],[507,3,5,504,5000],[505,2,5000,10,501],[512,0,7],[503,506,21,1,4],[507,3,15,5,4],[505,2,506,4,10],[512,0,7],[507,12,503,1,5000,3],[505,11,17,2,1],[512,0,6],[505,10,2,3,507],[512,7,0],[512,6,0]]),
([w1,w2,w8,w0,w4,w3],[[503,506,21],[503,532],[506,9,13],[506,13,9],[513,0,7],[503,1],[503,14,8],[503,8,14],[513,0,6],[503,502,504,5000],[503,500,5000,501],[513,0,503],[505,2,10],[513,7,0],[513,6,0]]),
([w70,w1,w2,w0,w4,w3],[[503,512],[503,8],[503,504,12,502],[503,501,11,500],[518,6,0],[503,1,506,26],[507,3,9,5,13],[505,10,2],[518,0,7],[503,507,12,1],[503,17,1],[518,0,6],[505,2,10],[518,7,0],[518,6,0]]),
([w10,w1,w2,w0,w4,w3],[[502,558],[502,503,8,5000],[502,5],[502,501,11,500],[508,502],[507,15,9],[502,506,18,3],[507,19,9],[508,0,7],[502,3,5000,1],[11,8,2,1],[508,0,6],[502,3,16],[508,7,0],[508,6,0]]),
([w1,w2,w0,w11,w4,w3],[[506,4,13],[502,506,18,4],[502],[506,13,4],[514,0,7],[502,12,504,5],[504,5000,503],[5000,11,8,2,1],[514,0,6],[504,3],[502,5,504,12],[514,7,0],[504,500,5000,501],[514,0,504],[514,6,0]]),
([w24,w1,w2,w0,w4,w3],[[501,506,13,505],[500],[501,504,5,502],[501,2],[527,0,6],[505,1,14],[3,9,5,4],[500,505,11,501],[527,0,7],[505,14,1],[500,11,501,503,22],[527,0,6],[500,20,501,11],[527,7,0],[527,6,0]]),
([w33,w1,w2,w0,w4,w3],[[500,506,4],[500,557],[500,504,12,502],[500,11],[528,6,0],[503,17,8],[3,9,5,4,5000],[500,10,2],[528,0,7],[503,23,8],[500,2,503,22],[528,0,6],[500,2,10],[528,7,0],[528,6,0]]),
([w19,w1,w2,w0,w4,w3],[[500,521],[500,503,14,505],[500,504,12,502],[500,10],[517,6,0],[505,1,8],[507,3,19,5,13],[500,506,33,2],[517,0,7],[505,14,1],[500,2,505,1],[517,0,6],[500,2,507,3],[517,7,0],[517,6,0]]),
([w1,w2,w0,w13,w4,w3],[[503,1,8],[502,3,504,5],[504,15,506],[505,10,2],[520,0,7],[502,503,32,1],[502],[503,8,1],[520,0,6],[504,12],[502,5,504,3],[520,7,0],[504,500,20,501],[520,0,6],[520,6,0]]),
([w27,w1,w2,w0,w4,w3],[[500],[501,503,8,5000],[501,504,5,502],[501,10],[521,0,7],[1,4,506,9,505],[507,3,9,5,4],[500,2,501,506,31],[521,0,7],[507,12,505,1,3],[500,8,501,2],[521,0,6],[500,507,5,501,2],[521,7,0],[521,6,0]]),
([w71,w1,w2,w0,w4,w3],[[502,506,4,507],[502,520],[502,12],[502,501,11,500],[519,502],[503,507,4],[502,5,3],[505,10,2],[519,0,7],[502,3,503,30],[503,23,14],[519,0,6],[502,3,5],[519,7,0],[519,6,0]]),
([w1,w2,w81,w0,w4,w3],[[505,1,8],[500,506,4,507],[502,5,16],[500,10,507,4],[515,0,7],[500,503,1,505],[502,5,505,1],[500,10,20],[515,0,6],[500,522],[500,2],[515,500],[500,502,27],[515,7,0],[515,6,0]]),
([w1,w2,w0,w4,w7,w3],[[1,4,505,8,507],[502,3,504,12],[500,2,501,11],[501,19,506],[526,0,7],[502,12,504,3],[500,11,501,2],[501,5000,23,503],[526,0,6],[500,502,27,3,2],[500],[526,7,0],[501,10],[526,6,0],[526,7,0]]),
([w46,w1,w2,w0,w4,w3],[[501,506,13,507],[501,503,8,5000],[500],[501,2],[522,7,0],[507,4,13],[502,12,3],[500,507,13,4],[522,0,7],[502,3,12],[500,20,501,10],[522,0,6],[500,10,501,502,34],[522,7,0],[522,6,0]])]
noncomputable def s7_D6 : List StD := [
([w12,w1,w2,w0,w53,w4,w3],[[13],[8],[507,504],[502],[2,10],[7,0],[21,1,4],[15,4],[15,4],[2,4,10],[4,0,7],[507,1],[506,1,562],[11,1,2],[1,0,6],[3],[5,2,10],[5,7,0],[20,2],[6,0],[2,6,0]]),
([w95,w12,w1,w2,w0,w4,w3],[[500],[505],[5000],[3,5],[10],[7,0],[9],[14],[3,5],[2,501,505],[7,0],[21,1,4],[3,4,5],[2,4,11],[4,0,7],[12,1,3],[11,1,2],[1,0,6],[5,3],[3,7,0],[2,6,0]]),
([w27,w12,w1,w2,w0,w4,w3],[[501,500],[551],[1,503,5000],[3,5],[10],[7,0],[9],[8],[3,5],[2,501,500],[7,0],[40,1,4],[3,4,5],[2,4,35],[4,0,7],[12,1,3],[17,1],[1,0,6],[5,3],[3,7,0],[2,6,0]]),
([w12,w1,w2,w0,w4,w7,w3],[[13],[8],[3,504,502],[2,501,500],[501],[7,0],[21,1,4],[3,4,12],[2,4,11],[4,506],[4,0,7],[12,1,3],[11,1,2],[5000,1,503],[1,0,6],[27,3,2],[5],[3,7,0],[10],[2,6,0],[0,7]]),
([w1,w2,w49,w4,w3],[[503,506,21],[502,5,3],[506,13,9],[530,0,7],[502,3,12],[503,8,14],[530,0,6],[502,3,5],[530,7,0],[530,6,0]]),
([w56,w1,w2,w0,w3],[[501,10,2],[501,2,11],[501,2,10],[531,0,6],[503,1,8],[506,9,4],[531,0,7],[503,14,1],[531,0,6],[531,7,0]]),
([w93,w1,w2,w0,w4],[[513,506],[513,503],[536,0,7],[536,0,6],[503,17,8],[506,9,13],[506,13,9],[503,14,8],[503,8,14],[505,2,10]]),
([w58,w1,w2,w0,w4,w3],[[500],[1,501,8,513,518],[3,502,5,504],[2,500,11],[7,553,0],[1,505,8],[3,9,5,5000],[2,500,11],[7,9,0,28],[12,23,3,1],[11,8,2,1],[6,1,0,17],[20,5,2,3],[0,3,7,16],[0,2,6,20]]),
([w1,w2,w0,w4,w22],[[507,15,9],[508,502,570,18,3],[507,19,9],[508,544],[502,3,5000,1],[5000,11,8,2,1],[5000,6,1,509,0],[502,3,16],[508,502],[5000,0,2,509,6]]),
([w27,w1,w39,w2,w0,w3],[[500],[501,500,10],[17,11,8,503],[3,20,5,11],[7,11,0,20],[2,4,506,9],[17,4,8,9],[3,9,5,4],[7,4,0,15],[500,560],[5,500,2,538,3],[0,2,500,552],[12,23,3,8],[6,8,0,17],[0,3,7,16]]),
([w10,w1,w39,w2,w0,w4,w3],[[4],[500,502],[17,8],[5],[20,11],[0,5000,546],[15,9],[15,8,9],[18,3,9],[19,9],[9,0,7],[1],[16,3],[2],[0,508],[23,8],[24,11,8],[8,0,6],[16,3],[3,7,0],[0,6]]),
([w10,w1,w2,w0,w4,w6,w3],[[4],[1,503,5000],[5],[2,501,500],[502,501,5000],[0,5000,547],[1,9,14],[18,3,9],[2,9,10],[9,506],[9,0,7],[14,1],[24,1,2],[8],[1,0,6],[10,3,2],[502,3,504],[3,7,0],[11],[2,6,0],[508,0,5000]]),
([w24,w10,w1,w2,w0,w4,w3],[[501,505],[9,19],[8],[3,16],[2],[6,0],[4],[1,503],[5],[20,11],[0,549],[1,9,14],[18,3,9],[19,9],[9,0,7],[14,1],[11,1,22],[1,0,6],[16,3],[3,7,0],[0,6]]),
([w33,w10,w1,w2,w0,w4,w3],[[500,502],[9,15],[1],[3,504,502],[11],[0,6],[4],[17,8],[5],[2,501,500],[0,550],[15,8,9],[18,3,9],[2,9,10],[9,0,7],[23,8],[8,2,22],[8,0,6],[10,3,2],[3,7,0],[2,6,0]]),
([w9,w1,w2,w0,w4,w3],[[501],[1,512,14,500,532],[3,502,5,504],[2,517,10,501],[7,510,0],[1,503,14],[3,5,5000],[2,516,10,501],[7,510,0],[12,14,3,1],[503,17,1],[6,1,0,17],[10,5,2,3],[0,3,7,16],[0,2,6,510]]),
([w9,w2,w0,w4,w3],[[503,1,14],[3,9,5,4,5000],[516,2,501,10],[510,0,7],[503,14,1],[516,503,21,1],[510,0,6],[516,10,501,2],[510,7,0],[510,6,0]]),
([w105,w1,w0,w4,w3],[[503,8,1],[534,3,504,12],[503,1,8],[524,6,0],[534,3,524,504,5],[506,13,4],[524,0,7],[534,5,504,3],[524,7,0],[524,6,0]]),
([w1,w2,w0,w11,w4,w6,w3],[[1,13,4],[18,4,5],[9],[13,4],[4,506],[4,0,7],[12,1,5],[5000,1,503],[24,1,2],[8],[1,0,6],[3],[5,2,10],[502,5,504],[5,7,0],[500,2,501],[501,504],[554,0],[11],[2,6,0],[514,0,5000]]),
([w24,w1,w2,w0,w11,w4,w3],[[4,13],[8],[12,5],[501,504,505],[2],[6,0],[1,13,4],[18,4,5],[9],[13,4],[4,0,7],[12,1,5],[1,503],[11,1,22],[1,0,6],[3],[5,12],[5,7,0],[500,11,501],[555,0],[0,6]]),
([w33,w1,w2,w0,w11,w4,w3],[[13,4],[1],[5,12],[500,504,5000],[11],[0,6],[4,8,13],[18,4,5],[9],[13,4],[4,0,7],[12,8,5],[8,503],[8,2,22],[8,0,6],[3],[5,2,10],[5,7,0],[500,2,501],[556,0],[2,6,0]]),
([w1,w2,w35,w4,w3],[[503,1,14],[502,5,3],[533,2,501,10],[525,0,7],[502,3,12],[533,20,525,501,2],[525,0,6],[533,10,501,2],[525,7,0],[525,6,0]]),
([w68,w1,w2,w0,w3],[[501,10,2],[501,2,11],[501,2,10],[523,0,6],[506,4,13],[538,3,523,504,5],[523,0,7],[538,12,504,3],[523,0,6],[523,7,0]]),
([w37,w1,w2,w0,w4],[[514,529],[535,6,0],[514,504],[535,0,6],[506,4,13],[529,16,514,504,5],[506,13,4],[529,12,504,5],[11,8,2,1],[529,5,504,12]]),
([w24,w57,w1,w2,w0,w4,w3],[[501,505],[4,13],[8],[3,16],[2],[6,0],[9],[1,14],[5],[11,20],[7,0],[1,13,4],[3,4,25],[13,4],[4,0,7],[14,1],[11,1,22],[1,0,6],[16,3],[3,7,0],[0,6]]),
([w24,w73,w1,w2,w0,w4,w3],[[501,505],[9,19],[8],[12,5],[2],[6,0],[4],[14,1],[3],[11,501,500],[0,7],[1,9,14],[9,5,25],[19,9],[9,0,7],[12,1,5],[11,1,22],[1,0,6],[5,12],[5,7,0],[0,6]]),
([w118,w1,w2,w0,w4,w3],[[500],[1,512,8,501,532],[3,502,5,504],[2,500,10],[7,542,0],[1,4,8,503],[3,15,5,4],[2,500,10],[7,4,0,15],[12,23,3,1],[500,2,503,1],[6,1,0,17],[10,5,2,3],[0,3,7,16],[0,2,6,542]]),
([w33,w73,w1,w2,w0,w4,w3],[[500,502],[9,15],[1],[5,12],[11],[0,6],[4],[8,17],[3],[10,2],[0,7],[15,8,9],[9,5,25],[2,9,10],[9,0,7],[12,8,5],[8,2,22],[8,0,6],[5,2,10],[5,7,0],[2,6,0]]),
([w38,w1,w2,w0,w4,w3],[[504],[1,512,8,502,532],[3,508,5,504],[2,500,10,501],[7,539,0],[1,15,8,503],[3,15,5,504],[2,505,10],[7,539,0],[503,543,32,1],[11,8,2,1],[6,1,0,17],[10,5,2,3],[0,3,7,16],[0,2,6,20]]),
([w75,w1,w2,w0,w4,w3],[[504],[1,502,8,513,518],[3,508,12,504],[2,500,11,501],[0,559,6],[1,8,9,507],[3,9,12,504],[2,19,10,9],[7,9,0,19],[12,534,3,1],[11,8,2,1],[6,1,0,17],[10,16,2,3],[0,3,7,16],[0,2,6,20]]),
([w27,w101,w1,w2,w0,w4,w3],[[501,504],[13],[1,8],[12,504,502],[10],[7,0],[4,9],[14],[3],[2,501,500],[7,0],[1,8],[9,4],[2,4,31],[4,0,7],[12,1,30],[8,1],[1,0,6],[505,2,12],[0,7],[2,6,0]]),
([w1,w2,w0,w4,w172],[[503,17,14],[502,5,3],[505,10,2],[536,0,7],[502,3,503,17],[503,17,14],[519,569],[502,3,5],[519,502],[536,6,0]]),
([w1,w2,w0,w4,w174],[[505,1,8],[502,5,16],[500,10,507,4],[507,13,4],[502,5,505,1],[500,10,20],[505,8,1],[515,500,36,10],[515,565],[515,500]]),
([w18,w1,w2,w0,w4,w3],[[501],[1,8,503,5000],[3,508,12,500,541],[2,517,11,501],[0,540,6],[1,8,19,507],[3,19,12,504],[2,19,11,501],[7,540,0],[12,14,3,1],[11,8,2,1],[6,1,0,17],[566,16,2,3],[0,3,7,16],[0,2,6,29]]),
([w119,w1,w2,w0,w4,w3],[[500],[1,505,8],[3,508,5,501,541],[2,500,11],[7,561,0],[1,15,8,9],[3,9,5,504],[2,500,11],[7,9,0,15],[505,14,1],[11,8,2,1],[6,1,0,17],[500,2,568,3],[0,3,7,16],[0,2,6,29]])]
noncomputable def s7_D5 : List StD := [
([w12,w75,w2,w0,w4,w3],[[4,511,13],[8],[3,504,9],[2,9,10],[9,0,7],[1,21,4],[3,4,5],[2,4,11],[4,6,0],[12,1,3],[11,1,2],[1,0,6],[10,3,2],[3,7,0],[2,6,0]]),
([w117,w1,w2,w0,w4,w3],[[13],[8],[3,500,5],[2,501,10],[0,509,511],[1,21,4],[3,4,12],[2,4,11],[4,0,7],[12,1,3],[11,1,2],[1,0,6],[16,3],[3,7,0],[2,6,0]]),
([w115,w1,w2,w0,w4,w3],[[13,19,4],[8,23,1],[5,3],[10,2],[0,7],[1,21,4],[3,4,5],[2,4,10],[4,0,7],[12,1,3],[11,1,2],[1,0,6],[5,3],[3,7,0],[2,6,0]]),
([w12,w18,w2,w0,w4,w3],[[4,501,13],[8],[3,504,19],[2,33,19],[7,0],[1,21,4],[3,4,5],[2,4,10],[4,6,0],[12,1,3],[11,1,2],[1,0,6],[16,3],[3,7,0],[2,6,0]]),
([w58,w2,w0,w11,w4,w3],[[1,8],[18,4,5],[15],[13,4],[4,0,7],[12,1,5],[1,9],[8,1],[1,0,6],[3],[5,2,12],[5,7,0],[500,9],[9,0,28],[2,6,0]]),
([w24,w72,w1,w0,w4,w3],[[1,500],[4,8,26],[3,8,16],[2],[8,0,6],[1,13,4],[5,1,3],[11,1,22],[1,0,6],[3,4,9],[19,4],[4,0,7],[16,3],[3,7,0],[0,6]]),
([w27,w1,w2,w0,w45],[[500],[17,11,8,545],[3,20,5,11],[2,11,0,20],[17,4,8,9],[3,9,5,4],[2,4,0,9],[12,23,3,8],[6,8,2,17],[0,5,2,3]]),
([w10,w1,w2,w0,w4,w45],[[4],[17,8],[5],[20,11],[0,509,5000],[15,8,9],[18,3,9],[19,9],[7,9,0],[23,8],[8,24,11],[8,0,1],[16,3],[0,3,7],[0,6]]),
([w1,w2,w0,w11,w4,w45],[[4,8,13],[18,4,5],[9],[13,4],[4,0,7],[12,8,5],[5000,8,545],[8,24,11],[8,0,1],[3],[5,12],[5,7,0],[500,11,564],[0,509],[0,6]]),
([w24,w1,w2,w0,w4,w22],[[9,19],[8],[3,16],[2],[6,0],[1,9,14],[3,18,9],[19,9],[9,0,4],[14,1],[11,1,22],[1,0,6],[16,3],[3,7,5],[0,11,6]]),
([w33,w1,w2,w0,w4,w22],[[9,15],[1],[3,544,502],[11],[0,6],[21,9,8],[3,18,9],[2,9,10],[9,0,4],[23,8],[8,2,22],[6,8,0],[10,3,2],[3,7,5],[2,6,0]]),
([w121,w1,w2,w0,w4,w45],[[9],[8,23],[3,5000],[11,20],[0],[4,8,13],[3,4,5],[13,4],[37,7,4],[12,8,3],[8,24,11],[8,7,1],[5,3],[5,3],[7,20,2]]),
([w108,w1,w2,w0,w4,w22],[[9,15],[8],[3,508,502],[2,11],[6],[1,9,14],[3,18,9],[2,9,10],[9,0,13],[14,1],[11,1,2],[1,0,38],[10,3,2],[3,7,5],[2,11]]),
([w1,w2,w144,w0,w4,w45],[[4,8,13],[4,41],[9,4],[13,4],[4,9],[8,17],[12,8,5],[8,24,11],[8,0,14],[3],[11,29],[7],[5,12],[509,5],[0,6]]),
([w99,w1,w2,w0,w4,w22],[[9,19],[1,8],[3,16],[11],[0],[1,8],[3,18,9],[2,9,10],[9,6,4],[14,1],[8,1],[1,8],[10,3,2],[3,16],[2,6,39]]),
([w1,w2,w62,w0,w4,w3],[[15,8,9],[15,9],[3,18,9],[19,9],[9,0,7],[17,8],[23,8],[8,24,11],[8,0,6],[16,3],[20,11],[0,509,511],[16,3],[3,7,0],[0,6]]),
([w106,w1,w2,w0,w4,w3],[[9,4],[1,567,8],[3,5],[2,501,11],[511,0,509],[4,8,13],[3,4,9],[13,4],[4,0,7],[12,8,3],[8,24,11],[8,0,6],[5,3],[3,7,0],[0,6]]),
([w10,w9,w2,w0,w4,w3],[[9,501,4],[1,21,5000],[5],[2,501,537],[0,548],[1,9,8],[3,18,9],[2,9,10],[9,0,7],[14,1],[17,1],[1,0,6],[10,3,2],[3,7,0],[2,6,0]]),
([w37,w1,w39,w2,w0,w4],[[7,4,9],[0,535,509],[6,8,0],[0,5,3],[0,11,6],[4,28],[4,8,13],[15,4],[13,4],[1],[5,42],[2],[12,8,5],[24,11,8],[5,12]]),
([w1,w125,w2,w0,w4,w3],[[9,4],[4,8,9],[3,4,9],[2,4,10],[4,0,7],[1,17,8],[3,12],[2,11],[0,6],[12,8,3],[8,2,11],[8,0,6],[10,3,2],[3,7,0],[2,6,0]]),
([w9,w2,w0,w11,w4,w3],[[1,13,4],[18,4,5],[9],[13,4],[4,0,7],[12,1,5],[1,503],[21,1],[1,0,6],[3],[5,2,10],[5,7,0],[516,2,501],[510,0],[2,6,0]]),
([w24,w1,w28,w0,w4,w3],[[4,13],[1,500],[12,5],[2],[6,0],[1,13,4],[15,4],[13,4],[4,0,7],[12,1,3],[11,1,22],[1,0,6],[5,12],[5,7,0],[0,6]]),
([w33,w1,w28,w0,w4,w3],[[13,4],[1],[5,12],[11],[0,6],[4,8,13],[15,4],[13,4],[4,0,7],[12,8,3],[8,2,22],[8,0,6],[5,2,10],[5,7,0],[2,6,0]]),
([w74,w9,w2,w0,w4,w3],[[4],[1,516,5000],[5],[2,501,516],[0,510],[1,9,14],[18,3,9],[2,9,10],[9,0,7],[14,1],[21,1],[1,0,6],[10,3,2],[3,7,0],[2,6,0]]),
([w9,w2,w0,w152,w4,w3],[[1,13,4],[18,4,5],[9],[13,4],[4,0,7],[12,1,5],[1,503],[21,1],[1,0,6],[3],[5,2,10],[5,7,0],[516,2,501],[510,0],[2,6,0]]),
([w96,w1,w28,w0,w4,w3],[[4,13],[8],[12,5],[2],[6,0],[1,13,4],[15,4],[13,4],[4,0,7],[12,1,3],[11,1,22],[1,0,6],[5,12],[5,7,0],[0,6]]),
([w110,w1,w28,w0,w4,w3],[[13,4],[1],[5,12],[11],[0,6],[4,8,13],[15,4],[13,4],[4,0,7],[12,8,5],[8,2,22],[8,0,6],[5,2,10],[5,7,0],[2,6,0]]),
([w1,w2,w0,w31,w4,w3],[[1,13,4],[18,4,5],[537,4,9],[13,4],[4,0,7],[12,1,5],[543,1,8],[24,1,2],[1,0,6],[533,5,3],[5,2,10],[5,7,0],[500,2,11],[511,0,509],[2,6,0]]),
([w37,w1,w2,w0,w4,w6],[[7,4,9],[6,1,0],[0,5,3],[0,2,6],[509,0,535],[1,13,4],[15,4],[13,4],[4,506],[12,1,5],[24,1,2],[8],[5,2,10],[529,5,504],[11]]),
([w37,w24,w1,w2,w0,w4],[[6,0],[7,4,9],[6,1,0],[0,5,3],[0,11,6],[4,13],[8],[12,5],[2],[1,13,4],[15,4],[13,4],[12,1,5],[11,1,22],[5,12]]),
([w1,w78,w2,w0,w4,w3],[[537,9,4],[1,9,14],[9,5,25],[2,9,10],[9,0,7],[1,14],[3,563,5],[2,10],[7,0],[12,1,5],[17,1],[1,0,6],[5,2,10],[5,7,0],[2,6,0]]),
([w37,w33,w1,w2,w0,w4],[[0,6],[7,4,9],[6,8,0],[0,5,3],[0,2,6],[13,4],[1],[5,12],[11],[4,8,13],[15,4],[13,4],[12,8,5],[8,2,22],[5,2,10]]),
([w114,w1,w2,w0,w4,w3],[[13,9,4],[8,1],[5,12],[10,2],[0,7],[1,8],[9,4],[2,4,10],[4,0,7],[12,1,5],[8,1],[1,0,6],[5,2,10],[5,7,0],[2,6,0]]),
([w102,w1,w2,w0,w4,w3],[[4,9],[1,8],[3,12,5],[2,10],[7,0],[1,8],[9,4],[2,4,10],[4,0,7],[12,1,5],[8,1],[1,0,6],[5,2,10],[5,7,0],[2,6,0]]),
([w103,w1,w2,w0,w4,w3],[[4],[1,8,23],[3,5,12],[2,10,11],[7,0],[1,13,26],[3,13,9],[13,9],[13,0,7],[12,1,3],[11,1,2],[1,0,6],[16,3],[3,7,0],[2,6,0]])]
noncomputable def s7_D4 : List StD := [
([w58,w28,w0,w4,w3],[[1,8],[15,4],[13,4],[4,0,7],[9,1],[8,1],[1,0,6],[5,2,12],[5,7,0],[2,6,0]]),
([w109,w1,w2,w0,w4],[[9,0,4],[1,8],[3,7,5],[2,11],[1,8],[3,18,9],[2,9,10],[14,1],[8,1],[10,3,2]]),
([w9,w2,w0,w4,w22],[[1,9,8],[3,18,9],[2,9,10],[9,0,4],[14,1],[21,1],[1,0,6],[10,3,2],[3,7,5],[2,6,0]]),
([w1,w2,w0,w153,w4],[[4,8,13],[18,4,5],[4,0,9],[13,4],[12,8,5],[8,0,1],[8,24,11],[5,7,3],[5,12],[0,6]]),
([w1,w2,w0,w166,w22],[[1,9,14],[3,18,9],[2,9,10],[9,6,4],[14,1],[11,1,8],[1,24],[10,3,2],[3,16],[2,11]]),
([w107,w1,w2,w0,w22],[[2,9,10],[8,1],[10,3,2],[2,11],[1,8],[3,18,9],[9,0,4],[14,1],[1,8],[3,7,5]]),
([w9,w28,w0,w4,w3],[[1,13,4],[15,4],[13,4],[4,0,7],[12,1,3],[21,1],[1,0,6],[5,2,10],[5,7,0],[2,6,0]]),
([w37,w9,w2,w0,w4],[[7,4,9],[6,1,0],[0,5,3],[0,2,6],[1,13,4],[15,4],[13,4],[12,1,5],[21,1],[5,2,10]]),
([w9,w2,w0,w4,w173],[[1,9,14],[3,18,9],[2,9,10],[9,0,4],[14,1],[21,1],[1,0,6],[10,3,2],[3,7,5],[2,6,0]]),
([w94,w9,w2,w0,w4],[[7,4,9],[6,1,0],[0,5,3],[0,2,6],[1,13,4],[15,4],[13,4],[12,1,5],[21,1],[5,2,10]])]
def s7_D3 : List StD := []
theorem s7_I3 : LevelN true s7_T 3 s7_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C4x0 : levelOK true s7_T s7_t 3 (s7_D3.map Prod.fst) ((s7_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s7_I4 : LevelN true s7_T 4 s7_D4 := levelStep s7_B s7_W s7_I3 (chunks 32 s7_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s7_C4x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C5x0 : levelOK true s7_T s7_t 4 (s7_D4.map Prod.fst) ((s7_D5.drop (0*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C5x1 : levelOK true s7_T s7_t 4 (s7_D4.map Prod.fst) ((s7_D5.drop (1*32)).take 32) = true := by decide +kernel
theorem s7_I5 : LevelN true s7_T 5 s7_D5 := levelStep s7_B s7_W s7_I4 (chunks 32 s7_D5 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s7_C5x0
  · exact s7_C5x1
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C6x0 : levelOK true s7_T s7_t 5 (s7_D5.map Prod.fst) ((s7_D6.drop (0*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C6x1 : levelOK true s7_T s7_t 5 (s7_D5.map Prod.fst) ((s7_D6.drop (1*32)).take 32) = true := by decide +kernel
theorem s7_I6 : LevelN true s7_T 6 s7_D6 := levelStep s7_B s7_W s7_I5 (chunks 32 s7_D6 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s7_C6x0
  · exact s7_C6x1
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C7x0 : levelOK true s7_T s7_t 6 (s7_D6.map Prod.fst) ((s7_D7.drop (0*32)).take 32) = true := by decide +kernel
theorem s7_I7 : LevelN true s7_T 7 s7_D7 := levelStep s7_B s7_W s7_I6 (chunks 32 s7_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s7_C7x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C8x0 : levelOK true s7_T s7_t 7 (s7_D7.map Prod.fst) ((s7_D8.drop (0*32)).take 32) = true := by decide +kernel
theorem s7_I8 : LevelN true s7_T 8 s7_D8 := levelStep s7_B s7_W s7_I7 (chunks 32 s7_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s7_C8x0
  ))
theorem s7_L : LowN true s7_R s7_T 9 := lowSearch s7_B s7_I8 (by decide +kernel)
def s8_T : Nat := 0xfee8fee8fee8fee8fee8fee8fee8fee8
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
theorem s8_S0 : SliceN true s8_R s8_T (0xff00000000000000ff,4,[0,1,2]) := mkSlice (w:=0) s8_B s1_B s1_L (by decide +kernel)
theorem s8_S1 : SliceN true s8_R s8_T (0xf0f0000000000000f0f,4,[0,1,3]) := mkSlice (w:=0) s8_B s1_B s1_L (by decide +kernel)
theorem s8_S2 : SliceN true s8_R s8_T (0x33330000000000003333,4,[0,2,3]) := mkSlice (w:=0) s8_B s1_B s1_L (by decide +kernel)
theorem s8_S3 : SliceN true s8_R s8_T (0x55550000000000005555,4,[1,2,3]) := mkSlice (w:=0) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(0xff00000000000000ff,4,[0,1,2]),(0xf0f0000000000000f0f,4,[0,1,3]),(0x33330000000000003333,4,[0,2,3]),(0x55550000000000005555,4,[1,2,3])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_S0,s8_S1,s8_S2,s8_S3,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[(6,2),(10,2),(3,2),(5,1),(3,1),(6,4),(9,1),(9,8),(12,4),(12,8),(10,8),(5,4)],[],[[2],[0,1],[0,1,2],[0,1,2,1],[0,2,1],[1],[1,0],[1,2],[1,2,0,1],[1,2,1],[2,1]])
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGood s8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s8_D6 : List StD := [
([w1,w2,w0,w4],[[500,5,4,2,501],[503,0,5005,3,11,501],[502,1,5010,6,7,501],[503,3,5001,0,5,500],[502,6,5004,1,10,500],[502,1,5008,8,9,503]])]
noncomputable def s8_D5 : List StD := [
([w1,w2,w8,w0,w4],[[500,501],[500],[0,2,3,5002,501],[1,2,6,5003,501],[500,501],[3,4,0,5007,500],[6,4,1,5009,500],[9,503,0,5000],[8,502,1,5000],[1,0,8,9]])]
noncomputable def s8_D4 : List StD := [
([w1,w2,w0,w21,w6],[[7,5006,10],[0,3],[2],[501,6],[3,0],[500,1],[5],[0,3],[3,0],[500,1]]),
([w1,w2,w0,w65,w4],[[5,4],[2,3,0],[7],[2,6,1],[4,5],[10],[5,1,6],[9],[0,8,1],[502,1]]),
([w56,w1,w2,w0,w4],[[7,2],[10,4],[9,0],[1],[7,4,2],[2,3,0],[2,7],[4,0,3],[4,10],[0,8,9]])]
noncomputable def s8_D3 : List StD := [
([w1,w13,w6,w7],[[7,2],[5,2,11],[2,11],[502,5,4],[502,0,3],[503,5]]),
([w98,w1,w2,w0],[[1,2,6],[6,5,1],[1,0,8],[5,4],[2,3,0],[4,5]])]
def s8_D2 : List StD := []
theorem s8_I2 : LevelN true s8_T 2 s8_D2 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s8_C3x0 : levelOK true s8_T s8_t 2 (s8_D2.map Prod.fst) ((s8_D3.drop (0*32)).take 32) = true := by decide +kernel
theorem s8_I3 : LevelN true s8_T 3 s8_D3 := levelStep s8_B s8_W s8_I2 (chunks 32 s8_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s8_C3x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s8_C4x0 : levelOK true s8_T s8_t 3 (s8_D3.map Prod.fst) ((s8_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s8_I4 : LevelN true s8_T 4 s8_D4 := levelStep s8_B s8_W s8_I3 (chunks 32 s8_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s8_C4x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s8_C5x0 : levelOK true s8_T s8_t 4 (s8_D4.map Prod.fst) ((s8_D5.drop (0*32)).take 32) = true := by decide +kernel
theorem s8_I5 : LevelN true s8_T 5 s8_D5 := levelStep s8_B s8_W s8_I4 (chunks 32 s8_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s8_C5x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s8_C6x0 : levelOK true s8_T s8_t 5 (s8_D5.map Prod.fst) ((s8_D6.drop (0*32)).take 32) = true := by decide +kernel
theorem s8_I6 : LevelN true s8_T 6 s8_D6 := levelStep s8_B s8_W s8_I5 (chunks 32 s8_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s8_C6x0
  ))
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_I6 (by decide +kernel)
def s9_T : Nat := 0xfee8eee8fee8eee8fee8eee8fee8eee8
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,12,28)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
theorem s9_S0 : SliceN true s9_R s9_T (0xffff000000000000ffff0000,7,[0,1,2,3]) := mkSlice (w:=16) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(0xffff000000000000ffff0000,7,[0,1,2,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_S0,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[])
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGood s9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s9_D7 : List StD := [
([w1,w2,w0,w4,w3],[[500],[500],[500],[500],[500],[500],[500],[500],[500],[500]])]
def s9_D6 : List StD := []
theorem s9_I6 : LevelN true s9_T 6 s9_D6 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s9_C7x0 : levelOK true s9_T s9_t 6 (s9_D6.map Prod.fst) ((s9_D7.drop (0*32)).take 32) = true := by decide +kernel
theorem s9_I7 : LevelN true s9_T 7 s9_D7 := levelStep s9_B s9_W s9_I6 (chunks 32 s9_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s9_C7x0
  ))
theorem s9_L : LowN true s9_R s9_T 8 := lowSearch s9_B s9_I7 (by decide +kernel)
def s10_T : Nat := 0xe8a8e880e8a8e880e8a8e880e8a8e880
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
theorem s10_S0 : SliceN true s10_R s10_T (0xffff000000000000ffff,7,[0,1,2,3]) := mkSlice (w:=0) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceD := [(0xffff000000000000ffff,7,[0,1,2,3])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_S0,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[])
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGood s10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s10_D7 : List StD := [
([w1,w2,w0,w4,w3],[[500],[500],[500],[500],[500],[500],[500],[500],[500],[500]])]
def s10_D6 : List StD := []
theorem s10_I6 : LevelN true s10_T 6 s10_D6 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s10_C7x0 : levelOK true s10_T s10_t 6 (s10_D6.map Prod.fst) ((s10_D7.drop (0*32)).take 32) = true := by decide +kernel
theorem s10_I7 : LevelN true s10_T 7 s10_D7 := levelStep s10_B s10_W s10_I6 (chunks 32 s10_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s10_C7x0
  ))
theorem s10_L : LowN true s10_R s10_T 8 := lowSearch s10_B s10_I7 (by decide +kernel)
def s11_T : Nat := 0xfeeefae8feeefae8feeefae8feeefae8
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
theorem s11_S0 : SliceN true s11_R s11_T (0xffff000000000000ffff,5,[0,2,1,3]) := mkSlice (w:=0) s11_B s5_B s5_L (by decide +kernel)
theorem s11_S1 : SliceN true s11_R s11_T (0xff00ff0000000000ff00ff,5,[0,1,2,4]) := mkSlice (w:=0) s11_B s5_B s5_L (by decide +kernel)
theorem s11_S2 : SliceN true s11_R s11_T (0xf0f0f0f000000000f0f0f0f,5,[0,1,4,3]) := mkSlice (w:=0) s11_B s4_B s4_L (by decide +kernel)
theorem s11_S3 : SliceN true s11_R s11_T (0x333333330000000033333333,5,[0,2,3,4]) := mkSlice (w:=0) s11_B s4_B s4_L (by decide +kernel)
def s11_Z : List SliceD := [(0xffff000000000000ffff,5,[0,2,1,3]),(0xff00ff0000000000ff00ff,5,[0,1,2,4]),(0xf0f0f0f000000000f0f0f0f,5,[0,1,4,3]),(0x333333330000000033333333,5,[0,2,3,4])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_S0,s11_S1,s11_S2,s11_S3,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[(17,1),(5,1),(6,2),(9,1),(12,4),(18,2),(3,1),(6,4),(12,24),(18,24),(26,10)],[],[])
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGood s11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s11_D6 : List StD := [
([w1,w2,w0,w4,w3],[[503,6,7],[502,1,2],[501,3,4],[500,0,5],[502,2,1],[501,503,9],[500,5,0],[501,4,3],[500,502,8],[500,10,0]])]
def s11_D5 : List StD := []
theorem s11_I5 : LevelN true s11_T 5 s11_D5 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s11_C6x0 : levelOK true s11_T s11_t 5 (s11_D5.map Prod.fst) ((s11_D6.drop (0*32)).take 32) = true := by decide +kernel
theorem s11_I6 : LevelN true s11_T 6 s11_D6 := levelStep s11_B s11_W s11_I5 (chunks 32 s11_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s11_C6x0
  ))
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_I6 (by decide +kernel)
def s12_T : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
theorem s12_S0 : SliceN true s12_R s12_T (0xff00000000000000ff00,4,[0,1,2]) := mkSlice (w:=8) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(0xff00000000000000ff00,4,[0,1,2])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_S0,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[(5,4),(3,1),(3,2),(5,1),(14,10),(14,12),(14,6)],[],[])
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGood s12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s12_D4 : List StD := [
([w1,w2,w0,w4],[[5,0,1,2],[4,2,3,0],[6,0,500],[3,1,4,5],[500],[500]])]
def s12_D3 : List StD := []
theorem s12_I3 : LevelN true s12_T 3 s12_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s12_C4x0 : levelOK true s12_T s12_t 3 (s12_D3.map Prod.fst) ((s12_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s12_I4 : LevelN true s12_T 4 s12_D4 := levelStep s12_B s12_W s12_I3 (chunks 32 s12_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s12_C4x0
  ))
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_I4 (by decide +kernel)
def s13_T : Nat := 0xe8a8e800e8a8e800e8a8e800e8a8e800
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11),(4,3,19)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_S0 : SliceN true s13_R s13_T (0xffff000000000000ffff,5,[3,0,1,2]) := mkSlice (w:=0) s13_B s3_B s3_L (by decide +kernel)
theorem s13_S1 : SliceN true s13_R s13_T (0xffff000000000000ffff0000,5,[0,1,2,3]) := mkSlice (w:=16) s13_B s12_B s12_L (by decide +kernel)
theorem s13_S2 : SliceN true s13_R s13_T (0xff00000000000000ff00,4,[0,1,2]) := mkSlice (w:=8) s13_B s1_B s1_L (by decide +kernel)
theorem s13_S3 : SliceN true s13_R s13_T (0xf0f0f0f000000000f0f0f0f0,4,[0,3,1,4]) := mkSlice (w:=4) s13_B s6_B s6_L (by decide +kernel)
theorem s13_S4 : SliceN true s13_R s13_T (0xcccccccc00000000cccccccc,4,[0,3,2,4]) := mkSlice (w:=2) s13_B s6_B s6_L (by decide +kernel)
def s13_Z : List SliceD := [(0xffff000000000000ffff,5,[3,0,1,2]),(0xffff000000000000ffff0000,5,[0,1,2,3]),(0xff00000000000000ff00,4,[0,1,2]),(0xf0f0f0f000000000f0f0f0f0,4,[0,3,1,4]),(0xcccccccc00000000cccccccc,4,[0,3,2,4])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_S0,s13_S1,s13_S2,s13_S3,s13_S4,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[(14,6),(19,3),(13,12),(14,10),(11,3),(11,9),(14,12),(21,5),(13,9),(11,10),(13,5),(14,22),(21,4),(11,8),(21,22),(23,7),(23,22)],[],[[1]])
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGood s13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s13_D6 : List StD := [
([w1,w2,w0,w4,w3],[[6,2,504,5],[5000,3,9,501,8],[503,0,4],[500,1,502],[8,5,501,3,504],[503,10,0],[500,1,7],[503,4,0],[500,7,1],[500,502]])]
noncomputable def s13_D5 : List StD := [
([w12,w1,w2,w0,w4,w3],[[9],[5],[3,501,5000],[0,4],[7,1],[14,6,2],[3,2,8],[0,2,4],[2,1,12],[8,6,3],[10,6,0],[6,1,7],[4,3,0],[3,7,1],[0,11,1]]),
([w111,w1,w2,w0,w4,w3],[[9],[6],[8,3],[4,0],[1,502,500],[2,5,13],[3,2,8],[0,2,4],[2,1,12],[5,3,8],[10,5,0],[5,1,7],[4,3,0],[3,7,1],[0,11,1]]),
([w1,w61,w2,w0,w4,w3],[[2,16],[2,5,9],[9,2],[0,2,4],[2,1,12],[6],[3],[4,0],[1,15],[501,5],[10,5,0],[5,1,7],[4,8,0],[8,7,1],[0,11,1]])]
noncomputable def s13_D4 : List StD := [
([w72,w1,w0,w4,w3],[[6,5],[5,6],[10,6,0],[6,1,7],[3,2,9],[0,2,4],[2,1,12],[4,3,0],[3,7,1],[0,11,1]])]
def s13_D3 : List StD := []
theorem s13_I3 : LevelN true s13_T 3 s13_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_C4x0 : levelOK true s13_T s13_t 3 (s13_D3.map Prod.fst) ((s13_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s13_I4 : LevelN true s13_T 4 s13_D4 := levelStep s13_B s13_W s13_I3 (chunks 32 s13_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s13_C4x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_C5x0 : levelOK true s13_T s13_t 4 (s13_D4.map Prod.fst) ((s13_D5.drop (0*32)).take 32) = true := by decide +kernel
theorem s13_I5 : LevelN true s13_T 5 s13_D5 := levelStep s13_B s13_W s13_I4 (chunks 32 s13_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s13_C5x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_C6x0 : levelOK true s13_T s13_t 5 (s13_D5.map Prod.fst) ((s13_D6.drop (0*32)).take 32) = true := by decide +kernel
theorem s13_I6 : LevelN true s13_T 6 s13_D6 := levelStep s13_B s13_W s13_I5 (chunks 32 s13_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s13_C6x0
  ))
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_I6 (by decide +kernel)
def s14_T : Nat := 0xfeeefac8feeefac8feeefac8feeefac8
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
theorem s14_S0 : SliceN true s14_R s14_T (0xff00ff0000000000ff00ff,5,[1,0,4,2]) := mkSlice (w:=0) s14_B s4_B s4_L (by decide +kernel)
def s14_Z : List SliceD := [(0xff00ff0000000000ff00ff,5,[1,0,4,2])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_S0,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[(6,2),(6,4),(9,8),(12,4),(18,2),(3,1),(3,2),(9,1),(12,8),(17,1),(17,16),(18,16),(21,5),(26,10),(28,20),(28,24)],[],[])
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGood s14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s14_D5 : List StD := [
([w1,w2,w0,w4,w3],[[1,2,5,6],[0,2,500],[3,6,7,2],[4,2,9,10],[8,5,0,1],[3,1,500],[9,1,4,11],[7,0,3,8],[4,0,12,15],[4,3,13,14]])]
def s14_D4 : List StD := []
theorem s14_I4 : LevelN true s14_T 4 s14_D4 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s14_C5x0 : levelOK true s14_T s14_t 4 (s14_D4.map Prod.fst) ((s14_D5.drop (0*32)).take 32) = true := by decide +kernel
theorem s14_I5 : LevelN true s14_T 5 s14_D5 := levelStep s14_B s14_W s14_I4 (chunks 32 s14_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s14_C5x0
  ))
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_I5 (by decide +kernel)
def stopT : Nat := 0xfee8eee8fee0a080fee8eee8fee0a080
def stopR : List Nat := [0,1,2,3,4,5]
def stopE : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,5,21),(5,3,35)]
theorem stopB : baseOK stopT stopR stopE = true := by decide +kernel
theorem stopS0 : SliceN true stopR stopT (0xffffffff00000000ffffffff,9,[2,4,3,0,1]) := mkSlice (w:=0) stopB s7_B s7_L (by decide +kernel)
theorem stopS1 : SliceN true stopR stopT (0xffff0000ffff0000ffff0000ffff,9,[0,5,1,2,3]) := mkSlice (w:=0) stopB s7_B s7_L (by decide +kernel)
theorem stopS2 : SliceN true stopR stopT (0xffffffff00000000ffffffff00000000,8,[0,1,2,3,4]) := mkSlice (w:=32) stopB s9_B s9_L (by decide +kernel)
theorem stopS3 : SliceN true stopR stopT (0xffff0000ffff0000ffff0000ffff0000,8,[2,3,0,1,5]) := mkSlice (w:=16) stopB s9_B s9_L (by decide +kernel)
theorem stopS4 : SliceN true stopR stopT (0xff00ff00ff00ff00ff00ff00ff00ff,8,[2,0,1,5,4]) := mkSlice (w:=0) stopB s10_B s10_L (by decide +kernel)
theorem stopS5 : SliceN true stopR stopT (0x33333333333333333333333333333333,8,[0,2,3,4,5]) := mkSlice (w:=0) stopB s10_B s10_L (by decide +kernel)
theorem stopS6 : SliceN true stopR stopT (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[0,1,4,3,5]) := mkSlice (w:=4) stopB s11_B s11_L (by decide +kernel)
theorem stopS7 : SliceN true stopR stopT (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[2,3,5,1,4]) := mkSlice (w:=1) stopB s11_B s11_L (by decide +kernel)
theorem stopS8 : SliceN true stopR stopT (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,7,[3,0,1,5,4]) := mkSlice (w:=0) stopB s13_B s13_L (by decide +kernel)
theorem stopS9 : SliceN true stopR stopT (0x55555555555555555555555555555555,7,[1,2,3,4,5]) := mkSlice (w:=0) stopB s13_B s13_L (by decide +kernel)
theorem stopS10 : SliceN true stopR stopT (0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0,4,1,5,2]) := mkSlice (w:=8) stopB s14_B s14_L (by decide +kernel)
theorem stopS11 : SliceN true stopR stopT (0xcccccccccccccccccccccccccccccccc,6,[2,5,3,4,0]) := mkSlice (w:=2) stopB s14_B s14_L (by decide +kernel)
theorem stopS12 : SliceN true stopR stopT (0xf000f000f000f000f000f000f000f0,5,[0,1,4,5]) := mkSlice (w:=4) stopB s5_B s5_L (by decide +kernel)
theorem stopS13 : SliceN true stopR stopT (0x30303030303030303030303030303030,5,[0,3,4,5]) := mkSlice (w:=4) stopB s4_B s4_L (by decide +kernel)
theorem stopS14 : SliceN true stopR stopT (0xaa00aa00aa00aa00aa00aa00aa00aa,5,[2,1,5,4]) := mkSlice (w:=1) stopB s4_B s4_L (by decide +kernel)
theorem stopS15 : SliceN true stopR stopT (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,4,[3,5,0,4]) := mkSlice (w:=2) stopB s6_B s6_L (by decide +kernel)
theorem stopS16 : SliceN true stopR stopT (0x55005500550055005500550055005500,4,[1,4,2,5]) := mkSlice (w:=8) stopB s6_B s6_L (by decide +kernel)
theorem stopS17 : SliceN true stopR stopT (0x50505050505050505050505050505050,4,[1,4,3,5]) := mkSlice (w:=4) stopB s6_B s6_L (by decide +kernel)
def stopZ : List SliceD := [(0xffffffff00000000ffffffff,9,[2,4,3,0,1]),(0xffff0000ffff0000ffff0000ffff,9,[0,5,1,2,3]),(0xffffffff00000000ffffffff00000000,8,[0,1,2,3,4]),(0xffff0000ffff0000ffff0000ffff0000,8,[2,3,0,1,5]),(0xff00ff00ff00ff00ff00ff00ff00ff,8,[2,0,1,5,4]),(0x33333333333333333333333333333333,8,[0,2,3,4,5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[0,1,4,3,5]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[2,3,5,1,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,7,[3,0,1,5,4]),(0x55555555555555555555555555555555,7,[1,2,3,4,5]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0,4,1,5,2]),(0xcccccccccccccccccccccccccccccccc,6,[2,5,3,4,0]),(0xf000f000f000f000f000f000f000f0,5,[0,1,4,5]),(0x30303030303030303030303030303030,5,[0,3,4,5]),(0xaa00aa00aa00aa00aa00aa00aa00aa,5,[2,1,5,4]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,4,[3,5,0,4]),(0x55005500550055005500550055005500,4,[1,4,2,5]),(0x50505050505050505050505050505050,4,[1,4,3,5])]
theorem stopY : ∀ s ∈ stopZ, SliceN true stopR stopT s := by
  unfold stopZ
  simp only [List.forall_mem_cons]
  exact ⟨stopS0,stopS1,stopS2,stopS3,stopS4,stopS5,stopS6,stopS7,stopS8,stopS9,stopS10,stopS11,stopS12,stopS13,stopS14,stopS15,stopS16,stopS17,by simp⟩
def stopC : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(7,[]),(8,[]),(4,[(1,1,2)]),(10,[]),(6,[(1,1,3)]),(4,[]),(4,[(1,0,2)]),(9,[]),(5,[]),(5,[(2,0,2)]),(5,[(2,1,2)]),(7,[(1,3,1)]),(5,[(2,0,1)]),(5,[(0,0,1)]),(11,[]),(6,[(1,3,1)]),(6,[(1,0,1)]),(4,[(0,1,2)]),(7,[(1,0,3)]),(5,[(1,1,2)]),(7,[(2,0,1)]),(0,[(0,3,0),(1,5,4)]),(4,[(0,1,0)]),(4,[(1,1,0)]),(4,[(2,1,0)]),(4,[(3,0,2)]),(5,[(1,0,1)]),(6,[(2,0,3)]),(0,[(0,3,0)]),(0,[(1,0,2),(1,2,4)]),(0,[(1,0,3),(3,2,5)]),(0,[(1,0,4)]),(0,[(1,0,4),(2,5,2)]),(0,[(1,3,0)]),(0,[(1,3,4)]),(0,[(1,3,4),(2,5,2)]),(0,[(1,4,2)]),(0,[(2,0,2)]),(0,[(2,0,2),(1,5,4)]),(0,[(2,0,3),(1,5,4)]),(0,[(2,3,0)]),(0,[(2,3,0),(1,5,4)]),(0,[(2,3,2)]),(0,[(2,3,2),(1,5,4)]),(4,[(1,0,1)]),(5,[(2,1,0)]),(7,[(1,0,1)]),(15,[]),(0,[]),(1,[(0,0,3)]),(1,[(0,0,3),(1,5,2)]),(1,[(1,0,2)]),(1,[(1,0,2),(2,5,4)]),(1,[(1,0,3)]),(1,[(1,2,4)]),(1,[(1,3,0),(3,4,5)]),(1,[(1,3,2)]),(1,[(1,3,2),(2,5,4)]),(1,[(1,3,4),(1,4,2)]),(1,[(2,0,3)]),(1,[(2,0,3),(1,5,2)]),(1,[(2,0,4)]),(1,[(2,0,4),(1,5,2)]),(1,[(2,3,0),(1,5,2)]),(1,[(2,3,4)]),(1,[(2,3,4),(1,5,2)]),(5,[(0,0,2)]),(5,[(3,1,2)]),(6,[(1,0,3)]),(8,[(1,2,0)]),(1,[]),(4,[(0,0,2)]),(4,[(0,1,0),(1,5,2)]),(4,[(1,1,0),(0,5,2)]),(4,[(1,1,2),(0,5,0)]),(4,[(2,0,1),(1,5,2)]),(4,[(2,1,0),(1,5,2)]),(4,[(2,1,2)]),(5,[(1,1,0),(3,2,5)]),(6,[(2,0,1)]),(9,[(1,0,2)]),(10,[(1,0,2)]),(4,[(1,0,2),(0,5,1)]),(4,[(3,2,0)]),(5,[(1,0,1),(0,5,2)]),(5,[(1,0,2)]),(5,[(1,1,2),(0,0,5)]),(7,[(1,1,3)]),(8,[(1,0,2)]),(8,[(1,1,2)]),(8,[(2,1,0)]),(8,[(2,1,2)]),(0,[(0,3,0),(1,4,2)]),(0,[(1,0,4),(1,3,2)]),(0,[(1,0,4),(2,3,2)]),(0,[(1,2,4),(3,0,5)]),(0,[(1,3,0),(1,4,2)]),(0,[(1,3,4),(1,0,2)]),(0,[(1,3,4),(2,0,2)]),(0,[(1,4,2),(0,3,5)]),(0,[(2,0,2),(2,3,4)]),(0,[(2,3,0),(1,4,2)]),(0,[(2,3,2),(3,4,0)]),(1,[(0,0,3),(1,2,4)]),(1,[(1,0,2),(1,3,4)]),(1,[(1,0,2),(2,3,4)]),(1,[(1,0,3),(1,2,4)]),(1,[(1,2,4),(0,0,5)]),(1,[(1,3,2),(1,0,4)]),(1,[(1,3,2),(2,0,4)]),(1,[(1,4,2),(3,3,5)]),(1,[(2,0,3),(1,2,4)]),(1,[(2,0,4),(3,2,3)]),(1,[(2,3,4),(2,0,2)]),(4,[(0,0,1)]),(4,[(0,1,0),(3,5,2)]),(4,[(2,0,1),(3,5,2)]),(5,[(1,0,2),(0,1,5)]),(6,[(1,3,1),(1,0,1)]),(7,[(1,0,1),(1,1,3)]),(7,[(3,3,0)]),(9,[(1,1,0)]),(9,[(1,2,0)]),(9,[(2,1,2)]),(9,[(3,0,1)]),(12,[]),(16,[]),(17,[]),(0,[(0,0,3)]),(0,[(0,0,3),(1,2,4)]),(0,[(0,0,4),(1,2,4)]),(0,[(0,2,3),(1,2,4)]),(0,[(0,3,0),(1,4,2),(3,5,6)]),(0,[(0,3,4),(1,2,4)]),(0,[(1,0,2),(1,2,4),(1,3,4)]),(0,[(1,0,4),(1,3,2),(0,5,6)]),(0,[(1,3,0),(1,4,2),(0,5,6)]),(0,[(1,3,4),(1,0,2),(0,5,6)]),(0,[(2,0,2),(1,3,4)]),(0,[(2,0,3)]),(0,[(2,0,3),(1,2,4)]),(0,[(2,0,3),(1,2,4),(3,5,6)]),(0,[(2,0,4),(1,2,3)]),(0,[(2,0,4),(3,2,3)]),(0,[(2,2,3),(1,0,4)]),(0,[(2,2,4),(0,0,3)]),(0,[(2,2,4),(1,0,3)]),(0,[(2,2,4),(3,0,3)]),(0,[(2,3,4),(1,0,2)]),(0,[(2,3,4),(2,0,2)]),(0,[(3,0,2),(1,3,4)]),(0,[(3,0,2),(1,3,4),(1,2,4)]),(0,[(3,0,3),(1,2,4)]),(0,[(3,0,4),(1,2,3)]),(0,[(3,0,4),(1,2,4)]),(0,[(3,0,4),(3,2,3)]),(0,[(3,2,3),(1,0,4)]),(0,[(3,2,4),(0,0,3)]),(0,[(3,2,4),(1,0,3)]),(0,[(3,2,4),(3,0,3)]),(0,[(3,3,4),(1,0,2)]),(0,[(3,3,4),(1,2,4),(1,0,2)]),(0,[(3,3,4),(2,0,2)]),(1,[(0,0,3),(1,2,4),(3,5,6)]),(1,[(1,0,2),(1,3,4),(0,5,6)]),(1,[(1,0,3),(1,2,4),(0,5,6)]),(1,[(1,3,2),(1,0,4),(0,5,6)]),(1,[(1,3,4),(1,4,2),(1,0,2)]),(1,[(2,3,0),(1,4,2),(3,5,6)]),(2,[]),(2,[(1,2,3)]),(2,[(2,2,3)]),(3,[(1,2,3)]),(4,[(0,1,2),(0,0,2)]),(4,[(2,0,1)]),(4,[(3,0,1)]),(4,[(3,1,2)]),(5,[(0,0,1),(3,5,2)]),(5,[(2,1,0),(3,5,2)]),(5,[(3,0,1)]),(6,[(2,3,1)]),(7,[(2,0,3)]),(8,[(1,2,0),(0,1,5)]),(13,[]),(14,[])]
def stopt : Tabs := (stopC.map (mkCut true stopZ),[(35,3),(21,5),(26,18),(22,6),(38,6),(25,9),(26,24),(7,6),(22,18),(7,5),(25,24),(37,5),(22,20),(13,5),(13,9),(7,3),(41,9),(46,44),(51,19),(35,34),(28,24),(15,14),(21,20),(28,20),(35,33),(21,17),(27,19),(25,17),(60,44),(42,34),(15,11),(60,56),(38,34),(22,19),(28,12),(41,33),(51,50),(37,33),(37,36),(60,52),(41,40),(51,49),(7,2),(25,19),(26,10),(42,10)],[],[[1,2,4,0,1]])
theorem stopW : TabsP true stopR stopT stopt := ⟨cutsGood stopY (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def stopD10 : List StD := [
([w1,w2,w0,w4,w3,w5],[[509,12,9,7,5000],[8,10,15,7,5000],[506,2,5000,13,10],[571,1,3],[549,0,4],[509,6,8,12,5000],[506,13,2,6,509],[571,3,1],[549,0,11],[506,2,5000,13,14],[571,1,5],[549,4,0],[571,5,1],[549,16,0],[549,18,0]])]
noncomputable def stopD9 : List StD := [
([w1,w2,w8,w0,w4,w3,w5],[[509,501,7],[509],[501,19,7],[503,2,501,21],[552,1,3],[535,0,4],[509,501,12],[509,9,24],[503,13,509,5000,2],[552,3,1],[535,0,11],[501,502,20,500],[503,23,501],[552,1,34],[535,0,501,670],[503,2,13,14],[552,1,5],[535,4,0],[552,5,1],[535,16,0],[535,18,0]]),
([w46,w1,w2,w0,w4,w3,w5],[[502,501,7,508],[511,6,502,12],[506],[506,500],[565,1,5],[538,4,0],[511,12,9,7],[502,14,20],[506,27,2],[565,1,3],[538,0,4],[511,6,500,30,12,502],[506,2,27],[565,3,1],[538,0,11],[506,500,14],[565,1,5],[538,4,0],[565,5,1],[538,16,0],[538,18,0]]),
([w10,w1,w2,w0,w4,w3,w5],[[500],[514,12,502,9],[501],[523,2,502,5000,13],[550,1,3],[529,11,0],[514,12,501,19,508,9],[500,501,33,8,10],[523,2,501,10,508,13],[550,1,3],[529,0,4],[514,6,500,8,12,502],[523,13,2,6,514],[550,3,1],[529,0,11],[523,2,500,20,502,8],[550,1,5],[529,4,0],[550,5,1],[529,16,0],[529,18,0]]),
([w1,w2,w0,w11,w4,w3,w5],[[527,12,501,7],[500,501,33],[500,640],[524,2,501,21],[554,1,3],[534,0,4],[527,6,500,15],[527,6,500,5000],[524,13,2,6,527],[554,3,1],[534,0,11],[500,8],[524,2,500,14],[554,1,5],[534,4,0],[524,2,500],[554,1,44],[534,0,45],[554,5,1],[534,16,0],[534,18,0]]),
([w57,w1,w2,w0,w4,w3,w5],[[500,629],[513,12,500,24],[500,15],[525,2,500,5000,27],[560,5,1],[541,0,4],[513,12,501,7,508,9],[500,8,501,42],[525,2,501,21,508,7],[560,1,3],[541,0,4],[513,6,500,8],[525,13,2,6,513],[560,3,1],[541,0,11],[525,2,500,20],[560,1,5],[541,4,0],[560,5,1],[541,16,0],[541,18,0]]),
([w1,w2,w0,w13,w4,w3,w5],[[509,9,12],[500,8,15],[500,508,10,501],[507,2,13,10],[557,1,3],[532,0,4],[509,500,8],[509,500,6],[507,13,509,17,12],[557,3,1],[532,0,11],[509],[507,2,500,30],[557,1,5],[532,4,0],[507,27,500],[557,1,5],[532,0,16],[557,5,1],[532,16,0],[532,18,0]]),
([w27,w1,w2,w0,w4,w3,w5],[[506],[510,12,508,9],[508,500,15,502],[506,501],[562,1,3],[543,0,4],[510,12,501,21,508,9],[508,21,10],[506,501,10],[562,1,3],[543,0,4],[510,6,8,12],[506,2,23],[562,3,1],[543,0,11],[506,23,2],[562,1,5],[543,4,0],[562,5,1],[543,16,0],[543,18,0]]),
([w1,w2,w0,w4,w6,w3,w5],[[509,5000,7,6],[8,10,15,7,5000],[506,26,2],[508,22,504,501,7,5000],[555,1,3],[537,0,4],[509,17,6],[506,509],[506],[555,3,1],[537,0,11],[506,14,2],[5000,502,25,504,500,8],[555,1,5],[537,4,0],[506,509],[555,5,1],[537,16,0],[555,3,1],[537,0,11],[537,18,0]])]
noncomputable def stopD8 : List StD := [
([w1,w2,w0,w6,w7,w3,w5],[[520,7,6],[516,20,14],[504,23,13],[516,2,26],[559,1,3],[530,0,4],[520,17,6],[506],[520,6,516,2],[559,3,1],[530,0,11],[516,504,502],[506],[559,1,5],[530,4,0],[520,516,2],[559,3,1],[530,0,11],[559,1,516,2],[530,4,0],[530,18,0]]),
([w56,w1,w2,w0,w4,w3,w5],[[503,510],[503,510,6],[504,500,502],[503,501],[553,1,5],[536,0,16],[510,9,6],[501,10,7],[503,501,10],[553,1,3],[536,0,4],[510,9,6],[503,510,6],[553,3,1],[536,0,11],[503,23,504],[553,1,5],[536,4,0],[553,5,1],[536,16,0],[536,18,0]]),
([w1,w2,w8,w0,w4,w7,w3,w5],[[520,547,7],[661,520],[20,19,14,7],[23,7,13,21],[547,19,7],[3,7,1,36],[4,7,0,19],[649,547],[14,24,30,9],[13,9,520,503],[520,9,24],[1,9,3,41],[11,9,0,24],[20,517,14],[23,503,13],[547,517],[34,605,1],[598,0,547,671],[503,517,14],[651,503],[5,14,1,20],[0,14,4,31],[639,517],[1,13,5,23],[0,13,16,39],[605,1,517,673],[0,598,4],[0,1,18,28]]),
([w46,w1,w2,w8,w0,w4,w3,w5],[[19,521,7],[24,511,9],[590,521,626],[503],[517],[5,606,1],[0,599,4],[511,521,7],[663,511],[20,19,14,7],[2,7,27,21],[3,7,1,36],[4,7,0,19],[650,521],[14,24,30,9],[27,9,2,503],[1,9,3,41],[11,9,0,24],[20,590,14],[503,2,521,504],[34,606,1],[599,0,521,672],[2,503,517,14],[5,14,1,20],[0,14,4,31],[1,35,5,2],[0,2,16,35],[0,1,18,28]]),
([w1,w2,w128,w0,w4,w3,w5],[[511,9,12],[515,508,501],[502,15,8],[507,27,2],[566,1,3],[539,0,4],[511,502],[511,12,502],[507,2,27],[566,3,1],[539,0,11],[507,511],[507,2,27],[566,1,5],[539,0,16],[507,681,14,2],[566,1,5],[539,4,0],[566,5,1],[539,16,0],[539,18,0]]),
([w46,w70,w1,w2,w0,w4,w3,w5],[[592,624,626],[19,592,501,624],[6,511,12],[578],[580],[5,614,1],[0,601,4],[511],[521],[20,592,14],[2,578,27],[3,614,1],[0,601,11],[12,511,521,7],[20,19,14,7],[2,7,27,21],[3,7,1,36],[4,7,0,19],[14,6,30,12],[27,12,2,6],[1,17,3,12],[11,12,0,17],[2,578,580,14],[5,14,1,20],[0,14,4,31],[1,35,5,2],[0,2,16,35],[0,1,18,28]]),
([w1,w2,w15,w0,w4,w3,w5],[[514,9,508],[514,517],[522,517,15,8,519,10],[573,2,519,10,508,7],[551,1,3],[522,0,4],[514,502],[514,9,502],[573,13,514,515],[551,3,1],[522,0,11],[514,519],[573,23,515,504],[551,1,5],[522,0,16],[573,2,517,20,502,8],[551,1,5],[522,4,0],[551,5,1],[522,16,0],[522,18,0]]),
([w10,w1,w2,w0,w4,w6,w3,w5],[[505],[6,514,570,515],[512],[2,523,570,504],[570,504,548],[3,604,1],[0,593,11],[6,10,512,19],[512,505,33,8,10],[2,19,26,10],[581,10,548,501],[3,19,1,10],[4,10,0,19],[20,6,8,17],[523,514],[646,523],[1,17,3,6],[11,6,0,17],[2,8,505,20],[570,8,548,500],[5,32,1,8],[0,8,4,31],[658,514],[1,29,5,2],[0,2,16,29],[1,604,3],[11,593,0],[0,1,18,28]]),
([w68,w1,w2,w0,w4,w3,w5],[[545,501],[579,6,504,515,12],[545,500],[545,500],[556,1,5],[531,0,16],[579,12,501,7],[500,20,15],[545,501,10],[556,1,3],[531,0,4],[579,6,500,15],[545,2,579,6],[556,3,1],[531,0,11],[545,500,2],[556,1,5],[531,4,0],[556,5,1],[531,16,0],[531,18,0]]),
([w1,w2,w0,w11,w4,w6,w3,w5],[[6,22,512,7],[512,505,33],[641,505],[2,7,26,21],[512,22,7],[3,7,1,22],[4,7,0,38],[14,6,15,17],[527,17,6],[524,527],[647,524],[1,17,3,6],[11,6,0,17],[653,505],[2,15,505,14],[505,25,15],[5,15,1,25],[0,15,4,37],[2,524,26],[505,504],[44,607,1],[45,597,0],[659,527],[1,29,5,2],[0,2,16,29],[1,607,3],[11,597,0],[0,1,18,28]]),
([w1,w2,w129,w0,w4,w3,w5],[[513,24,508],[513,590],[500,8,15],[577,2,682,21,508,7],[561,1,3],[542,0,4],[513,500],[513,500,8],[577,13,513,515],[561,3,1],[542,0,11],[513,500],[577,13,515,504],[561,3,1],[542,0,11],[577,2,500,20],[561,1,5],[542,4,0],[561,5,1],[542,16,0],[542,18,0]]),
([w1,w2,w130,w0,w4,w3,w5],[[546,501,12],[546,580],[501,10,7],[576,2,501,10],[564,1,3],[540,0,4],[546,501],[546,12,502],[576,13,546,17,12],[564,3,1],[540,0,11],[546,502],[576,13,515,504],[564,3,1],[540,0,11],[576,2,580,14,502,8],[564,1,5],[540,4,0],[564,5,1],[540,16,0],[540,18,0]]),
([w57,w1,w2,w0,w4,w6,w3,w5],[[505,630],[6,513,505,515],[505,15],[2,525,26],[505,504,627,5000],[1,612,5],[4,602,0],[6,22,512,7],[8,505,512,42],[2,7,26,21],[581,7,22],[3,7,1,22],[4,7,0,38],[20,6,8,17],[525,513],[648,525],[1,17,3,6],[11,6,0,17],[2,8,505,20],[505,627,502],[5,32,1,8],[0,8,4,31],[660,513],[1,29,5,2],[0,2,16,29],[1,612,3],[11,602,0],[0,1,18,28]]),
([w1,w2,w0,w13,w4,w21,w3,w5],[[12,10,9,21],[8,10,15,21],[519,10,21],[507,519,10],[645,507],[3,21,1,10],[4,10,0,40],[586,569,8],[643,569],[13,12,26,17],[586,9,12],[1,9,3,12],[11,12,0,17],[654,586],[27,8,13,30],[569,8,15],[5,15,1,8],[0,8,4,32],[27,507,13],[569,519],[5,609,1],[16,594,0],[657,519],[1,13,5,27],[0,13,16,35],[3,609,1],[4,594,0],[0,1,18,28]]),
([w27,w1,w2,w0,w13,w4,w3,w5],[[507],[12,510,9],[8,528,15],[622,528,685],[519],[3,610,1],[4,595,0],[12,10,9,21],[8,10,15,21],[622,21,10],[2,507,519,10],[3,21,1,10],[4,10,0,40],[510,528,8],[644,528],[23,12,2,17],[1,9,3,12],[11,12,0,17],[656,510],[2,8,23,30],[5,15,1,8],[0,8,4,32],[507,2,528,504],[5,610,1],[16,595,0],[1,29,5,2],[0,2,16,39],[0,1,18,28]]),
([w97,w1,w2,w0,w4,w3,w5],[[504,501,508],[507,511,6],[507,511],[507,500],[558,1,5],[533,0,16],[511,9,12],[500,8,15],[507,27,504],[558,1,3],[533,0,4],[511,12,6],[507,511,6],[558,3,1],[533,0,11],[507,500,14],[558,1,5],[533,4,0],[558,5,1],[533,16,0],[533,18,0]]),
([w1,w2,w127,w0,w4,w3,w5],[[510,9,508],[503,510],[508,7,10],[503,26,2],[563,1,3],[544,0,4],[510,508],[510,9,24],[503,2,23],[563,3,1],[544,0,11],[515,502,500],[503,2,23],[563,1,5],[544,0,16],[503,23,2],[563,1,5],[544,4,0],[563,5,1],[544,16,0],[544,18,0]]),
([w27,w71,w1,w2,w0,w4,w3,w5],[[591,625,684],[584],[6,510,24],[8,591,15],[621],[3,613,1],[4,603,0],[10,591,501,625],[528],[510],[2,584,23],[3,613,1],[0,603,11],[6,10,24,21],[8,10,15,21],[2,584,621,10],[3,21,1,10],[4,10,0,40],[510,528,8],[23,24,2,6],[1,24,3,6],[11,6,0,24],[2,8,23,30],[5,15,1,8],[0,8,4,32],[1,29,5,2],[0,2,16,39],[0,1,18,28]]),
([w9,w1,w2,w0,w4,w6,w3,w5],[[581,7],[6,634,518,567],[8,570,15,505],[2,632,26,518],[512],[1,608,5],[4,600,0],[6,22,512,567,515],[8,581,22,548,15],[2,22,26,518],[512,504,22],[3,38,1,22],[4,22,0,38],[14,6,8,17],[518,567],[518],[1,17,3,6],[11,6,0,17],[2,8,504,518],[25,504,628],[5,15,1,8],[0,8,4,31],[518,567],[1,29,5,2],[0,2,16,29],[1,608,3],[11,600,0],[0,1,18,28]]),
([w69,w1,w2,w0,w4,w6,w3,w5],[[7,516,588,10,623],[17,655,6,506,631],[516,8],[526,2,568],[516,572],[1,611,5],[4,596,0],[6,10,515,568],[548,25,516],[2,7,26,10],[628,22,504],[3,7,1,10],[4,7,0,19],[25,6,568,17],[526,568],[526],[1,17,3,6],[11,6,0,17],[2,25,516,526],[516,25,504],[5,37,1,25],[0,25,4,37],[526,568],[1,29,5,2],[0,2,16,29],[1,611,3],[11,596,0],[0,1,18,28]])]
noncomputable def stopD7 : List StD := [
([w1,w8,w0,w6,w7,w3,w5],[[662,520],[20,19,14,7],[23,582,9],[2,19,26,7],[3,7,1,36],[4,7,0,19],[20,6,14,17],[23,506,9,6],[620,619],[34,17,1,6],[635,0,620,17],[24,582,9],[652,503],[5,14,1,20],[0,14,4,31],[509,24,2,9],[1,9,3,23],[11,9,0,24],[668,1,619,2],[0,2,4,29],[0,1,18,28]]),
([w1,w2,w16,w0,w4,w3,w5],[[587,9,547,7],[615,19,509,7,676],[20,19,14,7],[23,7,13,21],[3,7,1,36],[4,7,0,19],[572,24,587,9],[14,24,30,9],[13,9,587,575],[1,9,3,41],[11,9,0,24],[20,575,14,680],[23,575,13],[34,665,1],[0,638,4],[575,13,517,14],[5,14,1,20],[0,14,4,31],[1,13,5,23],[0,13,16,39],[0,1,18,28]]),
([w113,w1,w2,w0,w4,w3,w5],[[22,500,10,503,677],[9,616,6,678],[25,501,8,507,526],[13,616,2],[1,664,3],[11,633,0],[6,10,9,19],[8,10,25,22],[2,19,13,10],[3,19,1,10],[4,10,0,19],[20,6,8,9],[13,9,2,6],[1,9,3,6],[11,9,0,17],[2,8,13,20],[5,32,1,8],[0,8,4,31],[1,13,5,2],[0,2,16,29],[0,1,18,28]]),
([w1,w2,w0,w31,w4,w6,w3,w5],[[6,7,22],[33,7,15],[22,7],[7,21],[22,7],[7,1,3],[7,0,4],[6,15,14],[6,17],[43,6,2],[574],[1,3],[6,0,11],[25,15],[15,14],[25,15],[15,1,5],[15,4,0],[2,26],[505],[1,3],[11,0],[585],[1,2,5],[2,16,0],[1,3],[11,0],[1,18,0]]),
([w1,w2,w0,w31,w4,w3,w5],[[6,22,512,7],[512,505,33],[518,22,512,7],[2,7,26,21],[3,7,1,22],[4,7,0,38],[14,6,15,17],[574,585],[574,2,585],[1,17,3,6],[11,6,0,17],[572,25,505,15],[2,15,505,14],[5,15,1,25],[0,15,4,37],[2,574,26],[1,666,3],[11,637,0],[1,29,5,2],[0,2,16,29],[0,1,18,28]]),
([w1,w78,w2,w0,w4,w3,w5],[[518,22,500,10,578],[12,10,588,19],[588,10,22],[2,19,26,10],[3,19,1,10],[4,10,0,19],[12,617,6,679],[25,589,15],[23,617,2],[1,669,5],[4,642,0],[14,6,15,12],[23,12,2,6],[1,17,3,12],[11,12,0,17],[2,15,23,14],[5,15,1,25],[0,15,4,37],[1,29,5,2],[0,2,16,39],[0,1,18,28]]),
([w1,w2,w0,w54,w4,w3,w5],[[12,10,9,21],[8,10,15,21],[583,513,21],[583,13,519,10],[3,21,1,10],[4,10,0,40],[618,12,569,8],[518,12,618,9],[13,12,26,17],[1,9,3,12],[11,12,0,17],[615,8,509,15,675],[27,8,13,30],[5,15,1,8],[0,8,4,32],[27,583,13],[3,667,1],[4,636,0],[1,13,5,27],[0,13,16,35],[0,1,18,28]]),
([w9,w1,w2,w35,w0,w4,w3,w5],[[7],[6,674,24],[502,505],[25,505,502],[2,26],[1,5],[4,0],[6,515,22],[22,512,508],[683,22],[2,26],[3,1],[4,0],[6,17],[6,17],[43,6,2],[1,3],[6,0,11],[8],[2,567,23],[1,3],[0,4],[2,504,25],[5,1],[0,4],[1,2,5],[2,16,0],[1,18,0]]),
([w69,w112,w1,w2,w0,w4,w3,w5],[[500,589],[22,501,623],[9,6],[8],[13,2],[1,5],[4,0],[7],[9,6],[25,500,589],[13,2],[1,3],[0,4],[6,9],[548,22],[2,13],[3,1],[4,0],[6,9],[9,2,13],[9,3,1],[9,0,11],[2,13],[5,1],[0,4],[13,2],[2,16,0],[1,18,0]])]
noncomputable def stopD6 : List StD := [
([w1,w16,w0,w6,w3,w5],[[2,19,26,7],[20,19,14,7],[23,582,9],[3,7,1,36],[4,7,0,19],[20,2,14,17],[24,572,9,2,526],[34,17,1,2],[0,2,4,17],[24,582,9],[5,14,1,20],[0,14,4,31],[1,9,3,23],[11,9,0,24],[0,1,18,28]])]
def stopD5 : List StD := []
theorem stopI5 : LevelN true stopT 5 stopD5 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC6x0 : levelOK true stopT stopt 5 (stopD5.map Prod.fst) ((stopD6.drop (0*32)).take 32) = true := by decide +kernel
theorem stopI6 : LevelN true stopT 6 stopD6 := levelStep stopB stopW stopI5 (chunks 32 stopD6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stopC6x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC7x0 : levelOK true stopT stopt 6 (stopD6.map Prod.fst) ((stopD7.drop (0*32)).take 32) = true := by decide +kernel
theorem stopI7 : LevelN true stopT 7 stopD7 := levelStep stopB stopW stopI6 (chunks 32 stopD7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stopC7x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC8x0 : levelOK true stopT stopt 7 (stopD7.map Prod.fst) ((stopD8.drop (0*32)).take 32) = true := by decide +kernel
theorem stopI8 : LevelN true stopT 8 stopD8 := levelStep stopB stopW stopI7 (chunks 32 stopD8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stopC8x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC9x0 : levelOK true stopT stopt 8 (stopD8.map Prod.fst) ((stopD9.drop (0*32)).take 32) = true := by decide +kernel
theorem stopI9 : LevelN true stopT 9 stopD9 := levelStep stopB stopW stopI8 (chunks 32 stopD9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stopC9x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC10x0 : levelOK true stopT stopt 9 (stopD9.map Prod.fst) ((stopD10.drop (0*32)).take 32) = true := by decide +kernel
theorem stopI10 : LevelN true stopT 10 stopD10 := levelStep stopB stopW stopI9 (chunks 32 stopD10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stopC10x0
  ))
theorem stopL : LowN true stopR stopT 11 := lowSearch stopB stopI10 (by decide +kernel)
def mtopT : Nat := 0xfee8eee8fee0a080fee8eee8fee0a080
def mtopR : List Nat := [0,1,2,3,4,5]
def mtopE : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,5,21),(5,3,35)]
theorem mtopB : baseOK mtopT mtopR mtopE = true := by decide +kernel
theorem mtopS0 : SliceN false mtopR mtopT (0xffffffff00000000ffffffff,9,[2,4,3,0,1]) := mkSlice (w:=0) mtopB s7_B (lower_down s7_L) (by decide +kernel)
theorem mtopS1 : SliceN false mtopR mtopT (0xffff0000ffff0000ffff0000ffff,9,[0,5,1,2,3]) := mkSlice (w:=0) mtopB s7_B (lower_down s7_L) (by decide +kernel)
theorem mtopS2 : SliceN false mtopR mtopT (0xffffffff00000000ffffffff00000000,8,[0,1,2,3,4]) := mkSlice (w:=32) mtopB s9_B (lower_down s9_L) (by decide +kernel)
theorem mtopS3 : SliceN false mtopR mtopT (0xffff0000ffff0000ffff0000ffff0000,8,[2,3,0,1,5]) := mkSlice (w:=16) mtopB s9_B (lower_down s9_L) (by decide +kernel)
theorem mtopS4 : SliceN false mtopR mtopT (0xff00ff00ff00ff00ff00ff00ff00ff,8,[2,0,1,5,4]) := mkSlice (w:=0) mtopB s10_B (lower_down s10_L) (by decide +kernel)
theorem mtopS5 : SliceN false mtopR mtopT (0x33333333333333333333333333333333,8,[0,2,3,4,5]) := mkSlice (w:=0) mtopB s10_B (lower_down s10_L) (by decide +kernel)
theorem mtopS6 : SliceN false mtopR mtopT (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[0,1,4,3,5]) := mkSlice (w:=4) mtopB s11_B (lower_down s11_L) (by decide +kernel)
theorem mtopS7 : SliceN false mtopR mtopT (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[2,3,5,1,4]) := mkSlice (w:=1) mtopB s11_B (lower_down s11_L) (by decide +kernel)
theorem mtopS8 : SliceN false mtopR mtopT (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,7,[3,0,1,5,4]) := mkSlice (w:=0) mtopB s13_B (lower_down s13_L) (by decide +kernel)
theorem mtopS9 : SliceN false mtopR mtopT (0x55555555555555555555555555555555,7,[1,2,3,4,5]) := mkSlice (w:=0) mtopB s13_B (lower_down s13_L) (by decide +kernel)
theorem mtopS10 : SliceN false mtopR mtopT (0xffff000000000000ffff000000000000,7,[0,1,2,3]) := mkSlice (w:=48) mtopB s8_B (lower_down s8_L) (by decide +kernel)
theorem mtopS11 : SliceN false mtopR mtopT (0xff000000ff000000ff000000ff,7,[0,1,2,5]) := mkSlice (w:=0) mtopB s2_B (lower_down s2_L) (by decide +kernel)
theorem mtopS12 : SliceN false mtopR mtopT (0x333333330000000033333333,7,[0,2,3,4]) := mkSlice (w:=0) mtopB s2_B (lower_down s2_L) (by decide +kernel)
theorem mtopS13 : SliceN false mtopR mtopT (0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0,4,1,5,2]) := mkSlice (w:=8) mtopB s14_B (lower_down s14_L) (by decide +kernel)
theorem mtopS14 : SliceN false mtopR mtopT (0xcccccccccccccccccccccccccccccccc,6,[2,5,3,4,0]) := mkSlice (w:=2) mtopB s14_B (lower_down s14_L) (by decide +kernel)
theorem mtopS15 : SliceN false mtopR mtopT (0xff00ff0000000000ff00ff,5,[2,0,1,4]) := mkSlice (w:=0) mtopB s3_B (lower_down s3_L) (by decide +kernel)
theorem mtopS16 : SliceN false mtopR mtopT (0xf0f0f0f000000000f0f0f0f0,5,[0,4,1,3]) := mkSlice (w:=4) mtopB s5_B (lower_down s5_L) (by decide +kernel)
theorem mtopS17 : SliceN false mtopR mtopT (0xf0f00000f0f00000f0f00000f0f,5,[5,0,1,3]) := mkSlice (w:=0) mtopB s3_B (lower_down s3_L) (by decide +kernel)
theorem mtopS18 : SliceN false mtopR mtopT (0xf0f00000f0f00000f0f00000f0f0000,5,[3,0,1,5]) := mkSlice (w:=16) mtopB s12_B (lower_down s12_L) (by decide +kernel)
theorem mtopS19 : SliceN false mtopR mtopT (0xf000f000f000f000f000f000f000f0,5,[0,1,4,5]) := mkSlice (w:=4) mtopB s5_B (lower_down s5_L) (by decide +kernel)
theorem mtopS20 : SliceN false mtopR mtopT (0x3333000033330000333300003333,5,[0,2,3,5]) := mkSlice (w:=0) mtopB s3_B (lower_down s3_L) (by decide +kernel)
theorem mtopS21 : SliceN false mtopR mtopT (0xcccc0000cccc0000cccc0000cccc,5,[5,0,2,3]) := mkSlice (w:=2) mtopB s4_B (lower_down s4_L) (by decide +kernel)
theorem mtopS22 : SliceN false mtopR mtopT (0x33003300330033003300330033003300,5,[0,2,4,5]) := mkSlice (w:=8) mtopB s4_B (lower_down s4_L) (by decide +kernel)
theorem mtopS23 : SliceN false mtopR mtopT (0xcc00cc00cc00cc00cc00cc00cc00cc,5,[2,0,5,4]) := mkSlice (w:=2) mtopB s4_B (lower_down s4_L) (by decide +kernel)
theorem mtopS24 : SliceN false mtopR mtopT (0x30303030303030303030303030303030,5,[0,3,4,5]) := mkSlice (w:=4) mtopB s4_B (lower_down s4_L) (by decide +kernel)
theorem mtopS25 : SliceN false mtopR mtopT (0x555555550000000055555555,5,[4,1,2,3]) := mkSlice (w:=0) mtopB s3_B (lower_down s3_L) (by decide +kernel)
theorem mtopS26 : SliceN false mtopR mtopT (0x55555555000000005555555500000000,5,[1,2,3,4]) := mkSlice (w:=32) mtopB s12_B (lower_down s12_L) (by decide +kernel)
theorem mtopS27 : SliceN false mtopR mtopT (0xaaaa0000aaaa0000aaaa0000aaaa,5,[2,5,1,3]) := mkSlice (w:=1) mtopB s5_B (lower_down s5_L) (by decide +kernel)
theorem mtopS28 : SliceN false mtopR mtopT (0xaa00aa00aa00aa00aa00aa00aa00aa,5,[2,1,5,4]) := mkSlice (w:=1) mtopB s4_B (lower_down s4_L) (by decide +kernel)
theorem mtopS29 : SliceN false mtopR mtopT (0xf0f0000000000000f0f00000000,4,[0,1,3]) := mkSlice (w:=32) mtopB s1_B (lower_down s1_L) (by decide +kernel)
theorem mtopS30 : SliceN false mtopR mtopT (0xf000f00000000000f000f0,4,[0,1,4]) := mkSlice (w:=4) mtopB s1_B (lower_down s1_L) (by decide +kernel)
theorem mtopS31 : SliceN false mtopR mtopT (0xf0000000f0000000f0000000f0,4,[0,1,5]) := mkSlice (w:=4) mtopB s1_B (lower_down s1_L) (by decide +kernel)
theorem mtopS32 : SliceN false mtopR mtopT (0xcc000000cc000000cc000000cc,4,[0,2,5]) := mkSlice (w:=2) mtopB s1_B (lower_down s1_L) (by decide +kernel)
theorem mtopS33 : SliceN false mtopR mtopT (0x303030300000000030303030,4,[0,3,4]) := mkSlice (w:=4) mtopB s1_B (lower_down s1_L) (by decide +kernel)
theorem mtopS34 : SliceN false mtopR mtopT (0x555500000000000055550000,4,[1,2,3]) := mkSlice (w:=16) mtopB s1_B (lower_down s1_L) (by decide +kernel)
theorem mtopS35 : SliceN false mtopR mtopT (0xaa000000aa000000aa000000aa,4,[1,2,5]) := mkSlice (w:=1) mtopB s1_B (lower_down s1_L) (by decide +kernel)
theorem mtopS36 : SliceN false mtopR mtopT (0x2222000022220000222200002222,4,[2,3,5]) := mkSlice (w:=1) mtopB s1_B (lower_down s1_L) (by decide +kernel)
def mtopZ : List SliceD := [(0xffffffff00000000ffffffff,9,[2,4,3,0,1]),(0xffff0000ffff0000ffff0000ffff,9,[0,5,1,2,3]),(0xffffffff00000000ffffffff00000000,8,[0,1,2,3,4]),(0xffff0000ffff0000ffff0000ffff0000,8,[2,3,0,1,5]),(0xff00ff00ff00ff00ff00ff00ff00ff,8,[2,0,1,5,4]),(0x33333333333333333333333333333333,8,[0,2,3,4,5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[0,1,4,3,5]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[2,3,5,1,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,7,[3,0,1,5,4]),(0x55555555555555555555555555555555,7,[1,2,3,4,5]),(0xffff000000000000ffff000000000000,7,[0,1,2,3]),(0xff000000ff000000ff000000ff,7,[0,1,2,5]),(0x333333330000000033333333,7,[0,2,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0,4,1,5,2]),(0xcccccccccccccccccccccccccccccccc,6,[2,5,3,4,0]),(0xff00ff0000000000ff00ff,5,[2,0,1,4]),(0xf0f0f0f000000000f0f0f0f0,5,[0,4,1,3]),(0xf0f00000f0f00000f0f00000f0f,5,[5,0,1,3]),(0xf0f00000f0f00000f0f00000f0f0000,5,[3,0,1,5]),(0xf000f000f000f000f000f000f000f0,5,[0,1,4,5]),(0x3333000033330000333300003333,5,[0,2,3,5]),(0xcccc0000cccc0000cccc0000cccc,5,[5,0,2,3]),(0x33003300330033003300330033003300,5,[0,2,4,5]),(0xcc00cc00cc00cc00cc00cc00cc00cc,5,[2,0,5,4]),(0x30303030303030303030303030303030,5,[0,3,4,5]),(0x555555550000000055555555,5,[4,1,2,3]),(0x55555555000000005555555500000000,5,[1,2,3,4]),(0xaaaa0000aaaa0000aaaa0000aaaa,5,[2,5,1,3]),(0xaa00aa00aa00aa00aa00aa00aa00aa,5,[2,1,5,4]),(0xf0f0000000000000f0f00000000,4,[0,1,3]),(0xf000f00000000000f000f0,4,[0,1,4]),(0xf0000000f0000000f0000000f0,4,[0,1,5]),(0xcc000000cc000000cc000000cc,4,[0,2,5]),(0x303030300000000030303030,4,[0,3,4]),(0x555500000000000055550000,4,[1,2,3]),(0xaa000000aa000000aa000000aa,4,[1,2,5]),(0x2222000022220000222200002222,4,[2,3,5])]
theorem mtopY : ∀ s ∈ mtopZ, SliceN false mtopR mtopT s := by
  unfold mtopZ
  simp only [List.forall_mem_cons]
  exact ⟨mtopS0,mtopS1,mtopS2,mtopS3,mtopS4,mtopS5,mtopS6,mtopS7,mtopS8,mtopS9,mtopS10,mtopS11,mtopS12,mtopS13,mtopS14,mtopS15,mtopS16,mtopS17,mtopS18,mtopS19,mtopS20,mtopS21,mtopS22,mtopS23,mtopS24,mtopS25,mtopS26,mtopS27,mtopS28,mtopS29,mtopS30,mtopS31,mtopS32,mtopS33,mtopS34,mtopS35,mtopS36,by simp⟩
def mtopC : List (Nat × List (Nat × Nat × Nat)) := [(9,[]),(6,[]),(4,[]),(14,[]),(7,[]),(5,[]),(8,[]),(13,[]),(3,[]),(2,[]),(1,[]),(5,[(0,0,1)]),(0,[]),(11,[]),(12,[]),(2,[(1,0,1)]),(0,[(1,3,4)]),(1,[(0,0,3)]),(2,[(1,2,1)]),(5,[(0,0,2)]),(0,[(0,3,0)]),(0,[(1,0,4)]),(3,[(1,0,3)]),(1,[(0,0,2)]),(3,[(1,3,1)]),(10,[]),(1,[(1,0,2)]),(3,[(0,2,0)]),(3,[(1,2,3)]),(5,[(1,1,2)]),(6,[(1,3,1)]),(4,[(0,1,2)]),(0,[(0,3,2)]),(1,[(1,3,2)]),(2,[(1,1,3)]),(4,[(1,1,2)]),(4,[(0,1,0)]),(34,[]),(2,[(0,0,3)]),(26,[]),(1,[(1,2,4)]),(2,[(1,0,2)]),(1,[(1,0,3)]),(2,[(0,0,2)]),(5,[(1,0,1)]),(18,[]),(0,[(0,3,4)]),(0,[(1,3,0)]),(0,[(1,4,2)]),(3,[(0,2,3)]),(6,[(1,1,3)]),(7,[(1,3,1)]),(3,[(0,0,3),(1,5,1)]),(3,[(1,2,0)]),(4,[(1,0,2)]),(0,[(0,0,4),(1,5,2)]),(1,[(0,0,4)]),(1,[(0,3,2),(1,5,4)]),(1,[(1,2,4),(0,0,5)]),(3,[(0,0,2)]),(4,[(1,1,0)]),(5,[(0,1,2)]),(5,[(1,0,2)]),(0,[(0,3,0),(1,5,4)]),(0,[(1,0,1)]),(0,[(1,0,2),(0,5,3)]),(0,[(1,4,2),(0,3,5)]),(1,[(1,3,4),(0,5,0)]),(4,[(0,0,1)]),(4,[(0,0,2)]),(12,[(0,0,1)]),(0,[(0,3,1)]),(0,[(0,3,2),(1,5,4)]),(0,[(1,3,4),(1,4,2),(0,3,6)]),(1,[(0,0,3),(1,5,2)]),(1,[(1,0,2),(0,5,1)]),(1,[(1,3,4),(1,4,2)]),(0,[(0,0,2),(1,5,4)]),(0,[(1,0,2),(1,2,4)]),(0,[(1,0,4),(0,3,5)]),(0,[(1,3,1)]),(2,[(0,0,1)]),(2,[(0,2,1),(1,5,3)]),(4,[(0,2,0)]),(4,[(1,0,1)]),(5,[(1,2,3)]),(11,[(0,0,1)]),(12,[(0,0,2)]),(30,[]),(0,[(0,0,3)]),(0,[(0,0,4),(1,5,3)]),(0,[(0,3,4),(1,3,4)]),(0,[(0,3,4),(1,5,0)]),(0,[(0,4,2)]),(0,[(0,4,2),(1,3,5)]),(0,[(1,0,1),(0,3,5)]),(0,[(1,0,2)]),(0,[(1,2,1)]),(0,[(1,3,4),(1,5,0)]),(0,[(1,3,4),(1,5,2)]),(0,[(1,4,1)]),(0,[(1,4,1),(0,3,5)]),(1,[(0,0,2),(1,0,2)]),(1,[(0,2,4)]),(1,[(1,0,2),(1,2,4),(0,0,6)]),(1,[(1,3,2),(0,0,5)]),(3,[(1,0,2)]),(17,[]),(31,[]),(0,[(1,0,2),(1,5,4),(0,3,6)]),(0,[(1,3,4),(0,5,1)]),(1,[(0,0,2),(1,5,3)]),(1,[(0,0,4),(1,5,2)]),(1,[(0,2,4),(1,0,5)]),(1,[(0,3,2),(1,5,0)]),(1,[(0,3,4),(1,5,2)]),(1,[(1,0,2),(1,5,3)]),(1,[(1,0,2),(1,5,4)]),(1,[(1,3,1),(0,0,5)]),(1,[(1,4,1),(0,0,5)]),(2,[(0,2,0),(1,5,3)]),(3,[(1,1,3)]),(4,[(1,0,3)]),(4,[(1,2,4)]),(4,[(1,3,4)]),(5,[(1,1,2),(0,5,3)]),(11,[(0,2,0)]),(11,[(1,0,1)]),(22,[]),(1,[(0,0,1)]),(1,[(0,2,3)]),(1,[(0,3,0)]),(1,[(1,3,4),(0,5,2)]),(1,[(1,3,4),(1,5,2),(0,0,6)]),(2,[(0,0,2),(1,5,1)]),(2,[(1,0,4)]),(2,[(1,1,4)]),(2,[(1,2,3)]),(2,[(1,2,4)]),(2,[(1,3,4)]),(3,[(1,0,1)]),(4,[(1,0,2),(0,1,5)]),(4,[(1,1,2),(0,1,2)]),(4,[(1,2,0)]),(4,[(1,2,3)]),(5,[(0,1,0)]),(5,[(1,0,3)]),(5,[(1,1,3)]),(19,[]),(32,[]),(0,[(0,1,4)]),(0,[(1,0,4),(0,5,1)]),(0,[(1,2,4)]),(0,[(1,2,4),(1,0,2)]),(0,[(1,3,0),(0,5,1)]),(0,[(1,3,4),(0,3,0)]),(0,[(1,3,4),(0,5,0)]),(0,[(1,3,4),(0,5,2)]),(0,[(1,4,2),(0,5,1)]),(2,[(0,0,3),(1,5,1)]),(2,[(0,2,0)]),(2,[(1,0,3)]),(4,[(1,0,4)]),(4,[(1,1,3)]),(4,[(1,1,4)]),(5,[(0,0,4)]),(5,[(1,1,0)]),(5,[(1,1,2),(0,5,0)]),(5,[(1,3,4)]),(11,[(0,2,1)]),(11,[(1,2,1)]),(21,[]),(24,[]),(27,[]),(28,[]),(36,[]),(0,[(0,0,1)]),(0,[(0,1,3)]),(0,[(0,2,3)]),(0,[(0,2,4)]),(0,[(0,3,0),(1,3,0)]),(0,[(0,3,1),(1,5,4)]),(0,[(1,0,2),(0,5,3),(0,5,1)]),(0,[(1,0,2),(0,5,4)]),(0,[(1,0,2),(0,5,4),(0,5,1)]),(0,[(1,0,4),(0,5,2)]),(0,[(1,0,4),(0,5,3)]),(0,[(1,0,4),(1,4,2)]),(0,[(1,2,4),(0,3,2)]),(0,[(1,2,4),(0,3,5)]),(1,[(0,0,3),(1,0,3)]),(1,[(1,0,2),(0,5,3)]),(1,[(1,0,2),(1,2,4)]),(1,[(1,0,3),(0,5,2)]),(1,[(1,2,3)]),(1,[(1,2,4),(0,0,2)]),(1,[(1,2,4),(0,5,0)]),(1,[(1,2,4),(0,5,3)]),(1,[(1,3,2),(0,5,0)]),(1,[(1,3,4)]),(1,[(1,3,4),(0,3,2),(1,6,4)]),(1,[(1,3,4),(1,4,2),(0,2,5)]),(2,[(0,1,3)]),(2,[(1,1,2)]),(3,[(0,0,2),(1,5,1)]),(3,[(0,1,2)]),(3,[(0,1,3)]),(3,[(0,2,0),(1,5,3)]),(3,[(0,2,1)]),(3,[(1,0,4)]),(3,[(1,1,2)]),(3,[(1,1,4)]),(3,[(1,2,4)]),(4,[(0,0,4)]),(4,[(0,1,3)]),(5,[(0,0,3)]),(5,[(1,1,2),(0,0,5)]),(5,[(1,2,0)]),(10,[(1,2,3)]),(11,[(0,0,2)]),(11,[(0,0,3)]),(11,[(1,0,1),(0,0,1)]),(11,[(1,2,0)]),(12,[(0,0,3)]),(12,[(1,0,2)]),(15,[]),(20,[]),(23,[]),(25,[]),(27,[(1,2,3)]),(29,[]),(0,[(0,0,1),(1,5,4)]),(0,[(0,0,2)]),(0,[(0,0,2),(1,5,4),(1,0,2)]),(0,[(0,0,3),(1,0,1)]),(0,[(0,0,3),(1,0,4)]),(0,[(0,0,3),(1,2,1)]),(0,[(0,0,3),(1,3,4)]),(0,[(0,0,3),(1,5,2)]),(0,[(0,0,3),(1,5,4)]),(0,[(0,0,4)]),(0,[(0,0,4),(1,3,4)]),(0,[(0,1,2)]),(0,[(0,1,2),(1,2,4)]),(0,[(0,1,4),(1,2,4)]),(0,[(0,3,0),(0,4,2)]),(0,[(0,3,0),(1,3,1)]),(0,[(0,3,0),(1,4,1)]),(0,[(0,3,0),(1,4,2)]),(0,[(0,3,0),(1,5,1)]),(0,[(0,3,2),(0,4,0)]),(0,[(0,3,2),(1,4,0)]),(0,[(0,3,4),(0,0,2)]),(0,[(0,3,4),(1,0,1)]),(0,[(0,3,4),(1,0,2)]),(0,[(0,3,4),(1,2,1)]),(0,[(0,3,4),(1,3,0)]),(0,[(0,3,4),(1,3,1)]),(0,[(0,3,4),(1,3,2)]),(0,[(1,0,1),(1,4,2)]),(0,[(1,0,2),(0,0,4),(1,6,2)]),(0,[(1,0,2),(1,2,3),(0,5,3)]),(0,[(1,0,2),(1,2,4),(0,5,1)]),(0,[(1,0,3)]),(0,[(1,0,3),(0,0,4),(1,6,2)]),(0,[(1,0,3),(1,2,1)]),(0,[(1,0,4),(0,3,1)]),(0,[(1,0,4),(1,2,1)]),(0,[(1,0,4),(1,3,1)]),(0,[(1,0,4),(1,3,2)]),(0,[(1,0,4),(1,4,1)]),(0,[(1,1,2)]),(0,[(1,2,4),(1,0,5),(0,3,6)]),(0,[(1,3,0),(0,3,2)]),(0,[(1,3,0),(0,4,2)]),(0,[(1,3,0),(0,4,5)]),(0,[(1,3,0),(1,4,1)]),(0,[(1,3,0),(1,4,2)]),(0,[(1,3,1),(1,4,2)]),(0,[(1,3,2)]),(0,[(1,3,2),(0,5,4)]),(0,[(1,3,4),(0,3,2)]),(0,[(1,3,4),(1,0,1)]),(0,[(1,3,4),(1,0,2)]),(0,[(1,3,4),(1,2,1)]),(0,[(1,3,4),(1,4,1)]),(0,[(1,3,4),(1,4,2)]),(0,[(1,3,4),(1,4,2),(0,3,0)]),(0,[(1,3,4),(1,5,0),(0,6,1)]),(0,[(1,3,4),(1,5,2),(0,6,0)]),(0,[(1,3,4),(1,5,2),(0,6,1)]),(0,[(1,4,2),(0,3,1)]),(0,[(1,4,2),(1,3,5)]),(0,[(1,4,2),(1,4,1)]),(0,[(1,4,2),(1,5,1)]),(1,[(0,0,1),(1,5,2)]),(1,[(0,0,2),(0,3,4)]),(1,[(0,0,2),(1,0,3)]),(1,[(0,0,2),(1,0,4)]),(1,[(0,0,2),(1,3,4)]),(1,[(0,0,2),(1,5,4)]),(1,[(0,0,3),(0,2,4)]),(1,[(0,0,3),(1,2,4)]),(1,[(0,0,4),(0,2,3)]),(1,[(0,0,4),(1,0,1)]),(1,[(0,0,4),(1,2,1)]),(1,[(0,0,4),(1,2,3)]),(1,[(0,0,4),(1,3,1)]),(1,[(0,3,0),(1,3,2)]),(1,[(0,3,0),(1,5,2)]),(1,[(0,3,0),(1,5,4)]),(1,[(0,3,1),(1,5,2)]),(1,[(0,3,4)]),(1,[(1,0,2),(0,0,3)]),(1,[(1,0,2),(0,0,4)]),(1,[(1,0,2),(1,2,3)]),(1,[(1,0,2),(1,2,4),(0,0,6),(0,5,1)]),(1,[(1,0,2),(1,3,1)]),(1,[(1,0,2),(1,3,1),(0,0,6)]),(1,[(1,0,2),(1,3,4)]),(1,[(1,0,2),(1,4,1)]),(1,[(1,0,3),(0,0,4)]),(1,[(1,0,3),(0,2,4)]),(1,[(1,0,3),(0,2,5)]),(1,[(1,0,3),(0,5,1)]),(1,[(1,0,3),(1,2,4)]),(1,[(1,0,4)]),(1,[(1,0,4),(0,5,2)]),(1,[(1,1,3)]),(1,[(1,2,4),(0,0,1)]),(1,[(1,2,4),(0,5,1)]),(1,[(1,2,4),(1,0,5)]),(1,[(1,3,0)]),(1,[(1,3,0),(0,3,2),(1,6,4)]),(1,[(1,3,2),(0,0,1)]),(1,[(1,3,2),(0,0,2)]),(1,[(1,3,2),(0,5,1)]),(1,[(1,3,2),(1,0,1)]),(1,[(1,3,2),(1,0,4)]),(1,[(1,3,2),(1,2,4)]),(1,[(1,3,2),(1,4,1)]),(1,[(1,3,4),(0,0,1)]),(1,[(1,3,4),(0,0,2)]),(1,[(1,3,4),(1,4,2),(0,0,6)]),(1,[(1,3,4),(1,4,2),(0,6,0)]),(1,[(1,4,2),(1,3,5),(0,0,6)]),(2,[(0,0,1),(1,5,3)]),(2,[(0,1,2)]),(2,[(0,2,3)]),(2,[(1,2,0)]),(3,[(0,0,1)]),(3,[(0,0,3)]),(3,[(1,2,1)]),(3,[(1,2,3),(0,5,4)]),(3,[(1,3,4)]),(4,[(1,1,0),(0,2,5)]),(5,[(0,2,0)]),(5,[(1,0,4)]),(7,[(1,1,3)]),(10,[(0,0,2)]),(10,[(1,1,3)]),(11,[(0,1,0)]),(11,[(1,2,1),(0,0,4)]),(12,[(0,1,0)]),(12,[(0,1,2)]),(12,[(1,0,1)]),(12,[(1,1,2)]),(12,[(1,1,2),(0,0,4)]),(16,[(1,3,2)]),(33,[]),(35,[])]
def mtopt : Tabs := (mtopC.map (mkCut false mtopZ),[(38,6),(22,6),(26,18),(22,18),(13,5),(35,3),(21,5),(7,5),(26,24),(13,9),(25,9),(7,6),(13,12),(25,24),(22,20),(28,44),(35,34),(37,5),(35,19),(7,3),(42,44),(21,49),(28,24),(25,49),(35,33),(35,11),(28,20),(21,20),(25,19),(7,11),(42,34),(13,14),(13,44),(35,50),(26,50),(37,44),(22,50),(22,52),(25,11),(41,44),(28,56),(22,19),(35,49),(41,9),(38,44),(38,34),(42,10),(28,52),(26,19),(13,11),(26,10),(26,11),(38,14),(26,14),(7,19),(42,14),(21,19),(37,52),(41,49),(42,11),(7,14),(22,14),(37,33),(21,52),(28,14),(42,56),(25,56),(28,18),(28,50),(38,50),(41,11),(26,56),(35,44),(37,49),(38,52),(42,50)],[(7,50,11,22,14,35),(7,52,5,22,14,21),(35,56,49,26,50,25),(7,56,11,28,14,25),(13,19,5,25,11,7),(7,49,11,21,5,35),(7,56,5,26,14,25),(38,56,50,28,44,26),(7,44,5,38,14,13),(25,50,19,26,56,35),(13,56,11,28,14,25),(21,14,5,22,52,7),(21,50,19,22,52,35),(22,56,19,28,52,26),(21,11,5,25,19,7),(7,56,11,28,5,26),(35,52,49,22,50,21),(28,5,14,21,52,13),(13,52,5,28,14,21),(35,5,11,37,49,7),(21,56,19,28,52,25),(13,50,5,26,14,35),(26,44,11,28,56,38),(28,19,52,25,56,22),(13,19,5,25,11,21),(35,44,49,38,50,37),(21,44,5,28,52,37),(7,50,19,22,14,35),(13,50,11,22,44,35),(22,49,19,21,52,35),(35,44,49,38,50,41),(7,49,19,21,5,35),(7,50,11,21,14,35),(35,44,49,42,50,37),(7,50,11,28,14,35),(26,49,19,25,56,35),(35,14,11,38,50,7),(21,14,5,22,52,13),(13,50,11,22,14,35),(22,5,14,21,52,7),(7,50,11,38,14,35),(7,52,5,22,14,37),(35,56,49,26,50,41),(13,56,11,28,44,25),(21,50,49,22,52,35),(28,11,14,25,56,7),(7,44,5,38,14,37),(13,56,11,28,14,41),(22,11,14,25,19,7),(28,19,52,26,56,21),(35,44,49,38,50,13),(28,19,52,25,56,7),(7,44,5,38,14,41),(26,5,19,13,56,7),(7,44,5,42,14,41),(7,49,11,37,5,35),(25,5,11,21,19,13),(22,44,14,28,52,38),(28,49,52,25,56,21),(42,52,50,28,44,22),(13,50,5,25,14,35),(25,52,19,28,56,21),(26,52,19,28,56,22),(28,19,52,25,56,21),(7,56,11,28,14,41),(21,56,19,28,52,26),(22,44,5,28,52,38),(25,44,11,28,56,41),(28,5,14,21,52,7),(7,56,5,26,14,41),(35,52,49,26,50,21),(42,5,50,13,44,7),(22,56,50,28,52,26),(28,50,52,26,56,22),(37,56,49,28,44,25),(26,44,11,28,56,42),(7,56,19,28,5,26),(13,19,5,26,11,22),(37,11,5,35,49,7),(7,56,11,28,5,35),(7,56,19,28,14,25),(21,56,49,28,52,25),(7,44,5,22,14,13),(7,49,5,35,11,21),(7,56,11,28,14,35),(13,49,5,25,11,37),(25,44,11,28,19,38),(25,50,19,26,52,35),(35,56,50,25,49,26),(37,56,49,28,52,25),(38,49,50,21,44,35),(13,52,5,28,44,21),(25,50,49,26,56,35),(35,44,49,42,50,41),(35,52,49,28,50,21),(7,44,5,35,14,13),(13,50,5,26,44,35),(13,50,5,42,11,38),(22,11,14,26,19,7),(25,44,11,28,56,35),(26,44,5,28,56,37),(35,14,11,37,50,7),(35,44,49,42,50,13),(37,50,49,22,44,35),(38,56,50,28,44,42),(41,52,49,28,44,21),(7,44,5,26,14,13),(7,56,11,21,14,25),(7,56,11,28,5,42),(7,56,11,28,14,21),(13,49,5,41,11,21),(21,11,5,25,19,13),(26,5,11,21,56,7),(26,44,11,28,19,38),(28,19,52,26,56,7),(28,19,52,26,56,22),(35,44,50,13,49,42),(35,52,49,22,50,37),(35,56,49,42,50,25),(38,19,14,35,50,22),(7,19,11,28,14,25),(7,44,5,42,14,13),(7,44,11,37,14,41),(7,50,11,28,5,35),(7,50,11,37,14,35),(7,50,19,21,14,35),(7,52,5,38,14,21),(7,52,11,28,14,21),(13,50,5,42,14,35),(13,50,11,38,44,35),(13,52,5,28,14,37),(21,50,19,7,52,35),(21,50,19,26,52,35),(21,50,19,38,52,35),(21,56,49,28,52,26),(22,5,11,21,52,7),(22,49,52,35,19,21),(25,44,11,28,19,42),(25,44,11,28,56,38),(25,50,5,26,56,35),(26,44,5,28,52,38),(26,49,50,25,56,35),(26,52,19,28,56,21),(28,5,11,21,52,13),(28,11,14,26,56,7),(28,49,19,25,52,35),(28,49,50,21,52,35),(28,49,52,35,19,21),(28,50,49,26,56,22),(35,5,19,37,49,7),(35,14,11,37,49,7),(35,52,49,22,50,7),(35,52,49,26,50,25),(35,52,49,28,44,21),(35,56,49,42,50,41),(37,11,19,7,5,41),(38,5,14,37,44,7),(38,19,11,35,50,25),(38,56,19,28,44,26),(38,56,50,21,44,26),(41,50,49,26,44,35),(41,50,49,42,44,35),(42,19,11,35,50,25),(7,44,5,35,14,37),(7,44,5,38,11,13),(7,49,5,25,11,21),(7,49,5,35,11,37),(7,49,11,22,5,35),(7,49,11,28,14,35),(7,49,19,37,5,35),(7,50,11,22,44,35),(7,50,14,35,11,38),(7,50,19,38,14,35),(7,52,11,28,14,35),(7,56,5,42,14,41),(7,56,11,28,44,25),(13,19,5,25,11,22),(13,19,5,26,11,7),(13,49,5,35,11,37),(13,49,5,41,11,37),(13,50,5,28,14,35),(13,50,5,42,11,22),(13,50,11,21,14,35),(13,50,11,28,14,35),(13,50,11,28,44,25),(13,52,5,22,14,21),(13,52,5,28,14,25),(13,56,11,28,44,21),(21,11,5,26,19,7),(21,44,5,22,52,37),(21,44,5,28,52,13),(21,50,5,26,52,35),(21,50,19,22,44,35),(21,50,19,28,52,35),(22,49,19,21,52,38),(22,49,19,37,52,35),(22,49,50,21,52,35),(22,56,19,28,52,25),(25,5,11,21,49,13),(25,14,11,26,56,7),(25,14,11,26,56,13),(25,50,19,22,56,35),(25,52,19,28,44,21),(25,52,19,28,56,35),(25,52,49,28,56,21),(26,5,11,21,19,7),(26,5,11,21,19,13),(26,44,5,28,56,42),(26,44,11,28,52,38),(26,44,11,28,56,35),(26,44,11,28,56,37),(26,49,19,25,52,35),(26,49,19,41,56,35),(26,52,50,28,56,22),(28,11,5,25,56,7),(28,11,14,21,56,7),(28,19,5,25,56,7),(28,49,52,25,19,21),(28,50,52,26,56,21),(35,5,49,7,11,37),(35,14,5,38,50,7),(35,14,11,42,49,7),(35,14,11,42,50,7),(35,52,49,7,50,21),(35,52,49,28,56,21),(35,52,49,38,50,37),(37,11,49,7,5,35),(37,50,49,22,52,35),(37,50,49,38,44,35),(37,50,49,38,52,35),(37,56,49,28,44,26),(38,56,19,28,44,25),(38,56,50,28,44,25),(38,56,50,28,52,26)],[[1,2,4,0,1]])
theorem mtopW : TabsP false mtopR mtopT mtopt := ⟨cutsGood mtopY (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def mtopD11 : List StD := [
([w1,w2,w0,w4,w3,w5],[[14,12,7,11],[3,13,19,12],[2,11,5000,4,12],[510,1,6,13],[512,0,5000,5,32],[5000,9,8,3,14],[4,14,2,8],[510,6,1,14],[512,17,5000,0,37],[5000,2,3,4,9],[510,10,1,3],[512,5,5000,0,21],[510,1,10,2],[512,0,5000,25,23],[512,0,18,15]])]
noncomputable def mtopD10 : List StD := [
([w12,w1,w2,w0,w4,w3,w5],[[],[],[505,19],[505,5000,28],[523,1,505,508,38],[546,0,505,509,5],[505,31],[500,13,19,12],[500,27,4,12],[523,1,6,13],[546,0,514,5],[505,14],[505,8],[523,6,505,14],[546,17,505,37],[2,3,4,9],[523,10,1,3],[546,5,514,0],[523,1,10,2],[546,0,514,25],[546,0,514,18]]),
([w1,w2,w8,w0,w4,w3,w5],[[505,31],[],[3,16,504,11],[2,11,504,31],[526,1,504,33],[516,0,504,16],[],[505,24,3,7],[505,7,2,5000],[526,6,1,42],[516,17,514,0,24],[5000,22,504,3],[5000,26,502,504,2],[526,15,504,508,1],[516,512,504,509,0],[5000,2,3,4,9],[526,10,1,3],[516,5,0,21],[526,1,10,2],[516,0,25,23],[516,0,18,15]]),
([w10,w1,w2,w0,w4,w3,w5],[[],[506,505,14,7],[],[506,502,2,5000,4],[517,1,6,508],[520,0,5000,17,509],[500,13,7,16],[41,39],[500,16,5000,4,13],[517,1,6,13],[520,0,5000,5,16],[506,22,3,14],[4,14,2,8],[517,6,1,14],[520,17,5000,0,37],[506,3,5000,4,22],[517,10,1,3],[520,5,5000,0,36],[517,1,10,2],[520,0,5000,25,23],[520,0,18,15]]),
([w1,w2,w0,w11,w4,w3,w5],[[14,12,504,11],[41,39],[],[2,11,504,12],[542,1,504,27],[547,0,504,32],[5000,9,8,501,19],[505,8,501,14],[4,14,2,8],[542,6,1,14],[547,17,5000,0,37],[],[5000,2,19,501,9],[542,10,501,21],[547,5,501,21],[5000,2,502,501,4],[542,50,501,508,1],[547,46,501,509,0],[542,1,10,2],[547,0,5000,25,23],[547,0,18,15]]),
([w19,w1,w2,w0,w4,w3,w5],[[],[502,5000],[502,5000,9],[],[556,1,502,508,10],[532,0,502,509,25],[500,27,7,11],[500,16,19,11],[502,48],[556,1,513,6],[532,0,5,16],[9,8,3,14],[502,2],[556,6,513,1],[532,17,0,37],[502,26],[556,10,513,1],[532,5,0,21],[556,1,502,2],[532,0,502,34],[532,0,513,15]]),
([w1,w2,w0,w13,w4,w3,w5],[[505,14,7,11],[3,13,501,19],[13,501,12],[2,11,4,12],[533,1,6,13],[521,0,5,32],[505,20],[],[505,14,2,20],[533,6,1,14],[521,17,514,0,37],[],[5000,2,3,501,29],[533,10,501,3],[521,5,501,36],[5000,23,502,501,2],[533,10,501,508,1],[521,43,501,509,0],[533,1,10,2],[521,0,25,23],[521,0,18,15]]),
([w1,w2,w0,w4,w3,w20,w5],[[14,13,504,33],[3,13,504,27],[513,2,504,13],[510],[],[580,0,504,33],[5000,9,8,3,14],[513,4,2,8],[510,38],[508,505,20],[580,17,525],[513,2,5000,4,9],[510,6],[508,5000,45],[580,5,525],[510,10],[508,502,30],[580,0,525],[],[580,0,510,508],[580,0,508]]),
([w1,w2,w0,w4,w3,w23,w5],[[14,12,7,11],[3,13,501,21],[513,2,5000,4,12],[510,6],[508,16],[564,0,525],[5000,21,8,501,3],[513,4,2,8],[510,1],[508,505,24],[564,17,525],[513,2,501,22],[510],[],[564,5,501,21],[510,15],[508,502,30],[564,0,525],[],[564,0,510,15],[564,5,508]]),
([w1,w39,w2,w0,w4,w3,w5],[[502,31],[505,7],[3,13,19,12],[502,4],[603,1,513,6],[593,0,514,5],[],[502,5000,29],[],[603,1,502,508,38],[593,0,502,509,25],[505,14],[502,28],[603,6,505,14],[593,17,505,37],[502,4],[603,10,513,1],[593,5,514,0],[603,1,502,23],[593,0,502,23],[593,0,513,15]]),
([w1,w2,w0,w4,w6,w3,w5],[[505,8,5000,11],[3,13,19,12],[502,2,5000,28,12],[27,12],[540,1,6,13],[548,0,5000,5,32],[505,8,3,20],[502,28],[],[540,6,1,8],[548,17,514,0,20],[502,2,5000,9],[5000,21,3],[540,10,1,3],[548,5,5000,0,21],[],[540,1,513,10,2],[548,0,5000,25,34],[540,6,1,508],[548,17,5000,0,509],[548,0,18,15]]),
([w1,w2,w0,w4,w3,w36,w5],[[505,14,42,11],[3,13,19,12],[513,2,5000,4,12],[510,38],[508,12],[600,0,525],[505,8,3,14],[505,14,2,8],[510],[],[600,17,525],[513,2,5000,4,9],[510,1],[508,5000,9],[600,5,525],[510,38],[508,502,4],[600,0,525],[],[600,0,510,508],[600,17,508]]),
([w1,w2,w0,w4,w3,w32,w5],[[14,12,7,11],[3,13,19,12],[502,2,513,23],[510,10],[508,513],[597,0,525],[5000,9,8,3,14],[502,23,513,2],[510,38],[508,505,7],[597,17,525],[502,2,513,26],[510,15],[508,513],[597,5,525],[510],[],[597,0,525],[],[597,0,510,15],[597,0,508]]),
([w1,w2,w0,w4,w3,w5,w17],[[514,14,7,11],[3,13,19,12],[513,2,5000,4,12],[510,508],[512,18],[509,12],[514,8,3,14],[513,4,2,8],[510,508],[512,18],[509,505,7],[513,2,5000,4,9],[510,15],[512,509],[509,5000,19],[510,15],[512,509],[509,502,4],[512]])]
noncomputable def mtopD9 : List StD := [
([w1,w2,w0,w53,w4,w3,w5],[[505,7],[501,41],[501,500,13],[500,11,4,12],[611,1,6,13],[592,0,514,5],[505,14],[505,14],[505,8],[611,6,505,14],[592,17,505,37],[],[501,19],[611,10,501],[592,5,501],[501,502],[611,10,501],[592,46,501],[611,1,608,10,2],[592,0,514,25],[592,0,514,18]]),
([w1,w2,w0,w26,w4,w3,w5],[[561,20,503,5000,11],[506,3,19,12],[500,13,503,504,12],[502,23],[615,1,513,6],[577,0,5,32],[561,20,503],[],[502,2],[615,6,513,1],[577,17,864,0,20],[506,21,503,521],[502,29],[615,10,513,1],[577,5,0,21],[502,2],[615,6,513,1],[577,17,503,509],[615,1,502,2],[577,0,502,23],[577,0,513,15]]),
([w12,w1,w8,w0,w4,w3,w5],[[],[],[505,7],[505,5000,28],[602,1,505,42],[591,0,505,24],[],[504,500],[504,500],[602,1,504],[591,0,504],[504,8],[504,14],[602,15,504],[591,504,14],[674,2,4,9],[602,10,537,1],[591,5,514,0],[602,1,537,10],[591,0,514,25],[591,0,514,18]]),
([w12,w1,w2,w0,w11,w4,w3,w5],[[],[],[2524,9,544,501],[],[2504,2,584,2537,28,5000],[2504,1,797,38,606],[2504,0,756,5,541],[2504,504],[2562,41,39],[],[2562,2,27,2504,4,12],[2504,1,12,6,27],[2504,0,12,5,32],[2524,9,8,19,14],[2504,544,14],[2504,4,14,2537,2,8],[2504,6,20,1,14],[2504,17,14,0,37],[],[2537,2,19,4,9],[2504,10,19,2518,1,21],[2504,5,19,2518,0,21],[2537,2,531,4,504],[2504,50,523,1,549],[2504,46,546,0,581],[2610,1,4,2562,10,2],[2504,0,2,2713,25,23],[2504,0,1,18,15]]),
([w12,w1,w2,w0,w4,w21,w3,w5],[[],[],[2510,3,562,19],[2510,4,502,28,507],[],[2510,1,798,38,710],[2510,0,758,5,661],[2504,504],[2513,3,13,2504,19,12],[2513,48,35],[],[2547,1,12,2513,6,13],[2510,0,12,2543,5,32],[2510,9,8,2504,3,14],[2510,4,14,28,8],[2510,562,8],[2510,6,20,1,14],[2510,17,14,0,37],[2514,23,3,2510,4,9],[2557,3,504],[2504,10,19,2513,1,3],[2510,5,3,2572,0,21],[],[2510,1,4,10,23],[2510,0,4,25,23],[2510,1,523,6,549],[2510,0,546,5,581],[2510,0,1,18,15]]),
([w12,w1,w2,w0,w4,w3,w20,w5],[[],[],[2520,3,646,19],[2520,2,664,28,5000],[2520,6,523,38],[],[2520,0,757,5,635],[2504,504],[2513,3,13,2504,19,27],[2513,2,27,4,13],[2513,51,57],[],[2520,0,13,5,57],[2520,9,8,2504,3,14],[2520,4,14,2,8],[2520,6,20,38,14],[2520,523,549],[2520,17,14,0,37],[2514,2,3,4,9],[2504,10,19,2520,6,3],[2561,45,549],[2520,5,3,2581,0,21],[2520,6,4,10,2],[2520,531,30,549],[2520,0,2,25,23],[],[2520,0,6,18,549],[2520,0,546,5,581]]),
([w12,w1,w2,w81,w0,w4,w3,w5],[[],[],[2537,531,561],[2537,3,561,501,19],[2537,2,531,28],[2537,1,796,2578,38,850],[2537,0,752,5,848],[2514,674,31],[2514,531,504,12],[2557,3,13,19,12],[2514,2,27,23,12],[2598,1,12,2514,6,13],[2537,0,12,2514,5,32],[2537,531,561,20],[2537,21,8,3,14],[2537,23,14,2,8],[2514,6,20,2548,1,14],[2537,17,14,0,37],[],[],[2537,1,523,2557,15,549],[2537,0,546,52,581],[2537,672,29],[2700,10,19,2537,1,3],[2537,5,3,0,21],[2537,1,30,2548,10,2],[2537,0,2,25,23],[2537,0,1,586,15]]),
([w12,w1,w2,w0,w4,w7,w3,w5],[[],[],[2510,9,529,501],[2510,4,502,529,507],[2510,529,501],[2510,1,799,38,640],[2510,0,754,5,637],[2517,31],[2557,22,13,9,12],[2526,26,27,2510,4,12],[2557,500,628],[2547,1,12,6,13],[2510,0,12,2543,5,32],[2510,9,8,2518,29,14],[2510,4,14,529,8],[2510,529,14],[2510,6,20,1,14],[2510,17,14,0,37],[2537,672,29],[],[2518,10,9,1,22],[2510,5,9,2518,0,40],[],[2510,1,4,10,26],[2510,0,4,25,47],[2510,628,523],[2510,5,546,0,581],[2510,0,1,18,15]]),
([w12,w1,w2,w0,w4,w3,w23,w5],[[],[],[2520,3,647,501],[2520,2,662,28,5000],[2520,1,523,549],[2520,647,549],[2520,0,753,5,638],[2551,537,31],[2513,3,13,2518,21,12],[2513,2,27,4,12],[2513,1,12,6,13],[2513,500,39,549],[2520,0,12,5,32],[2520,21,8,2518,3,14],[2520,4,14,2,8],[2520,6,20,1,14],[2520,647,14],[2520,17,14,0,37],[2537,2,3,4,22],[2518,53,54],[],[2520,5,3,2581,0,21],[2520,1,4,15,2],[2520,531,30,549],[2520,0,2,25,23],[],[2520,0,1,18,15],[2520,5,546,0,581]]),
([w12,w1,w2,w0,w4,w3,w32,w5],[[],[],[2510,3,585,608,19],[2510,2,502,28,586],[2510,10,523,38],[2510,585,549],[2510,0,755,5,639],[2551,537,31],[2513,3,13,2562,19,12],[2513,2,27,23,12],[2547,15,12,2520,10,13],[2513,500,35,549],[2510,0,12,2543,5,32],[2510,9,8,2561,3,14],[2510,23,14,2,8],[2510,10,20,38,14],[2510,585,14],[2510,17,14,0,37],[2548,2,3,2510,26,9],[2561,10,19,15,3],[2561,586,549],[2510,5,3,2581,0,21],[2510,61,58],[],[2510,0,2,25,23],[],[2510,0,10,18,15],[2510,0,546,25,581]]),
([w10,w1,w2,w8,w0,w4,w3,w5],[[],[2523,24,505,7,503],[],[],[2523,2,535,2519,4,5000],[2523,1,526,6,528],[2523,0,516,17,515],[2523,504,511,500],[],[2556,41,504],[2615,2,16,2556,4,504],[2523,1,16,6,33],[2523,0,655,5,16],[],[2556,22,24,3,7],[2523,4,7,2619,2,5000],[2523,6,7,1,42],[2523,17,7,0,24],[2556,22,506,3,501],[2519,26,568,2,504],[2523,15,813,1,559],[2523,504,655,589],[2519,2,3,4,22],[2519,10,45,1,3],[2523,5,3,2573,0,36],[2519,1,4,10,2],[2523,0,2,2573,25,23],[2523,0,1,18,15]]),
([w19,w1,w2,w8,w0,w4,w3,w5],[[],[2505,7,535,503,5000],[],[2505,3,535,5000,9],[],[2505,1,526,10,528],[2505,0,516,25,515],[2614,504,519,500],[],[2615,3,16,2505,19,11],[2505,48,60],[2505,1,11,6,33],[2505,0,11,5,16],[],[2549,9,24,2500,3,7],[2505,26,7,2500,2,535],[2505,6,7,2500,1,42],[2500,17,7,0,24],[2519,22,3,504],[2505,26,535,2],[2505,15,814,1,705],[2505,504,781,678],[2505,2,3,2545,26,9],[2555,10,19,2531,1,3],[2505,5,3,2573,0,21],[2505,1,30,10,2],[2505,0,2,25,34],[2505,0,1,18,15]]),
([w1,w2,w8,w0,w13,w4,w3,w5],[[2504,505],[],[2556,3,16,19,11],[2504,500,503],[2500,2,11,2504,4,31],[2500,1,11,2504,6,33],[2504,0,11,5,16],[],[2524,49,505],[],[2500,4,7,2,503],[2500,6,7,1,503],[2500,17,7,0,514],[2521,503,506,5000],[2500,503,501],[2500,26,554,2,503],[2500,15,815,1,522],[2500,514,0],[],[2500,2,3,2517,4,29],[2540,10,19,2527,1,3],[2500,5,3,2521,0,36],[2500,23,535,2,503],[2500,10,526,1,528],[2500,43,516,0,515],[2500,1,4,10,2],[2500,0,2,25,23],[2500,0,1,18,15]]),
([w1,w2,w8,w0,w4,w6,w3,w5],[[2514,505],[],[2619,3,16,2514,19,11],[2500,2,11,2514,28,31],[2514,500,503],[2500,1,11,2514,6,33],[2514,0,11,5,16],[],[2611,9,505,503],[2500,28,535],[],[2500,6,692,1,503],[2500,17,786,0,514],[2536,22,5000,3,503],[2500,503,502],[2500,503,502,504],[2500,15,692,1,621],[2500,514,0],[2500,2,3,2545,9],[2536,5000,21,503],[2540,10,19,2527,1,3],[2500,5,3,514,0],[],[2500,1,30,10,2],[2500,0,2,25,34],[2500,6,526,1,528],[2500,17,516,0,515],[2500,0,1,18,15]]),
([w1,w2,w0,w6,w7,w3,w5],[[529,8,11],[22,13,530,9],[26,27,507,4],[2,16,530,28],[576,1,6,13],[578,0,5,32],[529,8,530,29],[],[529,28,530],[576,6,1,8],[578,17,866,0,20],[5000,506,530,9],[],[576,10,530,22],[578,5,530,40],[507,505,2,4],[576,6,507,26],[578,17,507,47],[576,30,530,2],[578,5,530,34],[578,0,18,15]]),
([w1,w2,w8,w0,w4,w3,w36,w5],[[2504,505],[],[2523,3,16,2504,19,11],[2500,2,11,2504,4,31],[2500,1,11,2504,38,33],[2504,500,31,526],[2504,0,11,5,16],[],[2524,9,42,3,503],[2500,4,42,2,503],[2500,38,42],[],[2500,17,785,0,42],[2521,22,545,3,503],[2500,26,623,2,503],[2500,64,526],[2500,526],[2500,514,0],[2500,2,3,2545,4,9],[2540,38,19,2527,1,3],[2585,675,528],[2500,5,3,2521,0,21],[2500,1,4,38,2],[2500,535,4,528],[2500,0,2,25,23],[],[2500,0,1,18,528],[2500,17,516,0,515]]),
([w18,w1,w2,w0,w4,w7,w3,w5],[[],[2557,14,529,2517,7],[2539,22,501],[2515,26,502,4,507],[],[2515,1,699,6,640],[2515,0,596,17,637],[2557,14,628,2517,7,16],[2539,22,16,9,501],[2515,26,16,4,507],[2515,501],[2515,1,16,6,33],[2515,0,565,5,16],[2575,9,8,2539,29,14],[2539,4,14,2522,8],[2517,24,501],[2608,6,7,2545,1,14],[2515,17,14,2557,0,37],[2539,501,29],[],[2519,10,9,1,22],[2515,5,9,2539,0,40],[],[2515,1,4,10,26],[2515,0,4,25,47],[2515,501,567],[2515,5,565,0,501],[2515,0,1,18,15]]),
([w18,w1,w2,w0,w4,w3,w5],[[],[500,7],[500,502],[568,2,500,5000,4],[567,1,500,508],[565,0,500,509],[500,16],[500,501,9],[568,2,500,4],[567,1,500,33],[565,0,500,16],[5000,9,8,501,3],[568,4,2,8],[567,6,537,1],[565,17,539,0],[568,2,501,9],[567,10,501,3],[565,5,501,36],[567,1,626,10,2],[565,0,539,25],[565,0,539,18]]),
([w1,w2,w0,w65,w4,w3,w5],[[544,14,504],[501,3],[],[504,11],[616,1,504],[598,0,504],[544,24,501],[],[544,14,503,20],[616,6,503,14],[598,17,865,0,37],[],[501,3],[616,10,501],[598,5,501],[501,502],[616,501,510],[598,501,512],[616,1,608,10,2],[598,0,588,25,23],[598,0,18,15]]),
([w1,w25,w2,w0,w4,w7,w3,w5],[[2510,529,11],[2510,529,24],[2567,22,13,2518,9,12],[2511,26,11,2503,4,12],[2517,16,501],[2564,1,12,6,13],[2503,0,12,2543,5,32],[],[2510,9,529,502],[2503,4,502,529,507],[],[2503,6,699,1,640],[2503,5,596,0,637],[2510,9,24,2518,29,501],[2503,4,24,529,507],[2503,529,501],[2503,6,24,1,42],[2503,17,683,0,24],[2511,501,29],[],[2518,10,9,1,22],[2503,5,9,2518,0,40],[],[2503,1,4,10,26],[2503,0,4,25,47],[2503,501,632],[2503,5,683,0,501],[2503,0,1,18,15]]),
([w1,w2,w0,w4,w41,w3,w5],[[562,8,504],[504,13],[535,2,504],[],[617,1,504],[599,0,504],[562,8,503,7],[535,4,507,2],[],[617,6,503,8],[599,17,724,0,24],[535,2,507,4],[504,506,5000],[617,10,1,3],[599,5,0,21],[],[617,1,627,10,2],[599,0,507,23],[617,504,510],[599,504,512],[599,0,18,15]]),
([w1,w2,w30,w8,w0,w4,w3],[[665,504,31],[516,5],[],[504,16],[504,11],[575,1,504],[516,0],[],[665,24,514,7],[665,7,514,5000,2],[575,6,514,42],[],[516,0],[516,25],[516,18],[504,5000,22],[504,5000,26],[575,15,504],[727,2,4,9],[575,10,1,3],[575,1,649,10,2]]),
([w1,w2,w8,w0,w4,w7,w3,w5],[[2517,31],[],[2517,22,16,9,11],[2545,26,11,4,31],[2517,500,16,504,11],[2644,1,11,2519,6,33],[2517,0,11,5,16],[],[2517,9,24,29,7],[2517,4,7,2545,5000],[2517,505,24,503,7],[2517,6,7,2545,1,42],[2517,17,7,0,24],[2517,22,506,9,501],[2545,26,502,4,507],[2517,5000,504,501],[2519,15,819,1,640],[2517,783,596,0,637],[2519,5000,29],[],[2519,10,9,1,22],[2517,5,9,0,40],[],[2519,1,4,10,26],[2517,0,4,2545,25,47],[2519,5000,526,1,528],[2517,5,516,0,515],[2517,0,1,18,15]]),
([w1,w2,w8,w0,w4,w3,w23,w5],[[2551,537,31],[],[2523,3,16,2531,21,11],[2531,2,11,4,31],[2531,1,11,6,33],[2531,500,16,528],[2531,0,11,5,16],[],[2521,21,24,3,7],[2531,4,7,2527,2,5000],[2531,6,7,2527,1,42],[2527,505,24,528],[2527,17,7,0,24],[2521,22,506,3,501],[2531,26,662,2],[2531,15,526,1],[2531,528],[2531,782,564,0,638],[2531,2,3,2517,4,22],[2669,53,54],[],[2531,5,3,2521,0,21],[2531,1,4,15,2],[2531,535,30,528],[2531,0,2,25,23],[],[2531,0,1,18,15],[2531,5,516,0,515]]),
([w1,w2,w8,w0,w4,w3,w5,w43],[[2558,514],[],[2573,36,16,2556,21,11],[2573,2,11,2556,4,31],[2521,1,11,2558,6,33],[2558,0,11,17,16],[2558,500,515],[],[2521,21,24,36,7],[2558,4,7,514,5000,2],[2521,6,7,1,42],[2521,17,7,0,24],[2521,505,515],[2521,40,506,21,501],[5000,26,622,2521,2],[2521,15,817,1,709],[2521,516,0],[2521,515],[5000,2,21,2517,4,40],[2521,10,45,1,21],[2521,55,21],[],[2628,1,4,2558,10,2],[2521,0,2,2558,52,23],[515,535,2],[2521,0,1,515],[2521,526,10,515]]),
([w1,w2,w8,w0,w4,w3,w32,w5],[[2551,537,31],[],[2523,3,16,2505,19,11],[2505,2,11,23,31],[2505,15,11,10,33],[2505,500,11,528],[2505,0,11,5,16],[],[2563,9,24,2500,3,7],[2505,23,7,2500,2,627],[2505,10,7,2500,38,42],[2505,505,7,2500,528],[2500,17,7,0,24],[2519,22,545,3,608],[2505,26,502,2,627],[2505,15,526,10],[2505,627,528],[2505,649,784,771],[2505,2,3,2545,26,9],[2555,10,19,2531,15,3],[2555,627,528],[2505,5,3,2558,0,21],[2505,61,58],[],[2505,0,2,25,23],[],[2505,0,10,18,15],[2505,0,516,25,515]]),
([w1,w2,w8,w0,w4,w3,w5,w55],[[2558,514],[],[2573,3,16,2505,19,11],[2505,34,11,23,31],[2505,1,11,6,33],[2505,46,11,25,16],[2505,500,11,515],[],[2558,9,24,2500,3,7],[2505,23,7,2500,34,5000],[2505,6,7,2500,1,42],[2500,43,7,25,24],[2500,505,7,515],[2536,22,730,3,588],[2505,47,502,23,507],[2505,15,820,1,711],[2505,516,25],[2505,515],[2505,23,3,2545,47,9],[2555,10,19,2531,1,3],[2505,25,3,2558,52,21],[2505,5000,3,515],[2505,1,30,10,23],[2505,25,23],[],[2505,25,1,515],[2505,526,1,515]]),
([w1,w2,w8,w0,w4,w3,w5,w17],[[2504,514],[],[2523,3,16,2505,19,11],[2505,2,11,4,31],[2505,15,11,528],[2505,516,18],[2505,500,11,515],[],[2524,9,24,3,7],[2505,4,7,2500,2,5000],[2505,15,7,2500,528],[2500,516,18],[2500,505,7,515],[2521,22,545,3],[2505,26,624,2],[2505,15,526,528],[2505,516,18],[2505,515],[2505,2,3,4,9],[2555,526,15],[2505,18,3,2521,515],[2504,5000,19,2531,515],[2505,526,15],[2505,18,2,515],[2505,535,4,515],[2505,18,15]]),
([w10,w1,w2,w15,w0,w4,w3,w5],[[],[2509,506],[],[],[2509,2,506,4],[2509,1,574,6],[2509,0,563,17],[2523,500,16],[2523,500,16],[2556,41,39],[2615,2,16,2556,4,13],[2523,1,16,6,13],[2523,0,13,5,16],[],[2509,22,506,3],[2523,4,7,2509,2,5000],[2509,6,7,1,545],[2509,17,7,0,539],[2509,22,506,3],[2523,23,536,2509,2],[2509,10,517,1,527],[2509,43,520,0,543],[2509,2,3,2567,4,22],[2509,10,45,1,3],[2509,5,3,0,36],[2661,1,4,10,2],[2509,0,2,2592,25,23],[2509,0,1,18,15]]),
([w1,w2,w15,w0,w4,w3,w5],[[511,500,13,503,7],[500,13,503,516],[506,3,19,11],[500,11,4,13],[574,1,6,13],[563,0,5,16],[],[511,506,22,503,7],[511,7,503,5000,2],[574,6,503,5000,1],[563,17,570,0,5000],[506,22,503,521],[727,23,502,2],[574,10,503,508],[563,43,503,509],[506,3,4,22],[574,10,1,3],[563,5,0,36],[574,1,649,10,2],[563,0,25,23],[563,0,18,15]]),
([w10,w1,w2,w0,w4,w3,w22,w5],[[],[2502,14,506,7],[],[2502,2,506,5000,4],[2502,517],[],[2502,0,749,17,859],[2513,14,13,2523,7,16],[2553,41,39],[2513,2,16,4,13],[2542,517,6],[2542,517],[2513,0,13,5,16],[2502,22,8,2509,3,14],[2530,4,14,2507,2,8],[2530,6,7,2502,527],[2530,511,24,2502,527],[2513,17,14,0,37],[2502,2,3,4,22],[2502,517,6],[2502,517],[2502,5,3,0,36],[2502,6,4,527],[2502,536,30,527],[2502,0,2,25,23],[],[2502,0,6,18,527],[2502,0,520,17,543]]),
([w10,w1,w2,w0,w11,w4,w3,w5],[[],[2535,14,544,2556,7],[],[],[2535,2,584,2539,4,5000],[2553,1,690,6,606],[2553,0,680,17,541],[2562,14,39,2556,7,504],[],[],[2562,2,500,39],[2553,1,39,6,504],[2553,0,680,5,39],[2535,506,41],[2556,511,8,501],[2539,4,14,2522,2,8],[2571,6,7,2535,1,14],[2553,17,14,2535,0,37],[],[2535,2,41,2539,4,501],[2553,10,690,1,41],[2553,5,41,0,501],[2539,2,536,4,501],[2553,50,517,1,527],[2553,46,520,0,543],[2571,1,4,2535,10,2],[2553,0,2,2641,25,23],[2553,0,1,18,15]]),
([w10,w1,w2,w0,w13,w4,w3,w5],[[],[2509,14,505,7,503],[],[],[2509,2,554,2539,4,5000],[2509,1,808,6,522],[2509,0,735,17,703],[2559,14,13,2556,7,16],[2571,41,39],[2571,500,13,501],[2559,2,16,2539,4,13],[2660,1,16,2509,6,13],[2571,0,13,5,16],[2509,645,20],[],[2539,4,14,2509,2,20],[2509,6,7,1,14],[2509,17,14,0,37],[],[2509,2,3,2539,4,501],[2509,10,45,1,3],[2509,5,3,0,36],[2539,23,568,2,501],[2509,10,631,1,559],[2509,43,589,0,660],[2661,1,4,10,2],[2509,0,2,2592,25,23],[2509,0,1,18,15]]),
([w10,w1,w2,w0,w4,w3,w20,w5],[[],[2502,14,646,2509,7],[],[2502,2,664,4,5000],[2502,10,517,6],[],[2502,0,746,17,635],[2513,14,13,2523,7,33],[2553,41,504],[2513,2,33,4,13],[2542,51,33],[],[2513,0,13,5,33],[2502,22,8,2509,3,14],[2523,4,14,2507,2,8],[2618,6,7,38,14],[2604,511,20,2502,527],[2513,17,14,0,37],[2502,2,3,4,22],[2502,10,45,6,3],[2502,517,527],[2502,5,3,0,36],[2502,6,4,10,2],[2502,536,30,527],[2502,0,2,25,23],[],[2502,0,6,18,527],[2502,0,520,5,543]]),
([w10,w1,w2,w0,w4,w3,w23,w5],[[],[2502,14,647,2509,7],[],[2502,2,662,4,5000],[2502,1,631,6],[],[2502,0,734,17,638],[2513,14,13,2523,7,16],[2553,41,39],[2513,2,16,4,13],[2542,1,16,6,13],[2542,631,559],[2513,0,13,5,16],[2502,22,8,2509,3,14],[2530,4,14,2507,2,8],[2530,6,7,2502,1,14],[2593,645,24,559],[2513,17,14,0,37],[2502,2,3,4,22],[2502,53,69],[],[2502,5,3,0,36],[2502,1,4,15,2],[2502,568,30,559],[2502,0,2,25,23],[],[2502,0,1,18,15],[2502,5,589,0,660]]),
([w10,w1,w39,w2,w0,w4,w3,w5],[[],[2530,536],[2530,14,511,7],[],[2530,23,536,4],[2530,1,801,6,706],[2530,0,745,17,702],[2530,536,504,5000],[2523,14,13,7,16],[2539,41,39],[2539,26,16,4,13],[2530,1,16,2523,6,13],[2523,0,13,5,16],[],[2530,3,536,501],[],[2530,1,517,38,527],[2530,0,520,25,543],[2556,22,24,3,14],[2567,28,44],[2530,6,7,2523,1,14],[2523,17,14,0,37],[2530,23,3,4,22],[2530,10,45,1,3],[2530,5,3,0,36],[2530,1,4,10,23],[2530,0,4,25,23],[2530,0,1,18,15]]),
([w10,w1,w2,w0,w4,w6,w3,w5],[[],[2507,8,505,2509,5000,503],[],[2507,2,502,507],[2507,506,507],[2507,1,802,6,621],[2507,0,748,17,534],[2507,8,13,2619,5000,16],[2522,41,39],[2507,2,16,28,13],[2507,500,504,13],[2507,1,16,6,13],[2507,0,13,5,16],[2509,22,8,3,20],[2567,28,44],[],[2604,6,20,2509,1,8],[2509,17,8,0,20],[2509,2,3,2567,22],[2509,506,5000,501,3],[2509,10,45,1,3],[2509,5,3,0,36],[],[2507,1,30,10,2],[2507,0,2,25,34],[2507,6,517,1,527],[2507,17,520,0,543],[2507,0,1,18,15]]),
([w10,w1,w2,w0,w4,w3,w36,w5],[[],[2502,14,505,2509,545,503,5000],[],[2502,2,623,4,5000],[2502,1,517,527],[2502,506,527],[2502,0,747,17,636],[2513,14,13,2523,42,16],[2535,41,39],[2513,2,16,4,13],[2542,1,16,38,13],[2513,500,39,527],[2513,0,13,5,16],[2502,22,8,2509,3,14],[2523,4,14,2509,2,8],[2618,38,42],[],[2513,17,14,0,37],[2502,2,3,4,22],[2502,38,45,1,3],[2502,506,527],[2502,5,3,0,36],[2502,1,4,38,2],[2502,536,4,527],[2502,0,2,25,23],[],[2502,0,1,18,527],[2502,17,520,0,543]]),
([w10,w1,w2,w0,w4,w3,w32,w5],[[],[2502,14,585,2509,7,649],[],[2502,2,502,545,626],[2502,10,631,559],[2502,506,559],[2502,0,736,17,639],[2513,14,13,2523,7,16],[2535,41,39],[2513,2,16,23,13],[2542,15,16,10,13],[2513,500,16,559],[2513,0,13,5,16],[2502,22,8,2509,3,14],[2530,23,14,2507,2,8],[2530,10,7,2502,38,14],[2530,645,7,559],[2513,17,14,0,37],[2502,2,3,26,22],[2502,10,45,15,3],[2502,506,45,559],[2502,5,3,0,36],[2502,61,58],[],[2502,0,2,25,23],[],[2502,0,10,18,15],[2502,0,589,25,660]]),
([w10,w1,w2,w0,w4,w3,w5,w17],[[],[2502,14,668,2509,7],[],[2502,2,624,4,5000],[2502,15,517,527],[2502,18,520,543],[2502,506,543],[2513,14,13,2523,7,16],[2553,41,39],[2513,2,16,4,13],[2542,15,16,527],[2513,520,18],[2513,500,543],[2502,22,8,2509,3,14],[2530,4,14,2507,2,8],[2530,15,7,2502,527],[2513,520,18],[2509,511,7,543],[2502,2,3,4,22],[2502,517,15],[2502,18,3,543],[2502,506,543],[2502,517,15],[2502,18,2,543],[2502,536,4,543],[2502,18,15]]),
([w19,w1,w2,w0,w11,w4,w3,w5],[[],[2501,14,560,5000],[2501,19,560,501],[],[],[2501,1,542,10,553],[2501,0,547,25,541],[2562,14,27,2505,7,11],[2562,41,500],[],[2546,48,35],[2541,1,11,2505,6,27],[2501,0,11,2505,5,35],[2511,9,8,19,14],[2511,519,8,504],[2501,26,14,2511,2,8],[2546,6,7,2529,1,14],[2501,17,14,2529,0,37],[],[2501,2,19,26,9],[2501,10,19,1,21],[2501,5,19,0,21],[2501,2,560,26],[2501,50,821,1,705],[2501,46,773,0,538],[2501,1,30,10,2],[2501,0,2,25,34],[2501,0,1,18,15]]),
([w1,w28,w2,w0,w11,w4,w3,w5],[[2504,544,504],[2504,8,12,504],[2556,41,39],[],[2511,2,11,2504,4,12],[2504,1,12,6,27],[2504,0,12,5,32],[],[2524,9,544,501],[],[2504,2,560,2511,28,5000],[2504,6,542,1,553],[2504,17,547,0,541],[2524,9,8,19,20],[2504,544,20],[2504,4,544,8],[2504,6,20,1,8],[2504,17,8,0,20],[],[2511,2,19,4,9],[2504,10,19,2518,1,21],[2504,5,19,2518,0,21],[2511,2,4,501],[2504,50,823,1,501],[2504,46,775,0,501],[2610,1,4,2605,10,2],[2504,0,2,2605,25,23],[2504,0,1,18,15]]),
([w1,w39,w2,w0,w11,w4,w3,w5],[[2501,560,504],[2504,14,12,7,11],[2539,41,39],[],[2501,26,11,2508,4,12],[2541,1,12,2505,6,27],[2501,0,12,2505,5,32],[],[2501,19,560,501],[2501,560,501],[],[2501,1,542,38,553],[2501,0,547,25,541],[2524,9,24,19,14],[2504,544,14],[2511,28,44],[2508,6,7,2529,1,14],[2501,17,14,2529,0,37],[],[2501,23,19,4,9],[2501,10,19,1,21],[2501,5,19,0,21],[2501,560,4],[2501,50,822,1,706],[2501,46,774,0,702],[2501,1,4,10,23],[2501,0,4,25,23],[2501,0,1,18,15]]),
([w1,w2,w0,w11,w4,w6,w3,w5],[[2537,8,12,2514,551,11],[2522,41,39],[],[2511,2,11,2514,28,12],[2514,500,27,504,12],[2598,1,12,2514,6,27],[2511,0,12,2514,5,32],[2511,9,8,19,20],[2511,505,8,503,20],[2511,28,44],[],[2514,6,20,2548,1,8],[2511,17,8,0,20],[],[2511,2,19,550,9],[2511,506,21,501,19],[2578,10,19,2511,1,21],[2511,5,19,0,21],[2511,2,502,28,507],[2511,501,507],[2578,50,825,1,621],[2511,46,777,0,534],[],[2511,1,30,2548,10,2],[2511,0,2,25,34],[2578,6,542,1,553],[2511,17,547,0,541],[2511,0,1,18,15]]),
([w1,w2,w0,w11,w4,w3,w36,w5],[[2504,14,12,42,11],[2535,41,39],[],[2529,2,11,4,12],[2529,1,12,38,27],[2529,500,12,553],[2529,0,12,5,32],[2524,9,8,19,14],[2504,505,8,503,14],[2529,4,14,2548,2,8],[2504,38,42],[],[2504,17,14,0,37],[],[2529,2,19,2518,4,9],[2504,38,19,2529,1,21],[2585,506,9,553],[2529,5,19,2518,0,21],[2529,2,623,4,675],[2529,50,542,1],[2529,675,508],[2529,46,776,0,636],[2529,1,4,38,2],[2529,560,4,553],[2529,0,2,25,23],[],[2529,0,1,18,553],[2529,17,547,0,541]]),
([w1,w2,w0,w11,w4,w3,w32,w5],[[2562,14,12,2505,7,11],[2535,41,39],[],[2501,2,11,2508,23,12],[2541,15,12,2505,10,27],[2541,500,11,606],[2501,0,12,2505,5,32],[2535,9,8,2501,19,14],[2605,585,8,608],[2501,23,14,2548,2,8],[2508,10,7,2529,38,14],[2508,666,7,2529,606],[2501,17,14,2529,0,37],[],[2501,2,19,26,9],[2501,10,19,15,21],[2501,506,19,606],[2501,5,19,0,21],[2501,2,502,23,722],[2501,50,832,10],[2501,722,606],[2501,46,765,0,639],[2501,61,58],[],[2501,0,2,25,23],[],[2501,0,10,18,15],[2501,0,763,25,849]]),
([w1,w2,w0,w11,w4,w3,w5,w17],[[2504,14,12,7,11],[2553,41,39],[],[2501,2,11,2508,4,12],[2541,15,12,2505,553],[2501,547,18],[2508,500,12,2505,541],[2524,9,8,19,14],[2504,668,8,14],[2501,4,14,2,8],[2508,15,7,2529,553],[2501,547,18],[2504,544,7,541],[],[2501,2,19,4,9],[2501,542,15],[2501,18,19,541],[2501,506,19,541],[2501,2,624,4,5000],[2501,542,15],[2501,547,18],[2501,541],[2501,542,15],[2501,18,2,541],[2501,560,4,541],[2501,18,15]]),
([w1,w2,w29,w0,w4,w3,w5],[[519,500,31,503,5000],[500,27,503,516],[500,16,19,11],[502,28],[612,1,513,6],[572,0,5,16],[],[519,5000,9,503,3],[502,2],[612,6,513,1],[572,17,587,0,5000],[5000,21,506,503,501,3],[502,2],[612,6,513,1],[572,17,503,509],[502,26],[612,10,513,1],[572,5,0,21],[612,1,502,2],[572,0,502,34],[572,0,513,15]]),
([w1,w2,w0,w14,w3,w5],[[505,24],[506,22,9,12],[2,27,4,12],[557,1,6,13],[555,0,514,5],[505,20],[505,8],[557,6,505,8],[555,17,505,24],[506,21,4,9],[557,10,1,21],[555,5,514,0],[557,6,1,2],[555,5,514,0],[555,0,514,18]]),
([w1,w2,w50,w0,w4,w3,w5],[[505,7],[],[504,506,22],[504,11],[614,1,504],[590,0,504],[505,7],[505,7],[505,8],[614,6,505,8],[590,17,505,24],[504,506,22],[504,502],[614,15,504],[590,46,504],[506,19,4,9],[614,10,1,21],[590,5,514,0],[614,1,870,10,2],[590,0,514,25],[590,0,514,18]]),
([w19,w1,w2,w0,w4,w3,w5,w42],[[],[2516,14,663,5000],[2516,3,663,5000,9],[],[2516,1,804,10,712],[2516,5,532,25],[],[2513,14,35,2505,7,16],[2513,3,16,2505,19,35],[2505,48,35],[2617,1,16,6,33],[2505,59,63],[],[2533,9,8,2512,3,14],[2516,26,14,2512,2,8],[2525,6,7,2516,1,14],[2515,17,14,2516,5,37],[2512,519,14,538],[2516,2,3,26,9],[2516,10,19,1,3],[2516,5,3,17,21],[2516,728,538],[2516,1,30,10,2],[2516,5,2,25,34],[2516,532,538],[2516,5,1,18,15],[2516,556,1,538]]),
([w19,w1,w61,w2,w0,w4,w3,w5],[[],[2533,583,519],[2533,8,583,519,5000],[2533,21,583,501,9],[],[2533,1,803,10,851],[2533,0,750,25,847],[2533,519,504,11],[2549,8,27,24,11],[2575,22,16,9,11],[2611,48,35],[2533,1,11,2549,6,27],[2549,0,11,5,16],[],[],[2533,2,583,519],[2533,6,556,1,708],[2533,5,532,0,538],[2511,49,20],[2511,26,24,2,8],[2533,6,24,2549,1,8],[2549,17,8,0,24],[2533,2,21,26,9],[2533,10,9,1,21],[2533,5,9,0,21],[2533,1,30,10,2],[2533,0,2,25,34],[2533,0,1,18,15]]),
([w19,w1,w2,w0,w13,w4,w3,w5],[[],[2501,14,643,503,5000],[2501,3,643,501],[2501,643,501],[],[2501,1,806,10,522],[2501,0,751,25,703],[2559,14,27,2500,7,11],[2559,3,16,19,11],[2559,500,648],[2546,48,35],[2541,1,11,2512,6,27],[2501,0,11,2512,5,16],[2511,49,20],[],[2501,26,14,2500,2,20],[2546,6,7,2500,1,14],[2501,17,14,2500,0,37],[],[2501,2,3,26,29],[2501,10,19,1,3],[2501,5,3,0,36],[2501,643,2],[2501,10,556,1,708],[2501,43,532,0,538],[2501,1,30,10,2],[2501,0,2,25,34],[2501,0,1,18,15]]),
([w19,w1,w2,w0,w4,w3,w5,w178],[[],[2516,37,644,587,5000],[2516,3,644,869,9],[],[2516,1,805,10,854],[2516,0,532,25],[2516,644,538],[2513,37,27,2500,24,11],[2513,3,16,2529,19,11],[2529,48,35],[2617,1,11,6,27],[2529,0,11,5,16],[2529,500,27,538],[2533,9,24,2500,3,37],[2516,26,37,2500,2,20],[2525,6,24,2516,1,37],[2500,70,37],[],[2516,2,3,26,9],[2516,10,19,1,3],[2516,5,3,0,21],[2516,587,538],[2516,1,30,10,2],[2516,0,2,25,34],[2516,644,2],[2516,0,1,18,15],[2516,556,6,538]]),
([w19,w1,w2,w0,w4,w3,w5,w43],[[],[2501,14,622,5000],[2501,21,622,501],[],[2501,1,807,10,709],[2501,0,532,538],[2501,622,538],[2572,14,27,2573,7,11],[2572,36,16,2501,21,11],[2546,48,35],[2541,1,11,2516,6,27],[2501,0,11,2516,17,16],[2696,500,538],[2533,21,8,2501,36,14],[2501,26,14,2544,2,8],[2546,6,7,2516,1,14],[2501,17,14,2516,0,37],[2544,519,8,538],[2501,2,21,26,40],[2501,10,45,1,21],[2501,55,21],[],[2501,1,30,10,2],[2501,0,2,52,34],[2501,622,26],[2501,0,1,538],[2501,556,10,538]]),
([w38,w1,w2,w0,w13,w4,w3,w5],[[],[2504,14,505,7,503],[2571,3,501],[],[2559,2,554,2504,4,5000],[2504,1,533,6,522],[2504,0,521,5,518],[2504,14,13,7,503],[2571,3,13,19,39],[2504,501],[2559,2,648,2504,4,13],[2504,1,39,6,13],[2504,0,13,5,39],[2524,49,20],[],[2504,4,14,2514,2,20],[2504,6,7,1,14],[2504,17,14,0,37],[],[2514,2,3,2539,4,29],[2504,10,19,2571,1,3],[2504,5,3,2571,0,36],[2514,23,2,501],[2504,10,605,1,501],[2504,43,579,0,501],[2681,1,4,2559,10,2],[2504,0,2,2559,25,23],[2504,0,1,18,15]]),
([w38,w1,w2,w0,w4,w3,w5],[[],[511,14,500,7],[500,505],[500,5000,4],[605,1,500,508],[579,0,500,509],[511,14,500,7],[500,39],[500,13],[605,1,500,13],[579,0,500,39],[511,8,501,3],[511,14,2,8],[605,6,537,1],[579,17,570,0,37],[5000,2,3,501,22],[605,10,501,3],[579,5,501,36],[605,1,537,10],[579,0,539,25],[579,0,539,18]]),
([w1,w2,w0,w13,w4,w21,w3,w5],[[2504,14,12,7,31],[2539,3,13,19,12],[2504,500,13,504,12],[2546,48,35],[],[2508,1,12,2504,6,13],[2508,0,12,2504,5,32],[2524,49,20],[],[2508,4,14,2514,28,20],[2504,505,14,503,7],[2508,6,7,2504,1,14],[2504,17,14,0,37],[],[2508,23,3,4,29],[2508,506,3,501,19],[2508,10,19,1,3],[2508,5,3,0,36],[2508,23,502,4,507],[2508,5000,501,504],[2508,10,838,1,710],[2508,43,769,0,661],[],[2508,1,4,10,23],[2508,0,4,25,23],[2508,1,533,6,522],[2508,0,521,5,518],[2508,0,1,18,15]]),
([w1,w2,w0,w13,w4,w3,w20,w5],[[2504,14,13,7,33],[2509,3,13,2504,19,27],[2504,500,13,504,27],[2512,2,27,2504,4,13],[2504,51,33],[],[2504,0,13,5,33],[2524,49,20],[],[2512,4,14,2,20],[2512,6,7,38,14],[2512,505,20,522],[2512,17,14,0,37],[],[2512,2,3,2656,4,29],[2504,10,19,2512,6,3],[2509,506,45,522],[2512,5,3,2509,0,36],[2512,23,664,2,5000],[2512,10,533,6],[2512,522],[2512,43,768,0,635],[2512,6,4,10,2],[2512,554,30,522],[2512,0,2,25,23],[],[2512,0,6,18,522],[2512,0,521,5,518]]),
([w1,w2,w0,w13,w4,w3,w5,w42],[[2504,14,32,7,16],[2509,3,16,2504,19,32],[2504,500,39,504],[2512,2,16,2504,4,32],[2528,1,32,2512,6,33],[2504,59,32],[],[2524,49,20],[],[2528,4,14,2,20],[2528,6,7,1,14],[2528,17,14,5,37],[2528,505,14,518],[],[2512,2,3,2591,4,29],[2629,10,19,2512,1,3],[2528,5,3,2596,17,36],[2596,506,3,518],[2528,23,663,2,5000],[2528,10,837,1,712],[2528,43,521,5],[2528,518],[2528,1,4,10,2],[2528,5,2,25,23],[2528,554,2,518],[2528,5,1,18,15],[2528,533,1,518]]),
([w1,w2,w0,w13,w4,w6,w3,w5],[[2537,20,12,2500,503],[2509,3,13,2511,19,12],[2514,13,503],[2500,2,11,2514,28,12],[2514,27,503],[2500,1,12,2512,6,13],[2511,0,12,2528,5,32],[2509,49,20],[],[2500,28,44],[],[2500,6,20,1,503],[2500,17,687,0,20],[],[2500,2,3,2511,550,29],[2509,506,56,501],[2540,10,19,2527,1,3],[2500,5,3,2509,0,36],[2500,28,502,507],[2500,503,502,501],[2500,10,839,1,621],[2500,43,687,0,534],[],[2500,1,30,10,2],[2500,0,2,25,34],[2500,6,533,1,522],[2500,17,521,0,518],[2500,0,1,18,15]]),
([w1,w2,w0,w13,w4,w3,w36,w5],[[2504,14,12,503],[2509,3,13,2504,19,12],[2504,537,13,503],[2500,2,11,2504,4,12],[2500,1,12,2512,38,13],[2504,12,522],[2504,0,12,5,32],[2524,49,505],[],[2500,4,14,2,503],[2500,38,74],[],[2500,17,14,0,37],[],[2500,2,3,2518,4,29],[2540,38,19,2527,1,3],[2521,506,49,533],[2500,5,3,2521,0,36],[2500,23,623,2,503],[2500,38,533],[2500,533],[2500,43,770,0,636],[2500,1,4,38,2],[2500,554,4,522],[2500,0,2,25,23],[],[2500,0,1,18,522],[2500,17,521,0,518]]),
([w1,w126,w2,w0,w4,w21,w3,w5],[[2510,562,502],[2510,14,12,2504,504],[2557,3,13,19,12],[2514,48,35],[],[2564,1,12,2504,6,13],[2503,0,12,2543,5,32],[],[2510,3,562,19],[2503,4,502,28,507],[],[2503,1,826,38,852],[2503,0,779,5,661],[2510,9,562,14],[2503,4,14,28,44],[2503,562,44],[2503,6,44,1,14],[2503,17,14,0,37],[2514,23,3,2503,4,9],[2557,5000,3,504],[2504,10,19,2580,1,3],[2503,5,3,2574,0,21],[],[2503,1,4,10,23],[2503,0,4,25,23],[2503,1,827,6,504],[2503,0,780,5,504],[2503,0,1,18,15]]),
([w1,w2,w0,w13,w4,w3,w32,w5],[[2561,14,12,2500,7,11],[2509,3,13,2501,19,12],[2559,537,13,608],[2501,2,11,2508,23,12],[2541,15,12,2512,10,13],[2541,670,522],[2501,0,12,2528,5,32],[2509,49,20],[],[2501,23,14,2500,2,20],[2508,10,7,2500,38,14],[2508,505,7,2500,522],[2501,17,14,2500,0,37],[],[2501,2,3,26,29],[2501,10,19,15,3],[2501,506,19,522],[2501,5,3,0,36],[2501,23,502,2,670],[2501,10,533,15],[2501,670,522],[2501,43,767,0,639],[2501,61,58],[],[2501,0,2,25,23],[],[2501,0,10,18,15],[2501,0,521,25,518]]),
([w1,w2,w0,w13,w4,w3,w5,w55],[[2704,14,12,2500,7,11],[2592,3,13,2501,19,12],[2559,539,13,588],[2501,34,11,2508,23,12],[2541,1,12,2512,6,13],[2501,46,12,2528,25,32],[2501,588,518],[2592,49,20],[],[2501,23,14,2500,34,20],[2508,6,7,2500,1,14],[2501,43,14,2500,25,37],[2501,505,14,2500,518],[],[2501,23,3,47,29],[2501,10,19,1,3],[2501,25,3,52,36],[2501,506,3,518],[2501,23,502,34,507],[2501,10,840,1,711],[2501,43,521,25],[2501,588,509],[2501,1,30,10,23],[2501,25,23],[],[2501,25,1,518],[2501,533,1,518]]),
([w1,w2,w0,w13,w4,w3,w5,w17],[[2504,14,12,7,11],[2509,3,13,2501,19,12],[2504,539,13,12],[2501,2,11,2508,4,12],[2541,15,12,2512,522],[2501,521,18],[2508,12,2528,518],[2524,49,20],[],[2501,4,14,2500,2,20],[2508,15,7,2500,522],[2501,521,18],[2500,505,7,518],[],[2501,2,3,4,29],[2501,533,15],[2501,18,3,518],[2501,506,19,518],[2501,23,624,2,5000],[2501,533,15],[2501,521,18],[2501,518],[2501,533,15],[2501,18,2,518],[2501,554,4,518],[2501,18,15]]),
([w1,w2,w0,w4,w6,w3,w20,w5],[[2520,8,13,2514,551,33],[2507,3,13,2514,19,27],[2512,2,27,2507,28,13],[2507,500,27,504,13],[2727,51,33],[],[2520,0,13,5,33],[2520,9,8,2512,3,20],[2512,28,44],[],[2512,6,20,38,8],[2512,505,20,524],[2512,17,8,0,20],[2512,2,3,513,9],[2509,545,21,5000,3],[2729,10,19,6,3],[2509,5000,45,524],[2512,5,3,2544,0,21],[],[2512,6,30,10,2],[2512,502,30,524],[2512,0,2,25,34],[2512,6,540,10],[2512,524],[2512,17,580,0,635],[],[2512,0,6,18,524],[2512,0,778,5,534]]),
([w34,w1,w2,w0,w4,w3,w5],[[],[500,7],[520],[500,5000,4],[618,1,500,508],[520,17],[500,7],[520,501,21],[500,13],[618,1,500,13],[520,17],[570,8,501,3],[570,14,2,8],[618,6,525],[520,0],[5000,2,3,501,22],[618,10,501,3],[520,0],[618,1,525],[520,46],[520,509]]),
([w76,w1,w2,w0,w4,w3,w5],[[],[500,7],[517],[500,5000,4],[517,6],[595,0,500,509],[500,16],[517,501,21],[500,39],[517,6],[595,0,500,16],[607,21,501,3],[719,4,2,8],[517,1],[595,17,525],[719,2,501,22],[517,1],[595,5,501,21],[517,15],[595,0,525],[595,0,517,15]]),
([w1,w2,w0,w4,w6,w3,w23,w5],[[2520,8,12,2527,5000,11],[2507,3,13,2511,21,12],[2527,2,11,2580,28,12],[2507,537,27,12],[2527,1,12,2512,6,13],[2507,16,524],[2580,0,12,2512,5,32],[2520,21,8,2527,3,20],[2527,28,44],[],[2527,6,20,1,8],[2527,505,20,524],[2527,17,8,0,20],[2527,2,3,2511,550,22],[2509,506,21,501,3],[2672,53,54],[],[2527,5,3,2544,0,21],[],[2527,1,30,15,2],[2527,502,30,524],[2527,0,2,25,34],[2527,6,540,1],[2527,524],[2527,17,564,0,638],[],[2527,0,1,18,15],[2527,5,759,0,534]]),
([w1,w2,w135,w0,w4,w3,w5],[[505,7],[],[504,5000,3],[502,4],[613,1,504],[594,0,504],[505,7],[505,14],[502,28],[613,6,505,14],[594,17,505,37],[504,506,3],[502,4],[613,1,504],[594,0,504],[502,4],[613,10,513,1],[594,5,514,0],[613,1,502,23],[594,0,502,23],[594,0,513,15]]),
([w9,w1,w2,w0,w4,w6,w3,w5],[[],[2507,8,505,2514,502],[2507,3,2514,19,5000],[2507,2,502,28,505],[],[2507,1,540,10,524],[2507,0,548,5,534],[2507,8,27,2514,503],[2507,3,2514,19,27],[2507,2,27,28,35],[2507,35],[2507,1,35,6,27],[2507,0,27,5,35],[2611,9,8,3,20],[2514,28,44],[],[2604,6,20,2548,1,8],[2514,17,8,0,20],[2514,2,3,2526,9],[2526,21,3],[2578,10,19,2507,1,3],[2514,5,3,2507,0,21],[],[2507,1,30,10,2],[2507,0,2,25,34],[2507,6,558,1,537],[2507,17,566,0,539],[2507,0,1,18,15]]),
([w9,w1,w2,w0,w4,w3,w5],[[],[519,14,500,502],[500,501,19],[531,2,500,505],[558,1,500,508],[566,0,500,509],[519,14,500],[500,27],[531,2,500,35],[558,1,500,27],[566,0,500,35],[519,8,3,14],[531,28,8],[558,6,537,1],[566,17,587,0,37],[531,2,26,9],[558,10,537,1],[566,5,539,0],[558,1,586,10,2],[566,0,539,25],[566,0,539,18]]),
([w1,w2,w0,w4,w6,w41,w3,w5],[[2510,8,12,2500,551,11],[2507,3,13,2514,19,12],[2500,2,11,2503,28,12],[2507,35],[],[2500,1,12,2507,6,13],[2503,0,12,2528,5,32],[2510,9,8,2500,3,20],[2500,28,44],[],[],[2500,6,20,1,8],[2500,17,8,0,20],[2500,2,3,2503,507],[2509,5000,21,507],[2509,5000,507],[2540,10,19,2527,1,3],[2500,5,3,2603,0,21],[],[],[2500,1,30,10,2],[2500,0,2,25,34],[],[2500,6,831,1,507],[2500,17,792,0,507],[2500,507,540],[2500,507,548],[2500,0,1,18,15]]),
([w1,w2,w0,w4,w6,w3,w36,w5],[[2510,8,12,2500,503],[2509,3,13,2548,19,12],[2500,2,11,2503,28,12],[2548,537,27,503],[2500,1,12,2512,38,13],[2547,12,524],[2503,0,12,2528,5,32],[2510,9,8,2500,3,503],[2500,28,623],[],[2500,38,65],[],[2500,17,8,0,65],[2500,2,3,2503,9],[2509,545,21,503],[2540,38,19,2527,1,3],[2509,5000,9,524],[2500,5,3,2544,0,21],[],[2500,1,30,38,2],[2500,502,524],[2500,0,2,25,34],[2500,540,1],[2500,540],[2500,17,793,0,636],[],[2500,0,1,18,524],[2500,17,548,0,534]]),
([w1,w2,w0,w4,w6,w3,w176,w5],[[2510,8,12,2500,503],[2507,3,13,2548,19,12],[2500,2,11,2503,28,12],[2507,537,27,507],[2500,1,12,2512,10,13],[2507,35,524],[2503,0,12,2528,5,32],[2510,9,8,2500,3,20],[2500,28,44],[],[2500,10,20,1,8],[],[2500,17,8,0,20],[2500,2,3,2503,507],[2509,545,21,507],[2540,10,19,2527,1,3],[2509,5000,62,524],[2500,5,3,2544,0,21],[],[2500,1,30,10,2],[],[2500,0,2,25,34],[2500,540],[],[2500,17,794,0,860],[],[2500,0,1,18,15],[2500,17,548,0,534]]),
([w1,w2,w0,w4,w6,w3,w5,w17],[[2510,8,12,2500,5000,11],[2507,3,13,19,12],[2500,2,11,2503,28,12],[2507,539,27,12],[2500,15,12,2512,524],[2503,548,18],[2507,12,534],[2510,9,8,2500,3,20],[2500,28,44],[],[2500,15,20,524],[2500,548,18],[2500,505,534],[2500,2,3,2503,9],[2509,545,21,5000,3],[2540,540,15],[2500,18,3,2544,534],[2509,5000,19,534],[],[2500,540,15],[2500,18,2,534],[2500,502,534],[2500,540,15],[2500,548,18],[2500,534],[2500,18,15]]),
([w47,w1,w2,w0,w4,w3,w5],[[],[523],[500,501,19],[500,5000,23],[523,38],[601,0,500,509],[523,500,31],[500,12],[500,12],[523,38],[601,0,500,32],[715,8,3,14],[715,14,2,8],[523,1],[601,17,525],[586,2,4,9],[523,1],[601,5,525],[523,15],[601,0,525],[601,0,523,15]]),
([w77,w1,w2,w0,w4,w3,w5],[[],[500,24],[500,501,9],[532],[619,1,500,508],[532,25],[500,11],[500,11],[532,500,60],[619,1,500,27],[532,25],[587,8,588,3],[714,23,2,8],[619,6,525],[532,0],[714,2,588,26,9],[619,10,525],[532,0],[619,1,525],[532,25],[532,509]]),
([w48,w1,w2,w0,w4,w3,w5],[[],[500,24],[500,501,21],[500,5000,23],[571],[571,18],[500,11],[500,12],[500,12],[571,629,51],[571,18],[723,8,3,14],[720,4,2,8],[629,1],[571,0],[720,2,4,9],[629,1],[571,0],[629,15],[571,46],[571,18]])]
noncomputable def mtopD8 : List StD := [
([w1,w2,w0,w53,w4,w21,w3,w5],[[14,12,7,31],[41,13,12],[2515,13,2508,12],[48,35],[],[1,12,6,13],[0,12,5,32],[49,8,14],[2503,8,2508,14],[4,14,28,8],[2504,14,7],[6,7,1,14],[17,14,0,37],[],[23,19,4,29],[2506,41],[10,19,1,41],[5,19,0,2506],[23,2506,4],[2506,584],[10,2506,1],[46,2506,0],[],[1,4,10,23],[0,4,25,23],[1,2541,6],[0,2501,5],[0,1,18,15]]),
([w1,w2,w0,w53,w4,w3,w20,w5],[[14,13,7,2504],[41,13,27],[2515,13,2505,27],[2,27,4,13],[51,57],[],[0,13,5,57],[49,8,14],[2520,8,2512,14],[4,14,2,8],[6,7,38,14],[2504,20,14],[17,14,0,37],[],[2,19,4,29],[10,19,6,41],[2561,5000,19],[5,19,0,2581],[2,2516,4,2515],[10,2516,6],[2504,542],[46,2515,0],[6,4,10,2],[2501,30,2],[0,2,25,23],[],[0,6,18,2504],[0,2501,5,2504]]),
([w1,w2,w0,w88,w7,w3,w5],[[2510,14,12,2517,5000,31],[2557,22,13,9,12],[2526,26,27,2503,4,12],[2557,48,507],[2564,1,12,6,13],[2503,0,12,2543,5,32],[2510,9,8,2518,29,14],[2503,4,14,653,8],[2503,28,529,14],[2503,6,20,1,14],[2503,17,14,0,37],[2511,506,507],[],[2518,10,9,1,22],[2503,5,9,2518,0,40],[2503,505,529],[2503,1,4,10,26],[2503,0,4,5,47],[2503,507,800],[2503,5,28,0,846],[2503,0,1,18,15]]),
([w1,w2,w0,w11,w26,w4,w3,w5],[[20,12,2583,11],[41,39],[],[2562,27,2508,12],[2,11,23,12],[1,12,6,27],[0,12,5,32],[21,20,19],[2511,20],[],[23,44,2],[6,20,1,2636],[17,2501,0,20],[],[2535,21,2501,19],[2,19,2518,29],[10,19,1,21],[5,19,0,21],[2511,561,544],[2,2500,23,2511],[50,2540,1],[46,2511,0],[23,2501,2,2511],[6,2508,1,2529],[17,2501,0,2529],[1,30,10,2],[0,2,25,23],[0,1,18,15]]),
([w120,w1,w2,w0,w26,w4,w3,w5],[[],[20,2537,2514,502],[3,2512,19,2511],[],[2,2500,28,2511],[1,2500,38,2512],[0,2511,5,2528],[20,13,2514,503],[3,13,19,27],[2514,39],[2,27,23,13],[1,39,6,13],[0,13,5,39],[21,20,3],[],[23,44,2],[6,20,1,2548],[17,2689,0],[2526,21,3],[2,3,2526,29],[10,19,1,3],[5,3,0,21],[23,2514,2],[6,2514,2520,1],[17,2520,0],[1,30,10,2],[0,2,25,23],[0,1,18,15]]),
([w1,w2,w0,w26,w4,w3,w5,w42],[[20,32,2583,16],[3,16,19,32],[2520,39,2550],[2,16,23,32],[1,32,6,33],[59,32],[],[21,20,3],[],[23,44,2],[6,20,1,2528],[17,2670,5],[2538,2528,561,20],[2502,21,2528,3],[2,3,2591,29],[10,19,1,3],[5,3,17,21],[2509,3,19],[23,2516,2,2528],[6,2550,1],[17,2515,5,2516],[2528,728,509],[1,30,10,2],[5,2,25,23],[2500,2,23],[5,1,18,15],[2500,1,2528,6]]),
([w1,w2,w0,w26,w7,w3,w5],[[2518,20,12,2517,11],[2587,506,29],[2526,26,13,2660,4,12],[2517,2,16,23,12],[2630,1,12,2587,6,13],[2518,0,12,2591,5,32],[2518,49,20],[],[2518,23,530],[2518,6,20,1,513],[2518,17,733,0,20],[2587,530,506],[],[2518,10,29,1,530],[2518,5,29,0,530],[2511,23,530],[2587,6,4,1,26],[2518,17,4,2587,0,47],[2518,530,30],[2518,5,2,0,23],[2518,0,1,18,15]]),
([w1,w2,w0,w26,w4,w3,w5,w43],[[20,12,5000,11],[36,13,21,12],[2581,13,2508,12],[2,11,23,12],[1,12,6,13],[0,12,17,32],[13,2500,12],[21,20,36],[],[23,44,2],[6,20,1,2544],[17,2544,0],[2538,2544,561,20],[2502,21,2501,36],[2,21,2518,2544,530],[10,45,1,21],[55,21],[],[23,2501,2,2544],[6,2508,1,2516],[17,2501,0,2516],[2512,2544,561,521],[1,30,10,2],[0,2,52,23],[2500,2,23],[0,1,2544,15],[2500,10,2527,1]]),
([w12,w1,w8,w0,w4,w7,w3,w5],[[],[],[9,24,29,7],[4,7,2566,5000],[2513,24,7],[1,7,38,42],[0,7,5,24],[],[22,2566,9],[26,2526,4,31],[2667,2566,500,31],[1,31,6,2519],[0,31,5,2543],[22,8,9,14],[26,14,4,8],[2517,14],[15,20,1,14],[2519,14,0],[2566,29],[],[10,9,1,22],[5,9,0,40],[],[1,4,10,26],[0,4,25,47],[2566,2555,602,1],[5,2505,0],[0,1,18,15]]),
([w12,w1,w2,w142,w0,w4,w3,w5],[[],[],[2510,2502,505,2504,2506],[3,2502,41,2506],[2,2506,28,2557],[1,2506,38,2502],[0,2506,5,2502],[2566,31],[2513,13,2504,12],[3,13,41,12],[2,35,4],[1,12,6,13],[0,12,5,32],[2510,14,2504,20],[2510,8,3,14],[4,14,2,8],[6,20,1,14],[17,14,0,37],[],[2,2537,4,2510],[1,2504,6,2520],[0,2510,17,2581],[2,3,4,2510],[10,45,1,3],[5,3,0,36],[1,4,10,2],[0,2,25,23],[0,1,18,15]]),
([w12,w1,w2,w0,w4,w7,w3,w20,w5],[[],[],[9,29],[4],[2516,2515],[6,38],[],[0,5],[2519],[13,9],[27,13],[2513],[51],[],[13,5],[9,14],[14,8],[2520],[6,14],[20,14],[14,0],[29],[],[9,6],[9],[5,0],[],[4,10],[531,4],[4,25],[2589],[2507],[5,0],[],[6,18],[0,5]]),
([w12,w1,w2,w82,w0,w4,w3,w5],[[],[],[2510,2516,505,2504,2561],[45,2516,2504,2561,5000],[2,2516,28,5000],[6,2516,38],[0,2561,5],[2562,2561,504],[2513,13,2504,27],[45,13,2694,27],[2,27,4,13],[50,39,6,13],[0,13,5,39],[2510,8,2504,14],[2520,8,45,14],[4,14,2,8],[6,20,38,14],[17,14,0,37],[],[2,2514,4,2510],[10,2504,6,2520],[0,2510,17,2581],[2,45,4],[10,45,6,69],[5,2520,0,45],[6,4,10,2],[0,2,25,23],[0,6,18,2702]]),
([w1,w2,w0,w145,w4,w3,w5],[[2537,14,12,2514,674,31],[2557,3,13,19,12],[2514,531],[2511,2,27,2514,23,12],[2598,1,12,2514,6,13],[2511,0,12,2514,5,32],[2511,21,8,3,14],[2511,531],[2511,23,14,2,8],[2514,6,20,2548,1,14],[2511,17,14,0,37],[2511,561],[2511,2,3,672,29],[2699,10,19,2511,1,3],[2511,5,3,0,21],[2511,2,531,28],[2511,1,510,2548,15,508],[2511,0,512,5,509],[2511,1,30,2548,10,2],[2511,0,2,25,23],[2511,0,1,586,15]]),
([w1,w2,w15,w0,w4,w7,w3,w5],[[2510,13,7,11],[2515,13,2517,11],[22,13,29,11],[26,11,4,13],[2577,16,11],[1,11,6,13],[0,11,5,16],[],[22,2502,29,7],[4,7,2503],[2503,511,7],[6,7,1,2502],[17,7,0,2502],[22,2506,29,2501],[26,2501,4,2506],[2503,511,554],[10,2508,1,2501],[43,2501,0],[2686,29],[],[10,29,1,22],[5,22,0,40],[],[1,4,10,26],[0,4,25,47],[2503,671,1],[5,2500,0],[0,1,18,15]]),
([w10,w1,w2,w0,w6,w7,w3,w5],[[],[8,2510,2509],[],[26,2509,4],[],[1,2503,6,2509],[0,2503,17,2591],[8,13,2522,16],[2522,39],[26,2509,13],[2,16,28,13],[1,16,6,13],[0,13,5,16],[22,8,2701,20],[],[28,2599],[6,20,1,8],[17,8,0,20],[2652,2509,506,4],[],[10,2509,1],[5,22,0,40],[2509,2502,511,2],[6,4,1,26],[17,4,0,47],[2567,30,2],[5,2,0,34],[0,1,18,15]]),
([w1,w2,w0,w14,w7,w3,w5],[[2510,8,12,2517,24,11],[2502,22,13,2518,9,12],[2525,26,27,2503,4,12],[2522,16,550],[2542,1,12,6,13],[2503,0,12,2502,5,32],[2502,9,8,2518,29,20],[2503,4,24,653,8],[2503,529,8],[2550,6,24,2502,1,8],[2503,17,8,0,24],[2502,550,506],[],[2502,10,9,1,22],[2502,5,9,0,40],[],[2502,6,4,1,26],[2502,5,4,0,47],[2502,550,700],[2502,5,760,0,550],[2502,0,1,18,15]]),
([w1,w2,w50,w0,w4,w7,w3,w5],[[8,31,7],[],[22,2588,9,11],[26,11,4,31],[2515,11],[1,11,6,2588],[0,11,5,2616],[2503,8,2517,7],[9,8,29,7],[4,7,2575,8],[2524,24,7],[6,7,1,8],[17,7,0,24],[22,2506,9,2501],[26,2501,4,2506],[2515,584],[15,2569,1],[46,2501,0],[2711,29],[],[10,9,1,22],[5,9,0,40],[],[1,4,10,26],[0,4,25,47],[2515,673,1],[5,2505,0],[0,1,18,15]]),
([w19,w1,w2,w49,w0,w4,w3,w5],[[],[7,2506,2612,2536,5000],[2501,2506,502,2515,2521],[22,2506,2612,5000],[],[1,2569,10],[0,2506,25],[8,2526,7,11],[2513,16,2505,11],[22,16,2505,11],[48,60],[1,11,6,33],[0,11,5,16],[2533,8,2500,7],[22,8,2500,7],[26,7,2,8],[6,7,1,8],[17,7,0,24],[],[2,2501,2612],[10,2546,1,2501],[5,2501,0],[2,2505,26,22],[10,2555,1,22],[5,22,0,40],[1,30,10,2],[0,2,25,34],[0,1,18,15]]),
([w38,w2,w8,w0,w4,w3,w5],[[2504,511,7],[],[2523,3,16,2504,19,11],[2500,2,11,2504,4,31],[2500,1,11,2504,6,33],[2504,0,11,5,16],[],[2524,22,511,7],[2500,4,7,2,503],[2500,6,7,1,503],[2500,17,7,0,570],[2560,22,13,3,39],[2500,26,648,2,13],[2500,15,39,1,13],[2500,570,0],[2500,2,3,2567,4,22],[2540,10,19,2527,1,3],[2500,5,3,2560,0,36],[2500,1,4,10,2],[2500,0,2,25,23],[2500,0,1,18,15]]),
([w18,w2,w0,w4,w21,w3,w5],[[2510,14,12,2577,7,31],[2513,3,13,2595,9,12],[2663,48,35,4],[],[2569,1,12,2515,6,13],[2506,0,12,2515,17,32],[2510,9,8,2595,3,14],[2595,4,14,2503,48,8],[2503,628,14,7],[2595,6,7,2503,1,14],[2506,17,14,2503,0,37],[2506,48,3,4,9],[2506,16,3,501,9],[2506,10,9,1,3],[2506,5,3,0,36],[],[2506,1,4,10,48],[2506,0,4,25,507],[2506,1,16,6,33],[2506,0,761,5,16],[2506,0,1,18,15]]),
([w1,w2,w15,w0,w4,w3,w5],[[2510,511,7],[2504,511],[2509,3,13,2504,19,11],[2500,2,11,2503,4,13],[2500,1,11,2504,6,13],[2503,0,11,2504,5,16],[],[2510,22,511,7],[2500,4,7,2,503],[2500,6,7,1,503],[2500,17,7,0,570],[2521,22,511],[2500,23,502,2,507],[2500,10,510,1,508],[2500,43,512,0,509],[2500,2,3,2503,4,22],[2540,10,19,2527,1,3],[2500,5,3,2521,0,36],[2500,1,4,10,2],[2500,0,2,25,23],[2500,0,1,18,15]]),
([w9,w2,w8,w0,w4,w3,w5],[[2551,519,500,11],[],[2563,3,16,2514,19,11],[2532,2,11,2514,28,31],[2532,1,11,2551,10,33],[2551,0,11,5,16],[],[2682,9,519,503],[2532,28,642,503],[2532,6,604,1,503],[2532,17,573,0,587],[2601,22,3,27],[2532,26,27,2,35],[2532,15,35,1,27],[2532,587,0],[2532,2,3,2526,26,9],[2624,10,19,2625,1,3],[2532,5,3,2718,0,21],[2532,1,30,10,2],[2532,0,2,25,34],[2532,0,1,18,15]]),
([w18,w1,w2,w0,w4,w6,w3,w5],[[],[8,2538,2507,503],[3,2507,2511,9],[2,2500,2507,507],[2513,2512,519,2515,2500,507],[1,2500,6,2512],[0,2500,17,2528],[8,2510,2507,16],[3,16,9,2511],[2,16,48,2503],[2513,2507,500,16],[1,16,6,33],[0,2503,5,16],[9,8,3,20],[2548,44],[],[6,20,1,8],[17,8,0,20],[2,3,2522,9],[2522,5000,3],[10,9,1,3],[5,3,0,36],[],[1,30,10,2],[0,2,25,34],[6,2515,1,2513],[17,2515,0,2513],[0,1,18,15]]),
([w1,w2,w8,w0,w6,w7,w3,w5],[[2522,31],[],[22,16,9,11],[26,2526,4,11],[2,16,28,11],[1,11,6,33],[0,11,5,16],[],[9,2575,29,2568],[],[28,2517],[6,2568,1,2545],[17,2568,0,2522],[22,2509,9,2518],[26,2511,4,2503],[2534,2517,2],[15,2564,1],[2536,2503,653,0],[2517,2715,5000,4],[],[10,9,1,22],[5,9,0,40],[2514,2517,505,2],[6,4,1,26],[17,4,0,47],[2517,30,2],[5,2,0,34],[0,1,18,15]]),
([w9,w1,w2,w0,w4,w7,w3,w5],[[],[14,2510,2526,502],[22,2516,9,2501],[26,2501,2526,529],[2513,2516,519,2501,529],[1,2501,10,2516],[0,2501,5,2516],[14,27,2566,2526],[22,2526,9],[26,27,2557,35],[2513,2526,500,27],[1,35,6,27],[0,27,5,35],[9,8,29,14],[26,14,2526,8],[2563,2526,519,14],[6,20,1,14],[17,14,0,37],[2526,29],[],[10,9,1,22],[5,9,0,40],[],[1,843,10,26],[0,26,25,47],[2526,2507,586,1],[5,2513,0,2572],[0,1,18,15]]),
([w1,w8,w0,w6,w7,w3,w5],[[],[2522,22,16,9,11],[2522,26,7,11],[2522,2,16,28,11],[2522,1,11,2519,6,33],[2522,0,11,5,16],[2575,22,8,2568,9,20],[2545,26,502,7,8],[2568,5000,2,8],[2519,15,20,1,8],[2568,8,0,20],[2522,24,5000,7,9],[],[2519,10,9,1,22],[2522,5,9,0,40],[2522,505,24,2,7],[2519,6,7,2522,1,42],[2522,17,7,0,24],[2519,5000,30,1,2],[2522,5,2,0,34],[2522,0,1,18,15]]),
([w9,w1,w2,w0,w6,w7,w3,w5],[[],[8,2510,2526,502],[22,2509,9,2518],[],[2,2526,28],[1,2564,10,2509],[0,2503,5,2543],[8,27,2522,2526],[22,2509,9,27],[2522,35],[2,2526,28],[1,35,6,27],[0,27,5,35],[9,8,29,20],[],[28,2526],[6,20,1,8],[17,8,0,20],[2526,9],[],[10,9,1,22],[5,9,0,40],[2514,2526,519,2],[6,2662,1],[17,26,0,47],[2526,30,2],[5,2,0,34],[0,1,18,15]]),
([w18,w1,w2,w0,w6,w7,w3,w5],[[],[8,2510,2522,2517],[22,2509,9,2518],[26,2526,4,2503],[],[1,2564,6,2509],[0,2503,17,2543],[8,2510,2522,16],[22,16,9,2518],[26,2526,4,16],[48,2503],[1,16,6,33],[0,2503,5,16],[9,8,29,20],[],[2517,2],[6,20,1,8],[17,8,0,20],[2708,2522,5000,4],[],[10,9,1,22],[5,9,0,40],[2522,2],[6,4,1,26],[17,4,0,47],[2522,30,2],[5,2,0,34],[0,1,18,15]]),
([w1,w2,w0,w6,w7,w3,w20,w5],[[8,13,2519,33],[22,13,9,27],[26,27,4,13],[2,33,28,13],[51,33],[],[0,13,5,33],[9,8,29,20],[],[28,2594,8],[6,20,38,8],[2510,20,8],[17,8,0,20],[2570,2632,545,4],[],[10,9,6,22],[2509,5000,9],[5,9,0,40],[2520,2502,646,4],[6,4,10,26],[2509,4],[17,4,0,47],[576,6],[30,2503,2],[5,2,0,34],[],[0,6,18,2509],[0,2503,5,2543]]),
([w1,w2,w0,w6,w7,w3,w5,w42],[[8,32,2522,16],[22,16,9,32],[26,35,4],[2,16,28,32],[1,32,6,33],[59,32],[],[9,8,29,20],[],[28,2543],[6,20,1,8],[17,8,5,20],[2510,8,20],[2570,2687,730,4],[],[10,9,1,22],[5,9,17,40],[2591,22,9],[2543,857,2],[6,4,1,26],[17,4,5,47],[2543,26,4],[2543,30,2],[5,2,17,34],[2543,2,28],[5,1,18,15],[2503,1,2543,6]]),
([w1,w25,w0,w6,w7,w3,w5],[[2510,8,12,2517,11],[2599,22,13,2518,9,12],[2526,26,27,2503,4,12],[2522,16,28,12],[2584,1,12,2594,6,13],[2503,0,12,2543,5,32],[2510,9,8,2518,29,20],[],[],[2503,6,20,1,8],[2503,5,8,0,20],[2511,24,507],[],[2518,10,9,1,22],[2503,5,9,2518,0,40],[2503,505,24,28,4],[2503,6,4,1,42],[2503,17,4,0,24],[2503,530,701],[2503,5,28,0,530],[2503,0,1,18,15]]),
([w1,w2,w0,w6,w7,w3,w36,w5],[[8,12,2545,11],[22,13,9,12],[26,27,4,12],[2,16,28,12],[1,12,38,13],[2547,12,11],[0,12,5,32],[9,8,29,2685],[],[28,2503],[38,65],[],[17,8,0,65],[2570,2609,545,4],[],[38,9,1,22],[2518,9,22],[5,9,0,40],[2503,505,2],[2503,4,1],[2503,4,26],[17,4,0,47],[2503,30,2],[2503,726,2],[5,2,0,34],[],[0,1,18,2503],[17,2503,0]]),
([w9,w1,w8,w0,w4,w6,w3,w5],[[],[],[3,2507,2514,19],[2,2500,28,2507],[],[1,2500,10,2507],[0,2507,5],[],[3,2507,2514,19],[2,2532,28,2730],[2505,2532,551],[1,2500,6,2565],[0,2565,5],[22,8,3,20],[2514,44],[2551,2507,531,8],[15,20,1,8],[2726,8,0],[2,3,2522,9],[2522,21,3],[10,19,1,3],[5,3,0,21],[],[1,30,10,2],[0,2,25,34],[6,2505,1,2513],[17,2513,0],[0,1,18,15]]),
([w9,w8,w0,w4,w6,w3,w5],[[],[2565,3,16,2514,19,11],[2532,2,11,2565,28,31],[],[2532,1,11,2565,10,33],[2565,0,11,5,16],[2575,22,8,2532,3,27],[2532,503,27],[2532,500,27,551,8],[2532,15,20,1,8],[2532,503,8],[2532,2,3,2526,9],[2526,5000,21,503],[2624,10,19,2625,1,3],[2532,5,3,2634,0,21],[],[2532,1,30,10,2],[2532,0,2,25,34],[2532,6,604,1,503],[2532,17,573,0,503],[2532,0,1,18,15]]),
([w9,w8,w0,w4,w3,w5],[[],[500,7],[642,2,500,31],[604,1,500,33],[573,0,500,16],[22,8,551,14],[642,26,551,8],[604,15,551,14],[573,14,551,37],[642,2,26,9],[604,10,537,1],[573,5,539,0],[604,1,721,10,2],[573,0,539,25],[573,0,539,18]]),
([w1,w2,w0,w6,w44,w7,w5],[[2510,8,12,2517,5000,11],[2567,22,13,2518,9,12],[2526,26,27,2503,4,12],[2564,1,12,576,6],[2522,30,16,530],[2503,0,12,2543,5,32],[2510,9,8,2518,29,20],[],[2503,6,20,1,8],[2503,625,530],[2503,17,8,0,20],[2511,530,507,5000],[2518,10,9,1,22],[],[2503,5,9,2518,0,40],[2503,6,4,1,26],[2503,507,4],[2503,17,4,0,47],[],[2503,0,1,576,15],[2503,5,762,0,30]]),
([w1,w2,w0,w6,w7,w3,w5,w17],[[8,12,11],[22,13,9,12],[26,27,4,12],[2,16,28,12],[15,12,2509,13],[2503,12,18],[2522,12,13],[9,8,29,20],[],[28,2503],[15,20,2503,8],[2503,8,18],[2503,529,8],[2570,2609,545,4],[],[2518,9,15],[18,9,2518,40],[2518,9,22],[2503,668,2],[2503,4,15],[2503,4,18],[2503,4,26],[2503,30,2],[18,2,2503,34],[2503,2],[18,15]]),
([w1,w2,w51,w0,w4,w7,w3,w5],[[2566,31,7],[2515,2517,501,11],[22,16,9,11],[26,11,4,31],[2577,16,11],[1,11,6,33],[0,11,5,16],[],[9,2575,29,7],[4,7,2517,2522],[2524,2517,7],[6,7,1,2545],[17,7,0,2557],[22,2506,9,2501],[26,2501,4,2506],[2517,554],[15,2508,1,2501],[2536,2501,596,0],[2517,29],[],[10,9,1,22],[5,9,0,40],[],[1,4,10,26],[0,4,25,47],[2517,2540,671,1],[5,2500,0],[0,1,18,15]]),
([w18,w1,w25,w2,w0,w4,w3,w5],[[],[2513,2510,505,2517],[24,2510,2517],[22,2556,9,2518],[26,2511,4,2503],[1,2564,6,2520],[0,2503,17,2543],[2513,16,2577,2517],[2557,2510,667,24],[22,16,9,2518],[26,16,4,2503],[1,16,6,33],[0,2503,5,16],[],[9,2706,29,2539],[4,2539,2517,2522],[6,2608,1,2513],[5,2515,0,2572],[9,24,29,2539],[4,24,2517,2522],[6,24,1,42],[17,2515,0,24],[2517,29],[10,9,1,22],[5,9,0,40],[1,4,10,26],[0,4,25,47],[0,1,18,15]]),
([w18,w1,w2,w0,w4,w44,w5],[[],[2507,14,726,2597,7,671],[2507,22,517,2571,9,713],[2515,26,556,4,626],[2515,1,567,6],[2515,0,682,17,718],[2507,14,628,2597,7,16],[2507,22,16,2571,9,501],[2515,26,16,4,626],[2515,1,16,6,567],[2515,0,682,5,16],[2575,9,8,2597,29,14],[2539,4,14,2507,30,8],[2608,6,7,2733,1,14],[2515,17,14,2507,0,37],[2539,30,29,4],[2597,10,9,2571,1,22],[2515,5,9,2507,0,45],[2515,1,4,10,26],[2515,0,4,25,30],[2515,0,1,567,15]]),
([w1,w2,w51,w0,w4,w3,w5],[[2504,500,11],[2504,501,500,11],[2523,3,16,2504,19,11],[2500,2,11,2504,4,31],[2500,1,11,2504,6,33],[2504,0,11,5,16],[],[2524,9,5000,3,7],[2500,4,7,2,503],[2500,6,7,1,503],[2500,17,7,0,503],[2521,22,511,3,554],[2500,26,502,2,507],[2500,15,510,1,508],[2500,503,512],[2500,2,3,2517,4,9],[2540,10,19,2527,1,3],[2500,5,3,2521,0,36],[2500,1,4,10,2],[2500,0,2,25,34],[2500,0,1,18,15]]),
([w1,w2,w0,w65,w4,w3,w5,w17],[[14,12,7,11],[3,16,19,12],[],[2,11,4,12],[15,12,2516,27],[2501,12,18],[2508,12,2516,32],[9,24,3,14],[],[4,14,2,20],[15,7,2516,14],[2501,14,18],[2500,7,14],[],[2,3,4,9],[2501,19,3],[18,3,2501,21],[2501,19,3],[2501,624,2],[2501,510,15],[2501,512,18],[2501,509],[2582,4,2],[18,2,2501,23],[2501,4,2],[18,15]]),
([w1,w2,w63,w0,w4,w7,w3,w5],[[2566,31,7],[],[22,2567,9,11],[26,11,4,31],[2577,2517,11],[1,11,6,2519],[0,11,5,2543],[2503,2517,529,7],[9,24,29,7],[4,7,2517,2522],[2524,24,7],[6,7,1,42],[17,7,0,24],[22,2506,9,2501],[26,2501,4,2506],[2517,584],[15,2508,1,2501],[2519,2501,596,0],[2517,29],[],[10,9,1,22],[5,9,0,40],[],[1,4,10,26],[0,4,25,47],[2517,2555,673,1],[5,2505,0],[0,1,18,15]]),
([w1,w25,w2,w0,w4,w7,w3,w20,w5],[[13,2519],[13,33],[13,9],[27,13],[33,13],[33],[],[13,5],[],[9,29],[4,2502],[],[6,38],[2550,2501],[5,0],[9,29],[4,2594],[2515],[6,38],[2510],[17,0],[29],[],[9,6],[5000,9],[5,0],[],[4,10],[2503],[4,25],[2589],[2503],[5,0],[],[6,18],[0,5]]),
([w1,w25,w2,w0,w4,w44,w5],[[2510,625,673,11],[2510,625,24],[2567,22,13,2518,9,12],[2511,26,11,2503,4,12],[2564,1,12,2589,6,13],[2503,0,12,2543,5,32],[],[2510,9,630,2518,29,713],[2503,4,603,625,669],[2503,6,632,1],[2503,5,684,0,718],[2510,9,24,2518,29,501],[2503,4,24,625,669],[2503,6,24,1,632],[2503,17,684,0,24],[2511,58,29,4],[2518,10,9,1,22],[2503,5,9,2574,0,40],[2503,1,4,10,26],[2503,0,4,25,47],[2503,0,1,632,15]]),
([w60,w2,w0,w4,w3,w5],[[716,14,500,11],[501,3],[641,2,500,12],[633,1,500,13],[609,0,500,32],[716,8,501],[641,4,507,2],[633,6,503,14],[609,17,867,0,37],[641,2,501],[633,10,501],[609,5,501],[633,1,862,10,2],[609,0,507,34],[609,0,539,18]]),
([w1,w2,w0,w4,w41,w3,w23,w5],[[8,12,7,11],[3,13,21,12],[2,11,4,12],[],[1,12,6,13],[2542,16,12],[0,12,5,32],[21,8,3,7],[4,7,2,8],[],[6,7,1,8],[2602,24,7],[17,7,0,24],[2,3,4,22],[2506,506,3],[53,54],[],[5,3,0,21],[],[1,4,15,2],[2506,30,2],[0,2,25,23],[2506,510,1],[2506,607,508],[2506,564,0],[],[0,1,18,15],[5,2506,0]]),
([w1,w2,w0,w4,w41,w3,w5,w43],[[8,12,7,11],[36,13,21,12],[2,11,4,12],[],[1,12,6,13],[0,12,17,32],[2590,13,12],[21,8,36,7],[4,7,2,8],[],[6,7,1,8],[17,7,0,24],[2538,8,7],[2,21,4,40],[2506,506,21],[10,45,1,21],[55,21],[],[],[1,4,10,2],[0,2,52,23],[2506,2,4],[2506,828,1],[2506,512,0],[2506,509],[0,1,2506,15],[2506,10,1]]),
([w1,w2,w0,w4,w41,w3,w5,w17],[[8,12,7,11],[3,13,19,12],[2,11,4,12],[],[15,12,2502,13],[2506,12,18],[2508,12,2502,13],[9,8,3,7],[4,7,2,8],[],[15,7,2502,8],[2506,7,18],[2500,7,8],[2,3,4,9],[2506,545,3],[2606,19,3],[18,3,2506,21],[2506,19,3],[],[2582,4,2],[18,2,2506,23],[2506,4,2],[2506,510,15],[2506,512,18],[2506,509],[18,15]]),
([w1,w2,w30,w8,w0,w4,w7,w3],[[2519,31],[0,11,5,16],[],[22,16,9,11],[26,11,4,31],[2519,16,11],[1,11,6,33],[17,7,0,24],[],[9,24,29,7],[4,7,2536],[2536,24,7],[6,7,1,42],[],[9,5,2517,0],[4,0,2536,25],[2505,5,0],[1,0,2517,18],[22,2506,9,2501],[26,2501,4,2506],[2519,504],[15,2519,1],[2519,29],[],[10,9,1,22],[],[1,4,10,26],[2519,575,1]]),
([w1,w2,w30,w8,w0,w4,w3,w23],[[2519,31],[0,11,5,16],[],[3,16,21,11],[2,11,4,31],[1,11,6,33],[2519,16,11],[17,7,0,24],[],[21,24,3,7],[4,7,2,2536],[6,7,1,42],[2536,24,7],[],[3,5,21,0],[2,0,23,25],[1,0,2531,18],[2722,5,2649,0],[22,2506,3,2501],[26,2501,2,2506],[15,2519,1],[2519,853],[2,3,4,22],[53,54],[],[1,4,15,2],[2519,30,2]]),
([w1,w2,w16,w8,w0,w4,w3,w5],[[2517,31],[2577,16,11],[],[22,16,9,11],[26,11,4,31],[1,11,6,33],[0,11,5,16],[2524,24,7],[],[9,24,29,7],[4,7,2534,2545],[6,7,1,42],[17,7,0,24],[],[22,2521,9,2517],[26,2505,4,2545],[15,2555,1],[5,2505,0],[22,2517,9],[26,2545,4],[15,2519,1],[2519,2517,0],[2517,29],[10,9,1,22],[5,9,0,40],[1,4,10,26],[0,4,25,47],[0,1,18,15]]),
([w1,w2,w16,w0,w4,w3,w5],[[2517,31,7],[2517,568,16,505,11],[2517,22,16,9,11],[2545,26,11,4,31],[2644,1,11,2519,6,33],[2517,0,11,5,16],[2517,569,24,500,7],[2517,9,24,29,7],[2517,4,7,2545,5000],[2517,6,7,2545,1,42],[2517,17,7,0,24],[2517,22,511,9,502],[2545,26,502,4,506],[2519,15,510,1,508],[2517,5,512,0,509],[2519,5000,29,4],[2519,10,9,1,22],[2517,5,9,0,40],[2519,1,4,10,26],[2517,0,4,2545,25,47],[2517,0,1,18,15]]),
([w1,w2,w8,w0,w4,w7,w3,w5,w17],[[31],[],[16,11],[11,4],[16,11],[11,33],[11,18],[11,16],[],[9,7],[7],[24,7],[7,42],[7,18],[7,24],[22,9],[26,4],[2501],[15,2501],[2501],[2501],[29],[],[9,15],[9,40],[9,22],[],[4,15],[4,47],[4,26],[2555],[18,2505],[5000,2505],[18]]),
([w1,w2,w64,w8,w0,w4,w3,w5],[[2531,31],[2531,16,11],[],[3,16,21,11],[2,11,4,31],[1,11,6,33],[0,11,5,16],[2527,24,7],[],[21,24,3,7],[4,7,2,2527],[6,7,1,42],[17,7,0,24],[],[22,2521,3],[26,2505,2],[15,2505,1,2531],[5,2505,0,2531],[22,2554,3],[26,2531,2],[15,2554,1,2674],[2519,2531,0],[2,3,4,22],[53,54],[5,3,0,21],[1,4,15,2],[0,2,25,23],[0,1,18,15]]),
([w1,w2,w64,w0,w4,w3,w5],[[2551,20,31,7],[2593,517,16,2531,528],[2593,3,16,2554,21,11],[2531,2,11,4,31],[2554,1,11,2654,6,33],[2531,0,11,5,16],[2593,630,24,2531,528],[2593,21,24,2554,3,7],[2531,4,7,2527,2,20],[2554,6,7,2654,1,42],[2527,17,7,0,24],[2554,22,691],[2554,26,502,2,507],[2554,15,691,1],[2554,5,512,0,509],[2554,2,3,4,22],[2554,53,54],[2554,5,3,0,21],[2554,1,4,15,2],[2554,0,2,25,23],[2554,0,1,18,15]]),
([w34,w2,w8,w0,w4,w3,w5],[[2523,500,11],[],[2523,3,16,2556,21,11],[2523,2,11,2698,4,31],[2560,1,11,2523,6,33],[2523,0,11,17,16],[],[2560,21,24,3,7],[2560,4,7,570,2],[2560,6,7,1,42],[2560,17,7,0,24],[2560,22,13,3,501],[26,648,2560,2,13],[2560,15,818,1,13],[2560,655,0],[5000,2,3,2517,4,22],[2560,10,45,1,3],[2560,46,3,0,21],[2628,1,4,2523,10,2],[2560,0,2,2558,46,23],[2560,0,1,515]]),
([w1,w2,w79,w8,w0,w4,w3,w5],[[2558,31],[2523,2560,737,11],[],[22,16,21,11],[2,11,4,31],[1,11,6,33],[0,11,17,16],[2538,2521,741,7],[],[21,24,36,7],[4,7,2,5000],[6,7,1,42],[17,7,0,24],[],[22,2521,21],[2,2505,4],[10,2505,1,2531],[2521,516,0],[22,2506,21,2521],[26,5000,2,2506],[15,2521,1],[2521,656,0],[2,21,4,22],[10,45,1,21],[55,21],[1,4,10,2],[0,2,52,23],[0,1,2521,15]]),
([w1,w2,w79,w0,w4,w3,w5],[[2558,8,13,7,11],[2553,589,13,515],[2502,22,13,2553,21,11],[2573,2,11,2506,4,13],[2521,1,11,2502,6,13],[2506,0,11,2502,17,16],[2521,740,8,515],[2502,21,8,2521,36,7],[2558,4,7,2509,2,8],[2521,6,7,1,8],[2506,17,7,2502,0,24],[2506,22,656],[2506,2,502,4,507],[2506,10,510,1,508],[2506,656,0],[2506,2,21,4,22],[2506,10,45,1,21],[2506,55,21],[2506,1,4,10,2],[2506,0,2,52,23],[2506,0,1,515]]),
([w1,w2,w80,w8,w0,w4,w3,w5],[[2505,31],[2505,11,31],[],[3,16,19,11],[26,11,23,31],[1,11,6,33],[46,11,25,16],[2500,7,24],[],[9,24,3,7],[23,7,34,2500],[6,7,1,42],[43,7,25,24],[],[3,2505,9],[26,2505,23],[1,2505,10],[2536,2505,516,25],[22,2536,3],[26,2501,23,2505],[15,2505,1],[2536,2501,657,25],[23,3,26,9],[10,19,1,3],[25,3,52,21],[1,30,10,23],[25,23],[25,1,2505,15]]),
([w1,w2,w80,w0,w4,w3,w5],[[2558,14,31,7],[2501,678,11,2505,515],[2573,3,16,2501,19,11],[2501,26,11,2505,23,31],[2505,1,11,6,27],[2501,46,11,2516,25,16],[2501,679,14,2500,515],[2558,9,24,2501,3,14],[2501,23,14,2500,34,725],[2505,6,7,2516,1,14],[2501,43,14,2516,25,37],[2501,3,506,9,501],[2501,26,657],[2501,1,510,10,508],[2501,657,25],[2501,23,3,26,9],[2501,10,19,1,3],[2501,25,3,52,21],[2501,1,30,10,23],[2501,25,23],[2501,25,1,515]]),
([w47,w1,w2,w0,w4,w7,w3,w5],[[],[14,2510,42,2564],[9,2617,29,2501],[4,2501,2547,507],[2547,500,501],[1,2541,38,2516],[0,2501,5,2516],[14,12,42,31],[22,39,9],[26,35,4],[2513,2547,500,12],[1,12,38,57],[0,12,5,32],[9,8,29,14],[4,14,2547,8],[2547,42,14],[15,42,1],[17,14,0,37],[2630,29],[],[38,9,1,22],[5,9,0,40],[],[1,4,15,26],[0,4,25,47],[2547,842,1],[5,2547,0],[0,1,18,15]]),
([w1,w2,w52,w8,w0,w4,w3,w5],[[2505,31],[2505,11,16],[],[3,16,19,11],[2,11,4,31],[15,11,2505,33],[2505,11,18],[2500,7,24],[],[9,24,3,7],[4,7,2,2500],[15,7,64,42],[2500,7,18],[],[19,2504,2531,3],[4,2505,2],[15,2505,516],[2505,516,18],[22,2521,3],[26,2505,2],[15,2505,64],[2505,610,18],[2,3,4,9],[2555,19,15],[18,3,2521,21],[2505,4,2],[18,2,2536,23],[18,15]]),
([w1,w2,w52,w0,w4,w3,w5],[[2504,723,7],[2505,677,12,515],[2523,3,16,2505,19,12],[2505,2,11,4,12],[2505,15,12,528],[2505,610,18],[2500,650,7,515],[2524,9,24,3,7],[2505,4,7,2500,2,5000],[2505,15,7,2500,64,42],[2500,610,18],[2504,19,506,2531,3,501],[2505,4,502,2,507],[2505,15,610],[2505,610,18],[2505,2,3,4,9],[2555,575,15],[2505,18,3,2521,515],[2505,575,15],[2505,18,2,515],[2505,18,15]]),
([w48,w1,w2,w0,w4,w7,w3,w5],[[],[14,2501,24,2545],[9,2506,2508,501],[4,2501,2508,507],[2508,500,501],[1,2541,2508,596],[0,2501,18],[14,12,7,11],[22,2508,12],[26,11,4,12],[2515,500,12],[1,12,51,2723],[0,12,18,32],[9,8,29,14],[4,14,2522,8],[2524,24,14],[15,7,1,14],[2515,14,0],[2508,29],[],[50,9,1,22],[18,9,0,40],[],[1,4,15,26],[0,4,46,47],[2508,841,1],[18,2508,0],[0,1,18,15]]),
([w1,w2,w15,w0,w4,w40,w3,w5],[[2510,13,7,31],[2515,13,2500,31],[3,13,41,31],[2500,16,4,13],[2577,16,13],[1,31,6,13],[0,13,5,16],[],[22,2502,3,7],[4,7,2500],[2500,511,7],[6,7,1,2502],[17,7,0,2502],[22,2506,3,2508],[2500,536,4],[2500,536,507],[10,2508,1,2506],[43,2506,0],[2500,3,4,22],[2521,3,2503,22],[10,29,1,3],[5,3,0,36],[],[1,4,10,2500],[0,4,25,2500],[1,2500,6],[0,2500,17],[0,1,18,15]]),
([w1,w2,w15,w0,w4,w3,w22,w5],[[2513,13,7,16],[2576,13,2531,16],[3,13,41,39],[2,16,4,13],[2716,16,13],[2551,16,13],[0,13,5,16],[],[22,2502,3,7],[4,7,2,2507],[6,7,2509,707],[2538,2530,511,7],[17,7,0,2502],[22,2502,3,2512],[23,2516,2,2576],[2639,2530,517,2516,6],[2509,517,574],[43,2576,0],[2,3,4,22],[2639,45,3],[2509,45,3],[5,3,0,36],[6,4,2509,2],[2500,30,2],[0,2,25,23],[],[0,6,18,2509],[0,2500,17,2509]]),
([w1,w2,w15,w0,w4,w3,w5,w177],[[2513,13,7,16],[2513,13,2523,16],[3,13,41,39],[2,16,4,13],[1,16,6,13],[2523,13,17],[2523,13,16],[],[22,2502,3,7],[4,7,2,2507],[6,7,1,2502],[17,7,2509,634],[2538,2513,511,7],[22,2502,3,2596],[23,2516,2,2507],[10,2550,1,2516],[2509,520,17],[2509,520,563],[2,3,4,22],[10,45,1,3],[2509,3,17],[2509,3,36],[1,4,10,2],[17,2,2592,23],[2500,2,4],[17,1,2509,15],[2500,1,2509,6]]),
([w10,w1,w2,w0,w40,w6,w3,w5],[[],[8,2538,2507],[],[],[2502,2507,506,4],[1,2500,6,2507],[0,2500,17,2507],[8,13,2507,16],[41,39],[2,16,28,13],[2513,2507,500,13],[1,16,6,13],[0,13,5,16],[22,8,3,20],[28,44],[],[6,20,1,8],[17,8,0,20],[2,3,2509,22],[2502,2507,506,3],[10,45,1,3],[5,3,0,36],[2502,2507,645,2],[1,30,6,2],[0,2,17,34],[6,4,1,2502],[17,4,0,2502],[0,1,18,15]]),
([w10,w1,w2,w0,w4,w91,w3,w5],[[],[8,2538,7],[],[2,2506,4],[],[1,2506,6,2576],[0,2506,17,2507],[8,13,7,16],[41,39],[2,16,4,13],[2513,2507,501,13],[1,16,6,13],[0,13,5,16],[22,8,3,7],[4,7,2,8],[],[6,7,1,8],[17,7,0,20],[2,3,4,22],[2502,2507,504,3],[10,45,1,3],[5,3,0,36],[],[1,4,10,2],[0,2,25,34],[2507,517,1],[2507,520,0],[0,1,18,15]]),
([w1,w2,w15,w0,w11,w4,w3,w5],[[2504,31],[2504,39,11],[41,39],[],[2,11,4,31],[1,11,6,2504],[0,11,5,39],[],[49,2524],[2503,2504,511,7],[4,7,2,2514],[6,7,1,2504],[17,7,0,2504],[2504,2554,504,19],[2503,2554,511,2500,544],[23,2501,2,2508],[10,2508,1,2501],[43,2501,0],[],[2,19,4,29],[10,19,1,41],[5,19,0,2648],[2,2500,4,2503],[50,2540,1],[46,2503,0],[1,4,10,2],[0,2,25,23],[0,1,18,15]]),
([w1,w2,w15,w0,w4,w21,w3,w5],[[2510,13,7,31],[2515,13,2505,31],[3,13,19,31],[48,60],[],[1,31,6,13],[0,13,5,39],[],[22,2510,3,7],[4,7,28,2503],[2503,511,7],[6,7,1,2503],[17,7,0,2503],[22,2506,3,2508],[23,2546,4],[2503,511,535],[10,2508,1,2506],[43,2506,0],[23,3,4,22],[2521,3,2503,19],[10,19,1,3],[5,3,0,36],[],[1,4,10,23],[0,4,25,23],[1,2500,6],[0,2503,5],[0,1,18,15]]),
([w1,w2,w15,w0,w4,w3,w20,w5],[[2513,13,7,33],[2515,13,2505,33],[3,13,19,2504],[2,33,4,13],[51,33],[],[0,13,5,33],[],[22,2502,3,7],[4,7,2,2507],[6,7,38,2502],[2538,2604,511,7],[17,7,0,2502],[22,2502,3,2512],[23,2516,2,2515],[10,2725,6],[2504,511,526],[43,2515,0],[2,3,4,22],[10,19,6,3],[2509,45,3],[5,3,0,36],[6,4,10,2],[2500,30,2],[0,2,25,23],[],[0,6,18,2504],[0,2500,5,2504]]),
([w1,w2,w15,w0,w4,w3,w5,w42],[[2513,39,7,16],[2515,39,2505,16],[3,16,19,39],[2,16,4,39],[1,16,6,33],[59,66],[],[],[22,2502,3,7],[4,7,2,2507],[6,7,1,2502],[17,7,5,2502],[2538,2513,511,7],[22,2502,3,2528],[23,2516,2,2515],[10,2550,1,2516],[43,2515,5],[2504,511,516],[2,3,4,22],[10,19,1,3],[5,3,17,36],[2509,3,19],[1,4,10,2],[5,2,25,23],[2500,2,4],[5,1,18,15],[2500,1,2504,6]]),
([w1,w2,w0,w40,w6,w3,w5],[[2510,8,12,2500,5000,31],[2507,3,13,2548,9,12],[2507,2,16,28,12],[2507,500,35,4],[2500,1,12,2507,6,13],[2503,0,12,2528,5,32],[2510,9,8,2500,3,20],[2500,28,44],[],[2500,6,20,1,8],[2500,17,8,0,20],[2509,2,3,2503,578,9],[2509,506,507],[2540,10,9,2507,1,3],[2500,5,3,2507,0,36],[2500,506,505,4,2],[2500,1,30,6,2],[2500,0,2,17,34],[2500,6,4,1,704],[2500,17,4,0,620],[2500,0,1,18,15]]),
([w1,w2,w0,w40,w3,w5,w55],[[2510,14,12,2500,7,31],[2502,3,13,2508,9,12],[2515,34,16,23,12],[2569,1,12,2502,6,13],[2506,46,12,2502,25,32],[2515,500,60,4],[2502,9,8,2508,3,14],[2550,23,14,2506,34,7],[2508,6,7,2502,1,14],[2506,43,14,2502,25,37],[2500,4,14,620],[2506,23,3,47,9],[2506,10,9,1,3],[2506,25,3,52,36],[2506,506,3,4,9],[2506,1,30,6,23],[2506,25,23],[2506,738],[2506,25,1,620],[2506,4,1,620]]),
([w1,w2,w0,w40,w3,w32,w5],[[2510,14,12,2500,7,31],[2502,3,13,2508,9,12],[2515,2,16,23,12],[2569,15,12,2502,10,13],[2546,500,16,4,12],[2506,0,12,2502,5,32],[2502,9,8,2508,3,14],[2550,23,14,2506,2,7],[2508,10,7,2502,38,14],[2508,4,7,2502,704],[2506,17,14,2502,0,37],[2506,2,3,26,9],[2506,10,9,15,3],[2506,506,29,4],[2506,5,3,0,36],[2506,61,58],[2506,810],[2506,0,2,17,23],[],[2506,0,10,18,15],[2506,0,4,25,620]]),
([w1,w2,w0,w4,w91,w3,w5],[[2510,8,12,2500,7,11],[2507,3,13,2508,19,12],[2546,2,11,4,12],[2515,501,507],[2569,1,12,2515,6,13],[2506,0,12,2515,5,32],[2510,9,8,2508,3,7],[2508,4,7,2500,2,8],[],[2508,6,7,2500,1,8],[2506,17,7,2500,0,20],[2506,2,3,4,9],[2506,504,507],[2506,10,19,1,3],[2506,5,3,0,36],[],[2506,1,4,10,2],[2506,0,2,25,34],[2506,507,510],[2506,507,512],[2506,0,1,18,15]]),
([w1,w2,w15,w0,w4,w3,w23,w5],[[2513,13,7,11],[2576,13,2531,11],[3,13,41,11],[2,11,4,13],[1,11,6,13],[2551,16,11],[0,11,5,16],[],[22,2502,3,7],[4,7,2,2527],[6,7,1,2502],[2527,511,7],[17,7,0,2502],[22,2506,3,2501],[23,2501,2,2506],[15,2508,1,2501],[2527,511,694],[43,2501,0],[2,3,4,22],[53,54],[],[5,3,0,36],[1,4,15,2],[2500,30,2],[0,2,25,23],[],[0,1,18,15],[5,2500,0,2527]]),
([w1,w2,w15,w0,w4,w3,w5,w43],[[2572,13,7,11],[2572,13,2521,11],[36,13,2648,11],[2,11,4,13],[1,11,6,13],[0,11,17,16],[2523,13,11],[],[40,2502,36,7],[4,7,2,2507],[6,7,1,2502],[17,7,0,2502],[2538,2521,511,7],[40,2506,36,2501],[23,2501,2,2506],[10,2508,1,2501],[2521,512,0],[2521,511,521],[2,36,4,40],[10,45,1,36],[55,36],[],[1,4,10,2],[0,2,52,23],[2500,2,4],[0,1,2521,15],[2500,10,2527,1]]),
([w1,w2,w15,w0,w4,w3,w5,w55],[[2510,13,7,11],[2515,13,2505,11],[3,13,19,11],[34,11,23,13],[1,11,6,13],[46,11,25,16],[2614,11,13],[],[22,2502,3,7],[23,7,34,2500],[6,7,1,2502],[43,7,25,2502],[2500,7,634],[22,2506,3,2501],[23,2501,34,2506],[10,2508,1,2501],[43,2501,25],[2500,725,509],[23,3,47,22],[10,19,1,3],[25,3,52,36],[2500,3,22],[1,30,10,23],[25,23],[],[25,1,2500,15],[2500,1,10]]),
([w1,w2,w15,w0,w4,w3,w5,w17],[[2510,13,7,11],[2515,13,2505,11],[3,13,19,11],[2,11,4,13],[15,11,2504,13],[2503,11,18],[2504,11,13],[],[22,2502,3,7],[4,7,2,2500],[15,7,2500,707],[2500,7,18],[2500,7,634],[22,2506,3,2501],[23,2501,2,2506],[15,2508,2500,508],[2500,512,18],[2500,509],[2,3,4,22],[2540,19,15],[18,3,2521,36],[2504,19,2527,3],[2500,4,2],[18,2,2500,23],[2500,4,2],[18,15]]),
([w10,w1,w2,w62,w0,w4,w3,w5],[[],[14,2530,2500,7],[],[],[23,2552,4],[1,2552,6,2530],[0,2552,17,2530],[14,13,7,16],[2502,13,2523,536],[41,39],[26,16,4,13],[1,16,6,13],[0,13,5,16],[2530,14,2509,7],[22,24,3,14],[4,14,28,44],[6,7,1,14],[17,14,0,37],[3,2502,2530,536],[23,2530,4],[1,2530,6],[0,2502,17],[23,3,4,22],[10,45,1,3],[5,3,0,36],[1,4,10,23],[0,4,25,23],[0,1,18,15]]),
([w1,w2,w62,w0,w4,w3,w5],[[2510,14,13,2500,7,31],[2530,536],[2530,3,13,2552,41,31],[2500,26,16,2552,4,13],[2552,1,31,2676,6,13],[2503,0,13,2530,5,16],[2530,511,7],[2510,22,24,2552,3,14],[2552,4,14,2500,28,44],[2552,6,7,2500,1,14],[2500,17,14,0,37],[2552,3,536],[2552,23,536,4],[2552,1,510,6,508],[2552,0,512,17,509],[2552,23,3,4,22],[2552,10,29,1,3],[2552,5,3,0,36],[2552,1,4,10,23],[2552,0,4,25,23],[2552,0,1,18,15]]),
([w10,w1,w2,w156,w4,w3,w5],[[],[2530,14,49,2523,7],[],[2530,23,29,4],[2530,1,29,6,626],[2530,0,29,17,863],[2523,14,13,7,16],[2530,3,13,2635,41,39],[2635,26,16,4,13],[2530,1,16,2523,6,13],[2523,0,13,5,16],[2556,22,24,3,14],[2530,4,14,2567,28,20],[2530,6,7,2523,1,14],[2523,17,14,0,37],[2530,23,3,4,22],[2530,10,45,1,3],[2530,5,3,0,36],[2530,1,4,10,23],[2530,0,4,25,23],[2530,0,1,18,15]]),
([w74,w1,w2,w0,w4,w6,w3,w5],[[],[8,2538,2512,502],[],[2,2500,2512,505],[],[1,2500,2512,621],[0,2500,2512,534],[8,13,2507,16],[3,13,21,27],[2,27,28,13],[2513,27,2502,13],[1,16,6,13],[0,13,5,16],[21,8,3,20],[28,44],[],[6,20,1,8],[17,8,0,20],[2,3,2509,22],[2502,21,2512,3],[10,45,1,3],[5,3,0,21],[],[1,30,10,2],[0,2,25,34],[6,2502,1],[17,2512,0],[0,1,18,15]]),
([w10,w9,w2,w0,w4,w6,w3,w5],[[13,27,2507,507],[8,27,2507,2532,503],[],[2,27,2507,35],[2513,27,2507,35],[1,35,6,27],[0,27,17,35],[8,13,2507,16],[3,13,41,39],[2,16,28,13],[],[1,16,10,13],[0,13,5,16],[22,8,3,20],[28,44],[],[6,20,1,8],[17,8,0,20],[2,3,2509,22],[2509,3],[10,45,1,3],[5,3,0,36],[],[1,30,10,2],[0,2,25,34],[6,2507,1],[17,2513,0],[0,1,18,15]]),
([w1,w2,w29,w0,w11,w4,w3,w5],[[2562,31,2505],[2562,27,2505,11],[41,2511],[],[2,11,28,31],[1,11,6,27],[0,11,5,35],[],[9,2511,19],[2551,2511,519,858],[28,2501,2511],[6,2546,1,2529],[17,2501,0,2529],[21,2535,19,2501],[2551,2511,519,544],[26,2501,2,2511],[6,2508,1,2529],[17,2501,0,2529],[],[2,19,26,9],[10,19,1,21],[5,19,0,21],[2,2500,28,2551],[50,2540,1],[46,2551,0],[1,30,10,2],[0,2,25,34],[0,1,18,15]]),
([w1,w2,w0,w11,w14,w3,w5],[[2524,8,12,24,11],[2535,506],[],[2514,2,27,4,12],[2524,1,12,6,27],[2524,0,12,5,32],[2524,9,8,29,20],[2524,666,24],[2524,4,24,2511,2,8],[2524,6,24,1,8],[2524,17,8,0,24],[],[2535,2,21,2518,4,9],[2585,10,9,2518,1,21],[2524,5,9,2518,0,21],[2511,2,4,550],[2524,50,833,1,550],[2524,46,764,0,550],[2610,6,4,2535,1,2],[2524,5,2,2641,0,23],[2524,0,1,18,15]]),
([w1,w2,w0,w11,w163,w4,w3,w5],[[20,12,2583,11],[41,39],[],[2562,27,2508,12],[2,11,28,12],[1,12,6,27],[0,12,5,32],[9,20,19],[2511,20],[],[28,44],[6,20,1,2636],[17,2501,0,20],[],[2535,21,2501,19],[2,19,2518,9],[10,19,1,21],[5,19,0,21],[2511,666],[2,2500,28,2511],[50,2540,1],[46,2511,0],[2511,584,2],[6,2508,1,2529],[17,2501,0,2529],[1,30,10,2],[0,2,25,34],[0,1,18,15]]),
([w1,w28,w2,w0,w148,w4,w3,w5],[[2537,12,2505,11],[8,12,2505,11],[41,39],[2614,11,2504,12],[2,11,48,12],[1,12,6,27],[0,12,5,32],[],[9,2602,19,2501],[2503,2501,502,2511],[2,2501,48,2511],[6,2508,1,2516],[17,2501,0,2516],[9,8,19,20],[2503,8,2511,20],[2504,2501,855,2],[6,20,1,8],[17,8,0,20],[2511,19,9],[2,19,2518,9],[10,19,1,21],[5,19,0,21],[],[1,2677,10,2503],[0,2503,25],[1,30,10,2],[0,2,25,34],[0,1,18,15]]),
([w1,w2,w0,w31,w11,w4,w3,w5],[[8,12,2583,11],[41,39],[2562,27,2508,12],[],[2,11,28,12],[1,12,6,27],[0,12,5,32],[9,8,19,20],[2504,8,2511,20],[2511,8,20],[28,44],[6,20,1,8],[17,8,0,20],[2535,21,2501,19],[],[2,19,2518,9],[10,19,1,21],[5,19,0,21],[],[2,2501,28,2511],[6,2508,1,2529],[17,2501,0,2529],[2,2511,28],[50,2578,1],[46,2511,0],[1,30,10,2],[0,2,25,34],[0,1,18,15]]),
([w1,w2,w0,w31,w4,w6,w3,w5],[[8,12,2514,11],[41,39],[2507,27,2514,12],[2,11,28,12],[2514,27,12],[1,12,6,27],[0,12,5,32],[9,8,19,20],[2503,8,2500,20],[28,44],[],[6,20,1,8],[17,8,0,20],[2509,21,2511,19],[2,19,2511,9],[2511,21,19],[10,19,1,21],[5,19,0,21],[2,2500,28,2503],[],[6,2540,1],[17,2503,0],[],[1,30,10,2],[0,2,25,34],[6,2578,1],[17,2511,0],[0,1,18,15]]),
([w1,w2,w0,w31,w4,w3,w5],[[2537,8,12,2514,551,11],[2522,41,39],[2514,531,27,504,12],[2511,2,11,2514,28,12],[2598,1,12,2514,6,27],[2511,0,12,2514,5,32],[2511,9,8,19,20],[2511,505,8,502,20],[2511,28,44],[2514,6,20,2548,1,8],[2511,17,8,0,20],[2511,569,21,501,19],[2511,2,19,550,9],[2578,10,19,2511,1,21],[2511,5,19,0,21],[2511,2,502,28,505],[2688,6,510,2548,1,508],[2511,17,512,0,509],[2511,1,30,2548,10,2],[2511,0,2,25,34],[2511,0,1,18,15]]),
([w1,w2,w0,w11,w4,w6,w3,w5,w17],[[12,11],[41],[],[11,12],[27,12],[12,27],[12,32],[12,32],[9,19],[8,20],[28],[],[15,8],[8,18],[2514,8],[],[19,9],[21,19],[19,21],[19,21],[19,21],[2,28],[2501],[2540],[2503],[2522],[],[30,2],[2,34],[2511,2],[2508,15],[2501,18],[2508,2529],[18]]),
([w1,w2,w0,w154,w4,w3,w5],[[2504,14,12,42,11],[2535,41,39],[2529,523,12,553],[2529,2,11,4,12],[2529,1,12,38,27],[2529,0,12,5,32],[2524,9,8,19,14],[2504,693],[2529,4,14,2548,2,8],[2504,38,42],[2504,17,14,0,37],[2585,630,9,553],[2529,2,19,2518,4,9],[2504,38,19,2529,1,21],[2529,5,19,2518,0,21],[2529,2,502,23,507],[2529,50,693,1],[2529,17,512,0,509],[2529,1,4,38,2],[2529,0,2,25,23],[2529,0,1,18,553]]),
([w1,w2,w0,w83,w11,w4,w3,w5],[[14,12,7,11],[41,39],[2508,12,2505,32],[],[2,11,4,12],[15,12,51,27],[46,12,18,32],[9,8,19,14],[2621,7,2529,14],[2504,8,14],[4,14,2,8],[15,7,50,14],[2501,14,18],[2501,19,21],[],[2,19,4,9],[50,19,15,21],[18,19,55,21],[],[2,2501,23],[50,2501,15],[46,2501,18],[2,2501,4],[50,2501,15],[46,2501,18],[2582,4,2],[18,2,46,23],[18,15]]),
([w1,w2,w0,w83,w4,w3,w5],[[2504,14,12,7,11],[2553,41,39],[2508,677,12,2505,541],[2501,2,11,2508,4,12],[2541,15,12,2505,51,27],[2501,46,12,2505,18,32],[2524,9,8,19,14],[2621,505,7,2529,503,14],[2501,4,14,2522,2,8],[2508,15,7,2529,50,14],[2501,654,18],[2501,676,19,541],[2501,2,19,4,9],[2501,50,19,15,21],[2501,18,19,55,21],[2501,2,502,23,507],[2501,50,654],[2501,46,654,18],[2501,824,15],[2501,18,2,46,23],[2501,18,15]]),
([w1,w2,w29,w0,w4,w3,w5,w42],[[2513,35,2505,16],[2513,35,2505,16],[3,16,19,35],[2,16,28,35],[1,16,6,33],[59,63],[],[],[9,2533,3,2512],[28,2516,2512],[6,2525,1,2516],[17,2515,5,2516],[2538,2512,519,659],[21,2502,3,2528],[26,2516,2,2528],[6,2550,1,2516],[17,2515,5,2516],[2512,519,516],[2,3,26,9],[10,19,1,3],[5,3,17,21],[2523,3,19],[1,30,10,2],[5,2,25,34],[2500,2,28],[5,1,18,15],[2500,1,2512,6]]),
([w19,w1,w2,w0,w14,w3,w5],[[],[2525,8,569,856],[2525,21,569,550,9],[],[2525,1,557,10,552],[2525,0,555,25,582],[2549,8,27,24,11],[2522,22,16,9,11],[2525,2,27,2514,48,11],[2525,1,11,2549,6,27],[2549,0,11,5,16],[2533,9,8,2511,29,20],[2511,26,24,2,8],[2525,6,24,2549,1,8],[2549,17,8,0,24],[2525,2,21,26,9],[2525,10,9,1,21],[2525,5,9,0,21],[2525,6,30,1,2],[2525,5,2,0,34],[2525,0,1,18,15]]),
([w1,w2,w0,w21,w14,w3,w5],[[2510,8,12,2524,24,31],[2535,22,13,9,12],[],[2514,48,35],[2564,1,12,2524,6,13],[2503,0,12,2543,5,32],[2510,9,8,2524,29,20],[2503,717,8],[2503,4,24,28,8],[2503,6,24,1,8],[2503,17,8,0,24],[2535,506,507],[2535,23,21,2503,4,9],[2585,10,9,2574,1,21],[2503,5,9,2574,0,21],[2503,717],[2503,1,557,6,552],[2503,0,555,5,582],[2503,6,4,1,23],[2503,5,4,0,23],[2503,0,1,18,15]]),
([w1,w2,w0,w14,w3,w32,w5],[[2510,8,12,2563,24,11],[2502,22,13,2535,9,12],[2525,2,27,2503,23,12],[2542,15,12,10,13],[2525,669,552],[2503,0,12,2502,5,32],[2502,9,8,2509,29,20],[2503,23,24,2,8],[2550,10,24,2502,38,8],[2550,585,8],[2503,17,8,0,24],[2502,2,21,26,9],[2502,10,9,15,21],[2502,506,29,552],[2502,5,9,0,21],[2502,557,10],[2502,557],[2502,5,2,0,23],[],[2502,0,10,18,15],[2502,0,555,25,582]]),
([w59,w1,w2,w0,w4,w14,w3,w5],[[],[8,2502,2525,2511,569],[21,2502,9,2550],[2525,569,505],[],[1,2542,10],[0,2502,25],[8,27,24,16],[22,16,9,27],[2525,27,2514,35],[2514,35],[1,16,6,27],[0,27,5,16],[9,8,29,20],[2525,24,2514,8],[2514,24,8],[6,24,1,8],[17,8,0,24],[2525,21,9],[2525,21,9],[10,9,1,21],[5,9,0,21],[],[1,2525,10],[0,2525,25],[6,2525,1],[5,2516,0],[0,1,18,15]]),
([w1,w2,w29,w0,w4,w3,w5,w43],[[2572,31,2573],[2572,27,2521,11],[36,16,21,11],[2,11,28,31],[1,11,6,27],[0,11,17,16],[2523,2544,500,11],[],[21,2533,36,2501],[28,2501,2544],[6,2546,1,2516],[17,2501,0,2516],[2538,2544,519,659],[21,2502,36,2501],[26,2501,2,2544],[6,2508,1,2516],[17,2501,0,2516],[2512,2544,509],[2,21,26,40],[10,45,1,21],[55,21],[],[1,30,10,2],[0,2,52,34],[2500,2,26],[0,1,2544,15],[2500,10,2527,1]]),
([w59,w1,w2,w0,w14,w3,w5],[[],[2525,8,519],[2525,21,506,9,550],[],[2525,1,557,10,552],[2525,0,555,25,582],[2549,8,27,24,16],[2522,22,16,9,27],[2514,48,35],[2525,1,16,2549,6,27],[2549,0,27,5,16],[2533,9,8,2514,29,20],[2514,26,24,2,8],[2525,6,24,2549,1,8],[2549,17,8,0,24],[2525,2,21,26,9],[2525,10,9,1,21],[2525,5,9,0,21],[2525,6,30,1,2],[2525,5,2,0,34],[2525,0,1,18,15]]),
([w1,w2,w0,w14,w167,w3,w5],[[2510,8,12,2524,24,11],[2535,22,13,9,12],[2514,48,35],[],[2564,1,12,2524,6,13],[2503,0,12,2543,5,32],[2510,9,8,2524,29,20],[2503,4,24,28,8],[2503,562,8],[2503,6,24,1,8],[2503,17,8,0,24],[2535,23,21,2503,4,9],[2535,506,507],[2585,10,9,2574,1,21],[2503,5,9,2574,0,21],[],[2503,6,4,1,23],[2503,5,4,0,23],[2503,507,557],[2503,724,0],[2503,0,1,18,15]]),
([w1,w2,w0,w14,w3,w20,w5],[[2520,8,13,2524,24,33],[2502,22,13,2524,9,27],[2549,2,27,2524,4,13],[2542,51,33],[],[2520,0,13,5,33],[2502,9,8,2524,29,20],[2520,4,24,2,8],[2618,6,24,38,8],[2520,646,8],[2520,17,8,0,24],[2502,2,21,4,9],[2502,10,9,6,21],[2502,506,552],[2502,5,9,0,21],[2502,6,4,10,2],[2502,30,552],[2502,5,2,0,23],[],[2502,0,6,18,552],[2502,0,555,5,582]]),
([w1,w2,w0,w14,w3,w23,w5],[[2520,8,12,2521,24,11],[2502,22,13,2518,21,12],[2525,2,27,2574,4,12],[2542,1,12,6,13],[2542,607,552],[2520,0,12,5,32],[2502,21,8,2521,56,20],[2520,4,24,2,8],[2550,6,24,2502,1,8],[2602,557,552],[2520,17,8,0,24],[2502,2,21,4,22],[2502,53,73],[],[2502,5,21,0],[2502,6,4,1,2],[2502,607,552],[2502,5,2,0,23],[],[2502,0,1,18,15],[2502,5,555,0,582]]),
([w1,w2,w0,w14,w3,w175,w5],[[2510,8,12,2563,24,11],[2502,22,13,2535,9,12],[2525,2,27,2503,23,12],[2542,1,12,10,13],[2525,16,552],[2503,0,12,2502,5,32],[2502,9,8,2509,29,20],[2503,23,24,2,8],[2550,10,24,2502,1,8],[2503,585,8],[2503,17,8,0,24],[2502,2,21,26,9],[2502,10,9,1,21],[2502,506,62,552],[2502,5,9,0,21],[2502,557],[],[2502,5,2,0,23],[],[2502,0,1,18,15],[2502,5,555,0,582]]),
([w1,w2,w50,w0,w4,w3,w23,w5],[[8,31,7],[],[22,2588,21,11],[2,11,4,31],[1,11,6,2588],[2531,607,11],[0,11,5,2616],[2580,8,2531,7],[21,8,41,7],[4,7,2,8],[6,7,1,8],[2504,24,7],[17,7,0,24],[22,2506,21,2501],[2,2501,4,2506],[15,2569,1],[2531,607,542],[46,2501,0],[2,21,4,22],[53,54],[],[5,21,0],[1,4,15,2],[2505,30,2],[0,2,25,23],[],[0,1,18,15],[5,2505,0,2531]]),
([w1,w2,w131,w0,w4,w3,w5],[[2549,8,31,24],[2533,519],[2575,22,16,9,11],[2533,2,11,2514,48,31],[2533,1,11,2549,6,27],[2549,0,11,5,16],[2533,583],[2533,9,8,2511,29,20],[2511,26,24,2,8],[2533,6,24,2549,1,8],[2549,17,8,0,24],[2533,21,583],[2533,2,583,519],[2533,6,510,1,508],[2533,5,512,0,509],[2533,2,21,26,9],[2533,10,9,1,21],[2533,5,9,0,21],[2533,1,30,10,2],[2533,0,2,25,34],[2533,0,1,18,15]]),
([w1,w2,w0,w84,w4,w21,w3,w5],[[20,12,7,31],[3,13,19,12],[2515,13,2508,12],[48,35],[],[1,12,6,13],[0,12,5,32],[49,20],[],[4,7,28,20],[2504,44],[6,7,1,2504],[17,7,0,20],[2506,2508,504,3],[23,3,4,29],[2508,3,19],[10,19,1,3],[5,3,0,36],[23,2508,4],[2508,535],[10,2508,1],[43,2506,0],[],[1,4,10,23],[0,4,25,23],[1,2508,6],[0,2508,5],[0,1,18,15]]),
([w38,w1,w2,w0,w155,w4,w3,w5],[[],[14,2537,7,2500],[3,2530,19,2501],[2515,2501,502,2504,2508],[23,2501,28,2508],[1,2541,6,2516],[0,2501,5,2516],[14,13,7,2500],[3,13,19,39],[2515,13,2504,39],[2559,2501,641,23],[1,39,6,13],[0,13,5,39],[49,20],[2504,14,2514,20],[23,14,28,20],[6,7,1,14],[17,14,0,37],[2514,3,2539,29],[23,3,2539,29],[10,19,1,3],[5,3,0,36],[],[1,2504,15,2515],[0,2515,25],[1,58,10],[0,23,25],[0,1,18,15]]),
([w1,w2,w0,w84,w4,w3,w5],[[2504,20,12,7,11],[2509,3,13,2508,19,12],[2504,511,13,535,12],[2546,2,11,4,12],[2508,1,12,2504,6,13],[2508,0,12,2528,5,32],[2524,49,20],[],[2508,4,7,2500,2,20],[2508,6,7,2500,1,503],[2500,17,7,0,20],[2508,504,506,3],[2508,2,3,4,29],[2508,10,19,1,3],[2508,5,3,0,36],[2508,23,502,2,507],[2508,10,510,1,508],[2508,43,512,0,509],[2508,1,4,10,2],[2508,0,2,25,23],[2508,0,1,18,15]]),
([w38,w1,w2,w0,w4,w6,w3,w5],[[],[8,2510,2507,503],[3,2507,2511,19],[2,2500,28,2503],[2513,2520,531,2515,2500,507],[1,2500,6,2512],[0,2503,5,2528],[8,13,2507,2500,503],[3,13,19,39],[2,2500,28,13],[2513,2507,500,13],[1,39,6,13],[0,13,5,39],[22,8,3,20],[28,44],[],[6,20,1,8],[17,8,0,20],[2,3,2567,22],[2567,56],[10,19,1,3],[5,3,0,36],[],[1,30,10,2],[0,2,25,34],[6,2515,1,2513],[17,2515,0,2513],[0,1,18,15]]),
([w1,w2,w0,w54,w13,w4,w3,w5],[[14,12,7,31],[3,13,19,12],[2504,13,12],[2504,13,12],[48,35],[1,12,6,13],[0,12,5,32],[49,20],[2504,14,7],[],[4,14,28,20],[6,7,1,14],[17,14,0,37],[2508,3,19],[],[23,3,4,29],[10,19,1,3],[5,3,0,36],[],[23,2501,4,2508],[1,2541,6],[0,2501,5],[23,2508,4],[10,2508,1],[43,2508,0],[1,4,10,23],[0,4,25,23],[0,1,18,15]]),
([w1,w2,w0,w54,w4,w3,w5],[[2504,14,12,7,31],[2539,3,13,19,12],[2504,511,13,502,12],[2546,48,35],[2508,1,12,2504,6,13],[2508,0,12,2504,5,32],[2524,49,20],[2504,531,14,506,7],[2508,4,14,2514,28,20],[2508,6,7,2504,1,14],[2504,17,14,0,37],[2508,568,3,505,19],[2508,23,3,4,29],[2508,10,19,1,3],[2508,5,3,0,36],[2508,23,502,4,500],[2508,1,510,6,508],[2508,0,512,5,509],[2508,1,4,10,23],[2508,0,4,25,23],[2508,0,1,18,15]]),
([w1,w2,w0,w85,w13,w4,w3,w5],[[14,13,7,33],[3,13,19,27],[2504,13,27],[2504,13,27],[2,27,4,13],[51,33],[0,13,5,33],[49,20],[2538,20,14],[],[4,14,2,20],[6,7,38,14],[17,14,0,37],[2509,45,3],[],[2,3,4,29],[10,19,6,3],[5,3,0,36],[],[23,2501,2],[10,2501,6,2512],[0,2501,5,2528],[23,2512,2],[10,2512,6],[43,2512,0],[6,4,10,2],[0,2,25,23],[0,6,18,2512]]),
([w1,w2,w0,w85,w4,w3,w5],[[2504,14,13,7,33],[2509,3,13,2504,19,27],[2504,698],[2512,2,27,2504,4,13],[2504,51,33],[2504,0,13,5,33],[2524,49,20],[2512,523,20,522],[2512,4,14,2,20],[2512,6,7,38,14],[2512,17,14,0,37],[2509,517,45,522],[2512,2,3,2656,4,29],[2504,10,19,2512,6,3],[2512,5,3,2509,0,36],[2512,23,502,2,507],[2512,10,698,6],[2512,0,512,5,509],[2512,6,4,10,2],[2512,0,2,25,23],[2512,0,6,18,522]]),
([w1,w2,w0,w86,w13,w4,w3,w5],[[14,13,7,16],[3,13,19,32],[2504,13,32],[2515,13,2528,32],[2,16,4,13],[1,32,6,13],[59,13,32],[49,20],[2538,14,7],[],[4,14,2,20],[6,7,1,14],[17,14,5,37],[2596,3,19],[],[2,3,4,29],[10,19,1,3],[5,3,17,36],[],[2,2501,4],[1,2501,6,2528],[43,2501,5,2528],[23,2528,2],[10,2528,1],[43,2515,5],[1,4,10,2],[5,2,25,23],[5,1,18,15]]),
([w1,w2,w0,w86,w4,w3,w5],[[2543,14,13,2504,7,16],[2513,3,13,2504,19,32],[2515,686],[2515,2,16,4,13],[2515,1,32,6,13],[2515,59,13,32],[2543,22,8,2528,3,14],[2528,546,14,518],[2528,4,14,2,8],[2528,6,7,1,14],[2515,17,14,2528,5,37],[2513,589,3,2528,518],[2512,2,3,2515,4,22],[2629,10,19,2576,1,3],[2515,5,3,2572,17,36],[2515,2,502,4,507],[2515,1,510,6,508],[2515,43,686,5],[2515,1,4,10,2],[2515,5,2,25,23],[2515,5,1,18,15]]),
([w9,w1,w2,w0,w13,w4,w3,w5],[[],[14,2504,2559,2500,554],[3,2512,19,2501],[2513,2561,531,2559,554],[2,2501,28,2511],[1,2501,10,2512],[0,2501,5,2528],[14,27,2559,2532,503],[3,2509,19,27],[2513,2559,500,27],[2,27,28,35],[1,35,6,27],[0,27,5,35],[49,20],[],[28,14,20],[6,20,1,14],[17,14,0,37],[],[2,3,26,29],[10,19,1,3],[5,3,0,36],[28,2514],[10,2559,1],[43,2513,0],[1,30,10,2],[0,2,25,34],[0,1,18,15]]),
([w47,w1,w2,w0,w13,w4,w3,w5],[[],[14,2504,533],[3,2538,19,2501],[2547,2504,835],[2,2501,23,2548],[1,2541,38,2538],[0,2501,5,2538],[14,12,2504,31],[3,39,19],[2513,39,2529],[2,35,4],[1,12,38,57],[0,12,5,32],[49,20],[],[4,14,2,20],[15,20,1,14],[17,14,0,37],[],[2,3,4,29],[38,19,1,3],[5,3,0,36],[23,2529,2,2547],[38,2695],[43,2547,0],[1,4,15,2],[0,2,25,23],[0,1,18,15]]),
([w1,w2,w0,w157,w4,w21,w3,w5],[[14,12,7,31],[41,13,12],[2515,13,2508,12],[48,35],[],[1,12,6,13],[0,12,5,32],[49,20],[2503,2508,562,14],[4,14,28,20],[2504,14,7],[6,7,1,14],[17,14,0,37],[],[23,19,4,29],[2508,41],[10,19,1,41],[5,19,0,2508],[23,2508,4],[2508,584],[10,2508,1],[43,2506,0],[],[1,4,10,23],[0,4,25,23],[1,2541,6],[0,2501,5],[0,1,18,15]]),
([w1,w2,w0,w160,w4,w3,w5],[[2561,14,12,2500,7,11],[2509,3,13,2501,19,12],[2501,500,11,504,12],[2501,34,11,2508,23,12],[2541,1,12,2512,6,13],[2501,46,12,2528,25,32],[2509,21,20,3],[2501,679,14,2500,518],[2501,23,14,2500,28,20],[2508,6,7,2500,1,14],[2501,43,14,2500,25,37],[2501,732,3,518],[2501,23,3,47,29],[2501,10,19,1,3],[2501,25,3,52,21],[2501,23,685],[2501,1,510,15,508],[2501,43,685,25],[2501,1,30,10,23],[2501,25,23],[2501,25,1,518]]),
([w48,w1,w2,w0,w13,w4,w3,w5],[[],[14,2501,2508,2500,503],[3,2508,41],[2508,500,501],[2,2501,23,2508],[1,2541,2508,521],[0,2501,18],[14,12,7,11],[3,2508,12],[2515,2508,500,12],[2,11,4,12],[1,12,51,2631],[0,12,18,32],[49,20],[],[4,14,2,20],[15,7,1,14],[2655,14,0,37],[],[2,3,4,29],[50,19,1,3],[18,3,0,36],[23,2508,2],[2508,834,1],[2508,766,0],[1,4,15,2],[0,2,46,23],[0,1,18,15]]),
([w1,w2,w0,w87,w13,w4,w3,w5],[[14,12,7,11],[3,13,19,12],[2508,12,2528,32],[2504,13,12],[2,11,4,12],[15,12,10,13],[2501,12,18],[49,20],[2500,7,14],[],[4,14,2,20],[10,7,38,14],[43,14,18,37],[2501,19,3],[],[2,3,4,29],[10,19,15,3],[18,3,2501,36],[],[4,2501,2],[10,2501,15],[43,2501,18],[23,2501,2],[10,2501,15],[43,2501,18],[2582,4,2],[18,2,43,23],[18,10,15]]),
([w1,w2,w0,w87,w4,w3,w5],[[2504,14,12,7,11],[2509,3,13,2501,19,12],[2508,500,12,2528,504,32],[2501,2,11,2508,4,12],[2541,15,12,2512,10,13],[2501,651,18],[2524,9,20,3],[2500,650,7,518],[2501,4,14,2500,2,20],[2508,10,7,2500,38,14],[2501,43,14,2500,18,37],[2501,676,19,518],[2501,2,3,4,9],[2501,10,19,15,3],[2501,18,3,518],[2501,4,502,2,507],[2501,10,651],[2501,43,651,18],[2501,836,10],[2501,18,2,43,23],[2501,18,10,15]]),
([w34,w1,w2,w0,w4,w6,w3,w5],[[],[8,2510,2507,503],[3,2507,2511,21],[2,2500,2507,507],[2513,2520,500,2590,2500,507],[1,2500,6,2512],[0,2503,17,2544],[8,13,2507,570],[3,13,21,2511],[2,2544,28,13],[2513,2507,500,13],[1,2603,6,13],[0,13,17,66],[21,8,3,20],[28,44],[],[6,20,1,8],[17,8,0,20],[2,3,2522,22],[2535,21,2513,3],[10,45,1,3],[46,3,0,21],[],[1,30,10,2],[0,2,46,34],[6,2590,1],[17,2513,0],[0,1,2658,15]]),
([w1,w2,w0,w4,w66,w6,w3,w5],[[8,13,2507,33],[3,13,19,27],[2,27,28,13],[2507,27,13],[2507,27,13],[51,33],[0,13,5,33],[9,8,3,20],[28,44],[2538,20,8],[],[6,20,38,8],[17,8,0,20],[2,3,2509,9],[2633,21,3],[2509,21,3],[10,19,6,3],[5,3,0,21],[2500,30,2],[],[6,30,10,2],[0,2,25,34],[],[6,2500,10,2512],[0,2500,5,2528],[6,2512,10],[17,2512,0],[0,6,18,2692]]),
([w1,w2,w0,w4,w66,w3,w5],[[2520,8,13,2514,551,33],[2507,3,13,2514,19,27],[2512,2,27,2574,28,13],[2507,696],[2603,51,33,2512],[2520,0,13,5,33],[2520,9,8,2512,3,20],[2512,28,44],[2512,523,20,524],[2512,6,20,38,8],[2512,17,8,0,20],[2512,2,3,861,9],[2633,506,21,501,3],[2728,10,19,6,3],[2512,5,3,2544,0,21],[2512,556,30,524],[2512,6,30,10,2],[2512,0,2,25,34],[2512,6,696,10],[2512,0,512,5,509],[2512,0,6,18,524]]),
([w1,w2,w139,w0,w4,w3,w5],[[2510,500,11],[2505,509,13,516,11],[2509,3,13,2505,19,11],[2505,2,11,4,13],[2505,1,11,6,13],[2505,0,11,5,16],[],[2510,21,24,2500,3,7],[2505,4,7,2500,2,503],[2505,6,7,2500,1,42],[2500,17,7,0,24],[2521,22,511,3,521],[2505,23,502,507],[2505,10,510,1,508],[2505,563,0],[2505,2,3,2503,4,22],[2555,10,19,2531,1,3],[2505,5,3,2521,0,21],[2505,1,4,10,2],[2505,0,2,25,23],[2505,0,1,18,15]]),
([w1,w2,w0,w158,w4,w3,w5],[[2504,14,13,7,11],[2509,3,13,2501,19,11],[2504,511,13,526,11],[2501,2,11,2504,4,13],[2541,1,11,2512,6,13],[2501,0,11,2512,5,16],[2524,49,506],[],[2501,4,14,2500,2,503],[2626,6,7,2500,1,14],[2501,17,14,2500,0,37],[2501,508,522],[2501,2,3,4,29],[2501,10,19,1,3],[2501,5,3,0,36],[2501,23,502,2,507],[2501,10,809,1],[2501,43,512,0,509],[2501,1,4,10,2],[2501,0,2,25,23],[2501,0,1,18,522]]),
([w1,w2,w138,w0,w4,w3,w5],[[2547,500,11],[2505,508,39,516,11],[2523,3,16,2505,19,11],[2505,2,11,4,31],[2505,1,11,6,33],[2505,0,11,5,16],[],[2547,21,42,2500,3,7],[2505,4,7,2500,2,503],[2505,6,7,2500,1,42],[2500,17,7,0,42],[2521,22,511,3,694],[2505,26,502,2,507],[2505,15,574,1],[2505,43,512,0,509],[2505,2,3,2564,4,22],[2555,38,19,2531,1,3],[2505,5,3,2521,0,21],[2505,1,4,15,2],[2505,0,2,25,23],[2505,0,1,18,15]]),
([w1,w2,w0,w159,w4,w3,w5],[[2510,37,13,2500,7,11],[2509,3,13,2501,19,11],[2504,511,13,516,11],[2501,2,11,2508,4,13],[2541,1,11,2512,6,13],[2501,0,11,2528,5,32],[2510,22,20,2501,3],[],[2501,4,7,2500,2,20],[2508,6,7,2500,1,37],[2501,17,7,2500,0,37],[2501,509,22,521,3],[2501,2,3,4,22],[2501,10,19,1,3],[2501,5,3,0,36],[2501,23,502,2,507],[2501,10,510,1,508],[2501,43,739,0],[2501,1,4,10,2],[2501,0,2,25,23],[2501,0,1,18,15]]),
([w76,w1,w2,w0,w4,w6,w3,w5],[[],[8,2538,2507,503],[3,2507,2511,21],[2,2500,28],[2542,2512,500,2500,507],[1,2500,6,2512],[0,2500,17,2512],[8,39,2507,16],[3,16,21,39],[2,16,28,39],[2513,2507,500,16],[1,16,6,33],[0,2580,5,16],[21,8,3,20],[28,44],[],[6,20,1,8],[17,8,0,20],[2,3,2522,22],[2542,21,2576,3],[50,45,1,3],[5,3,0,21],[],[1,30,15,2],[0,2,25,34],[6,2542,1],[17,2576,0,2542],[0,1,18,15]]),
([w1,w2,w0,w4,w89,w6,w3,w5],[[8,12,2527,11],[3,13,21,12],[2,11,28,12],[2512,27,2500,12],[2507,27,12],[1,12,6,13],[0,12,5,32],[21,8,3,20],[28,44],[2527,20],[],[6,20,1,8],[17,8,0,20],[2,3,2509,22],[2509,21,3],[2502,21,2527,3],[53,54],[5,3,0,21],[2500,30,2],[],[1,30,15,2],[0,2,25,34],[],[6,2500,1,2527],[5,2500,0,2527],[6,2502,1],[17,2527,0],[0,1,18,15]]),
([w1,w2,w0,w4,w89,w3,w5],[[2520,8,12,2527,24,11],[2502,3,13,2712,21,12],[2525,2,11,2580,28,12],[2542,500,27,504,12],[2542,1,12,6,13],[2580,0,12,2502,5,32],[2502,21,8,2527,3,20],[2550,28,24,2527,8],[2602,630,24,2527,524],[2550,6,24,2502,1,8],[2527,17,8,0,24],[2502,2,3,550,22],[2502,697],[2502,53,54],[2502,5,3,0,21],[2502,812,30,524],[2502,1,30,15,2],[2502,0,2,25,34],[2502,6,697,1],[2502,5,512,0,509],[2502,0,1,18,15]]),
([w9,w1,w29,w0,w4,w6,w3,w5],[[],[],[3,2512,19,2511],[2,2500,28,2507],[],[1,2500,10,2512],[0,2507,5],[2507,2532,503],[3,2507,27],[2,27,28,35],[2507,35],[1,35,6,27],[0,27,5,35],[21,8,3,20],[2514,44],[],[6,20,1,8],[17,8,0,20],[2,3,2526,9],[2526,21,3],[10,19,1,3],[5,3,0,21],[],[1,30,10,2],[0,2,25,34],[6,2507,1],[17,2513,0],[0,1,18,15]]),
([w1,w2,w0,w151,w4,w6,w3,w5],[[8,12,2583,11],[41,39],[],[2,11,28,12],[2514,35],[1,12,6,2509],[0,12,5,32],[9,8,19,20],[2503,8,2500,20],[28,44],[],[6,20,1,8],[17,8,0,20],[2509,2514,507,19],[2,19,2522,9],[2535,21,2508,19],[10,19,1,21],[5,19,0,21],[2,2500,28,2503],[2514,535],[50,2540,1],[46,2503,0],[],[1,30,10,2],[0,2,25,34],[6,2508,1,2535],[17,2508,0,2535],[0,1,18,15]]),
([w9,w1,w2,w0,w4,w41,w3,w5],[[],[8,2510,2507,2500,535],[3,2502,19,2508],[2,2546,28,2503],[],[1,2569,10,2502],[0,2506,5,2502],[8,35,2505,2532,551],[3,2507,35],[2,35,28],[],[1,35,6,2659],[0,2607,5,35],[9,8,3,20],[28,44],[],[6,20,1,8],[17,8,0,20],[2,3,2522,9],[2522,3],[10,19,1,3],[5,3,0,21],[],[1,30,10,2],[0,2,25,34],[2507,558,1],[2507,566,0],[0,1,18,15]]),
([w9,w1,w2,w35,w0,w4,w3,w5],[[],[8,2537,2526,569],[2513,2502,506,2514,2511],[21,2502,56,2511],[2,2525,28,2511],[1,2542,10],[0,2511,5,2502],[8,27,2522,2526,5000],[2513,27,2514,35],[2507,2509,21,27],[2,27,28,35],[1,35,6,27],[0,27,5,35],[2563,8,2514,20],[21,8,56,20],[28,44],[6,20,1,8],[17,8,0,20],[],[2,2514,2526,519],[6,2514,1,2513],[5,2513,0,2572],[2,21,2526],[10,62,1,21],[5,21,0],[1,30,10,2],[0,2,25,34],[0,1,18,15]]),
([w9,w1,w2,w0,w4,w171,w3,w5],[[],[14,2510,2513,2500,554],[3,2512,19,2501],[2,2501,28,2503],[],[1,2501,10,2512],[0,2501,5,2528],[14,27,2513,2532,503],[3,2513,19,27],[2,27,28,35],[2513,500,27],[1,35,6,27],[0,27,5,35],[9,8,3,14],[28,14,8],[],[6,20,1,14],[17,14,0,37],[2,3,26,9],[],[10,19,1,3],[5,3,0,36],[],[1,30,10,2],[0,2,25,34],[2513,558,1],[2513,566,0],[0,1,18,15]]),
([w9,w1,w2,w0,w4,w6,w3,w5],[[],[8,2510,2507,2500,502],[3,2512,19,2511],[2,2500,28,2503],[],[1,2500,10,2512],[0,2503,5,2528],[8,27,2507,2532,503],[3,2507,27],[2,27,28,35],[2507,35],[1,35,6,27],[0,27,5,35],[9,8,3,20],[28,44],[],[6,20,1,8],[17,8,0,20],[2,3,2526,9],[2526,21,3],[10,19,1,3],[5,3,0,21],[],[1,30,10,2],[0,2,25,34],[6,2507,1],[17,2513,0],[0,1,18,15]]),
([w60,w1,w2,w0,w4,w6,w3,w5],[[],[8,2510,2507,2500,503],[3,2507,2511,19],[2,2500,28,2503],[2513,2507,531,507],[1,2500,6,2512],[0,2503,5,2528],[8,2510,2507,2500,503],[3,2507,2511,19],[2,2500,28,2503],[2513,2507,500,507],[1,2500,6,2512],[0,2503,5,2528],[9,8,3,20],[28,44],[],[6,20,1,8],[17,8,0,20],[2,3,2522,9],[2522,56],[10,19,1,3],[5,3,0,36],[],[1,30,10,2],[0,2,25,34],[6,2515,1,2513],[17,2515,0,2513],[0,1,18,15]]),
([w60,w2,w0,w4,w6,w3,w5],[[2510,8,12,2500,503],[2507,3,13,2511,19,12],[2500,2,11,2503,28,12],[2507,500,27,507],[2500,1,12,2512,6,13],[2503,0,12,2528,5,32],[2510,9,8,2500,3,20],[2500,28,44],[],[2500,6,20,1,8],[2500,17,8,0,20],[2500,2,3,2503,530,9],[2509,5000,56,501],[2540,10,19,2527,1,3],[2500,5,3,2507,0,36],[],[2500,1,30,10,2],[2500,0,2,25,34],[2500,6,845,1,507],[2500,17,772,0,507],[2500,0,1,18,15]]),
([w47,w1,w2,w0,w4,w6,w3,w5],[[],[8,2510,2547,540],[3,2538,19,2511],[2,2500,28,2503],[2547,695],[1,2500,38,2538],[0,2503,5,2538],[8,12,2507,31],[3,39,19],[2,35,28],[2513,35,2547],[1,12,38,57],[0,12,5,32],[9,8,3,20],[28,44],[],[15,20,1,8],[17,8,0,20],[2,3,2547,9],[2535,21,2547,3],[38,19,1,3],[5,3,0,21],[],[1,30,15,2],[0,2,25,34],[2547,695,1],[17,2547,0],[0,1,18,15]]),
([w77,w1,w2,w0,w4,w6,w3,w5],[[],[8,2503,2507,2500,503],[3,2500,9,2511],[2,2500,2507,652],[2501,2507,688],[1,2500,10],[0,2503,25],[8,27,2507,11],[3,2507,11],[2,11,48,60],[2513,27,2505,11],[1,11,6,27],[0,11,25,63],[9,8,3,20],[2717,44],[],[6,20,1,8],[43,8,0,20],[2,3,2511,9],[2535,21,2501,3],[10,19,1,3],[25,3,0,21],[],[1,30,10,2],[0,2,25,34],[6,2626,1,2529],[2507,688,0],[0,1,2658,15]]),
([w123,w1,w2,w0,w4,w6,w3,w5],[[],[8,2510,2507,2500,513],[3,2603,19,2511],[2,2500,28,2503],[2513,2507,558],[1,2500,10,2512],[0,2503,5,2528],[8,35,2507,2500,503],[3,2507,35],[2,35,28],[2513,35,2590],[1,35,10,57],[0,2503,5,35],[9,8,3,20],[28,44],[],[10,20,1,8],[17,8,0,20],[2,3,2522,9],[2535,21,2513,3],[10,19,1,3],[5,3,0,21],[],[1,30,10,2],[0,2,25,34],[2507,558,1],[17,2513,0],[0,1,18,15]]),
([w124,w1,w2,w0,w4,w6,w3,w5],[[],[8,2510,2507,2500,503],[3,2512,19,2511],[2,2500,28,2503],[2513,2507,689],[1,2500,10,2512],[0,2503,5,2528],[8,27,2507,2532,503],[3,2507,27],[2,27,28,2607],[2513,27,2590,2532,507],[1,2500,6,27],[0,27,5,63],[9,8,3,20],[28,44],[],[6,20,1,8],[43,8,0,20],[2,3,2522,9],[2535,21,2513,3],[10,19,1,3],[5,3,0,21],[],[1,30,10,2],[0,2,25,34],[6,2590,1],[2507,689,0],[0,1,18,15]]),
([w48,w1,w2,w0,w4,w6,w3,w5],[[],[8,2503,2507,2500,503],[3,2500,21,2511],[2,2500,28,2503],[2508,2507,500,507],[1,2500,2507,548],[0,2503,18],[8,12,2507,11],[3,2507,12],[2,11,28,12],[2513,2507,500,12],[1,12,51,2631],[0,12,18,32],[9,8,3,20],[28,44],[],[15,20,1,8],[2655,8,0,20],[2,3,2522,9],[2535,21,2508,3],[50,19,1,3],[18,3,0,21],[],[1,30,15,2],[0,2,46,34],[2507,829,1],[2507,791,0],[0,1,18,15]]),
([w1,w2,w0,w4,w90,w6,w3,w5],[[8,12,2500,11],[3,13,19,12],[2,11,28,12],[2507,12,13],[2507,27,12],[15,12,6,13],[2503,12,17],[9,8,3,20],[28,44],[2500,744,8],[],[6,20,2500,8],[17,8,18,20],[2,3,2503,9],[2509,19,3],[2509,21,3],[2690,19,3],[18,3,17,21],[2500,743,2],[],[6,30,15,2],[17,2,2500,34],[],[6,2500,15],[17,2500,18],[6,2506,15,2500],[17,2506,18,2500],[17,6,18,15]]),
([w1,w2,w0,w4,w90,w3,w5],[[2510,8,12,2500,7,11],[2507,3,13,2508,19,12],[2546,2,11,4,12],[2508,500,12,2515,504,13],[2569,15,12,2515,6,13],[2506,658,17],[2510,9,8,2508,3,7],[2508,4,7,2500,2,8],[2500,650,7,534],[2508,6,7,2500,524],[2506,17,7,2500,18,20],[2506,2,3,4,9],[2506,506,19,501,3],[2506,830,6],[2506,18,3,17,21],[2506,742,4,534],[2506,6,4,15,2],[2506,17,2,534],[2506,6,658],[2506,17,658,18],[2506,17,6,18,15]]),
([w1,w2,w0,w161,w4,w3,w5],[[2561,37,12,2500,503],[2509,3,13,2605,19,12],[2561,500,13,2500,504,12],[2500,2,11,2514,23,12],[2500,1,12,2512,6,13],[2561,0,12,5,32],[2509,21,20,3],[],[2500,23,37,2,20],[2500,6,20,1,37],[2500,43,37,0],[2509,509,21,521,3],[2500,2,3,2511,47,29],[2540,10,19,2527,1,3],[2500,5,3,2544,0,21],[2500,23,502,2,652],[2500,6,510,1,508],[2500,43,577,0],[2500,1,30,10,2],[2500,0,2,25,23],[2500,0,1,18,15]]),
([w1,w2,w140,w0,w4,w3,w5],[[2551,500,11],[2551,509,27,516,11],[2523,3,16,2511,19,11],[2500,2,11,2514,23,31],[2500,1,11,2512,6,27],[2551,0,11,5,16],[],[2563,9,24,2500,3,503],[2500,23,24,2,503],[2500,6,24,1,42],[2500,43,572,0],[2563,21,506,2500,501],[2500,26,502,2,652],[2500,6,510,1,508],[2500,572,0],[2500,2,3,2511,26,9],[2540,10,19,2527,1,3],[2500,5,3,2544,0,21],[2500,1,30,10,2],[2500,0,2,25,23],[2500,0,1,18,15]]),
([w1,w2,w141,w0,w4,w3,w5],[[2504,500,11],[2504,509,12,516,11],[2523,3,16,2504,19,12],[2500,2,11,2504,4,12],[2500,1,12,2504,38,33],[2504,0,12,5,32],[],[2524,9,24,3,503],[2500,4,24,2,503],[2500,15,24,1,42],[2500,70,681],[2521,9,506,3,501],[2500,4,502,2,507],[2500,15,795,1],[2500,681,0],[2500,2,3,2545,4,9],[2540,38,19,2527,1,3],[2500,5,3,2521,0,21],[2500,1,4,15,2],[2500,0,2,25,23],[2500,0,1,18,15]]),
([w1,w2,w0,w162,w4,w3,w5],[[2504,14,12,503],[2509,3,13,2504,19,12],[2504,500,12,504,11],[2500,2,11,2504,4,12],[2500,1,12,2512,10,13],[2504,0,12,5,32],[2524,9,20,3],[],[2500,4,14,2,20],[2500,10,20,1,14],[2500,43,14,0,37],[2521,509,9,521,3],[2500,2,3,2518,4,9],[2540,10,19,2527,1,3],[2500,5,3,2521,0,36],[2500,4,502,2,507],[2500,10,811,1],[2500,43,731,0],[2500,1,4,10,2],[2500,0,2,25,23],[2500,0,1,18,15]])]
noncomputable def mtopD7 : List StD := [
([w1,w2,w0,w146,w4,w3,w5],[[14,12,7,31],[3,13,19,12],[2515,13,2508,12],[2,35,4],[1,12,6,13],[0,12,5,32],[49,8,14],[2503,14,2508,7],[4,14,2,8],[6,7,1,14],[17,14,0,37],[2506,3,19],[2,3,4,29],[10,19,1,3],[5,3,0,36],[2,2501,4,2506],[1,2541,6],[0,2501,5],[1,4,10,2],[0,2,25,23],[0,1,18,15]]),
([w34,w2,w0,w149,w4,w3,w5],[[14,12,7,31],[3,39,21],[],[2,35,4],[1,12,6,2531],[0,12,17,32],[21,8,3,14],[13,14,2508,7],[4,14,2,8],[6,7,1,14],[17,14,0,37],[13,3,2501,21],[2,3,4,2664],[10,45,1,3],[46,3,0,21],[2,2501,4,13],[1,2541,6],[0,13,17,66],[1,4,10,2],[0,2,46,23],[0,1,2508,15]]),
([w1,w2,w0,w147,w4,w3,w5],[[14,13,7,2671],[41,13,27],[2515,13,2505,27],[2,27,4,13],[50,39,6,13],[0,13,5,39],[49,8,14],[2510,8,2501,14],[4,14,2,8],[6,7,38,14],[17,14,0,37],[2516,45,2501,19],[2,19,4,29],[10,19,6,41],[5,19,0,45],[2,2501,4],[10,2501,6,2516],[0,2501,5,2516],[6,4,10,2],[0,2,25,23],[0,6,18,2504]]),
([w1,w8,w0,w26,w7,w3,w5],[[],[2645,16,11],[26,2526,7,11],[2,16,23,11],[1,11,6,33],[0,11,5,16],[2645,20],[26,2587,7,20],[2534,2568,2],[15,20,1,2501],[2536,2501,868,0],[24,2536,7],[],[10,29,1,2531],[5,29,0,2646],[23,24,2,7],[6,7,1,42],[17,7,0,24],[2568,30,2],[5,2,0,23],[0,1,18,15]]),
([w1,w2,w0,w88,w7,w3,w20,w5],[[14,2724],[13,9],[27,13],[48],[51],[],[13,5],[9,14],[14,8],[28],[6,14],[20,14],[14,0],[2516,4],[],[9,6],[2657],[5,0],[2516,4],[4,10],[2662],[4,5],[2589],[2507],[5,0],[],[6,18],[0,5]]),
([w34,w1,w2,w0,w26,w4,w3,w5],[[],[20,2500],[3,21],[2520,2508],[2,23],[1,6],[0,17],[13,2638],[3,21],[13,2508],[2,13],[1,13],[13,17],[21,3],[],[23,2],[6,1],[17,0],[21,3],[3,2643],[10,3],[3,0],[23,2],[6,1],[17,0],[1,2],[2,23],[1,15]]),
([w12,w1,w16,w0,w4,w3,w5],[[],[14,24,2513,7],[9,24,29,7],[4,7,2566,5000],[1,7,38,42],[0,7,5,24],[14,2579,2505,31],[22,2566,9],[26,2579,4],[1,31,6,2579],[0,31,5,2579],[22,8,9,14],[26,14,4,8],[15,20,1,14],[5,14,0,37],[2566,29],[10,9,1,22],[5,9,0,40],[1,4,10,26],[0,4,25,47],[0,1,18,15]]),
([w12,w1,w2,w82,w4,w7,w3,w5],[[],[],[9,29],[4,2657],[45,2515],[6,38],[0,5],[2519],[13,9],[27,13],[45,13],[39,13],[13,5],[9,14],[14,8],[2520],[6,14],[14,0],[29],[],[9,6],[0,17],[],[4,10],[4,25],[45,6],[5,0],[6,18]]),
([w1,w15,w0,w6,w7,w3,w5],[[8,13,2522,11],[22,13,29,11],[26,2503,7],[2,16,28,11],[1,11,6,13],[0,11,5,16],[22,8,29,20],[26,2503,7],[28,2503],[10,20,1,8],[43,8,0,20],[2652,2503,506,7],[],[10,29,1,22],[5,22,0,40],[2503,511,7],[6,7,1,26],[17,7,0,47],[2503,30,2],[5,2,0,34],[0,1,18,15]]),
([w18,w1,w2,w0,w14,w3,w5],[[],[8,2502,2705,2524,5000],[22,2502,9,2550],[2,2525,4],[1,2542,6],[0,2502,17],[8,2510,24,16],[22,16,9,2518],[2,16,4,2503],[1,16,6,33],[0,2503,5,16],[9,8,29,20],[4,24,2,8],[6,24,1,8],[17,8,0,24],[2,2522,4],[10,9,1,22],[5,9,0,40],[6,4,1,2],[5,2,0,34],[0,1,18,15]]),
([w1,w2,w0,w14,w44,w5],[[2510,8,12,2679,24,11],[2502,22,13,2518,9,12],[2525,26,27,2503,4,12],[2542,1,12,2589,6,13],[2503,0,12,2502,5,32],[2502,9,8,2518,29,20],[2503,4,24,30,8],[2550,6,24,2503,1,8],[2503,17,8,0,24],[2502,30,62,4,9],[2502,10,9,1,22],[2502,5,9,0,40],[2502,6,4,1,26],[2502,5,4,0,30],[2502,0,1,700,15]]),
([w18,w2,w50,w0,w4,w3,w5],[[8,31,7],[],[22,2588,9,11],[2,11,4,31],[1,11,6,2588],[0,11,17,2616],[2503,8,16,7],[9,8,41,7],[4,7,2,8],[6,7,1,8],[17,7,0,24],[22,16,9,2501],[2,16,4,2506],[15,16,1,33],[46,2501,0],[2,41,4,9],[10,9,1,22],[5,9,0,40],[1,4,10,2],[0,2,25,34],[0,1,18,15]]),
([w1,w2,w132,w0,w4,w3,w5],[[8,31,7],[2515,16,11],[22,16,9,11],[2,11,4,31],[1,11,6,33],[0,11,5,16],[2502,8,2500,7],[9,8,29,7],[4,7,2,8],[6,7,1,8],[17,7,0,24],[22,2506,9,2501],[2,2501,4,2506],[15,2569,1],[5,2501,0],[2,29,4],[10,9,1,22],[5,9,0,40],[1,4,10,2],[0,2,25,34],[0,1,18,15]]),
([w19,w1,w2,w0,w67,w3,w5],[[],[7,4,2546,2714],[22,2506,9,4],[],[1,4,10,2506],[0,4,25,2506],[8,35,7,11],[22,16,9,11],[2,16,48,11],[1,11,6,33],[0,11,5,16],[9,8,29,7],[26,24,2,7],[6,7,1,8],[17,7,0,24],[2,2546,9],[10,9,1,22],[5,9,0,40],[2546,30,2],[5,2,0,34],[0,1,18,15]]),
([w9,w2,w49,w0,w4,w3,w5],[[8,13,2526,11],[27,13,2551,11],[22,13,2622,11],[2,11,28,13],[1,11,10,13],[0,11,5,16],[27,8,2532,2509,500],[22,8,2532,20],[28,2703,8],[6,20,1,8],[17,8,0,20],[],[2,27,2509,35],[10,35,1,27],[5,27,0,35],[2,2532,26,22],[10,2622,1,22],[5,22,0,40],[1,30,10,2],[0,2,25,34],[0,1,18,15]]),
([w1,w2,w16,w0,w6,w3,w5],[[2586,31,2534],[2,16,28,11],[22,16,9,11],[26,2534,11],[1,11,6,33],[0,11,5,16],[28,2534],[9,2683,29],[],[6,2534,1],[17,2534,0],[22,2,9,2518],[26,2534,2],[15,30,1,2],[5,2,0,34],[2517,2534,5000,4],[10,9,1,22],[5,9,0,40],[6,4,1,26],[17,4,0,47],[0,1,18,15]]),
([w9,w8,w0,w4,w7,w3,w5],[[],[22,16,9,7],[26,7,2526,31],[2565,16,7],[1,7,10,33],[0,7,5,16],[22,8,9,14],[26,14,2600,8],[2545,14],[15,20,1,14],[2519,14,0],[2526,29],[],[10,9,1,22],[5,9,0,40],[],[1,2519,10],[0,26,25,47],[2526,2555,721,1],[5,2505,0],[0,1,18,15]]),
([w9,w8,w0,w6,w7,w3,w5],[[],[22,16,9,11],[],[2,16,28,11],[1,11,10,33],[0,11,5,16],[22,8,9,27],[26,27,2600,8],[2534,2584,2],[15,20,1,8],[2601,8,0],[2526,9],[],[10,9,1,22],[5,9,0,40],[2532,2526,519,2],[6,2519,1,26],[17,26,0,47],[2526,30,2],[5,2,0,34],[0,1,18,15]]),
([w1,w16,w8,w0,w6,w3,w5],[[2,16,28,11],[],[22,16,9,11],[26,2534,7],[1,11,6,33],[0,11,5,16],[],[22,2,9,2568],[24,2534,7],[15,30,1,2],[5,2,0,34],[22,2637,9],[26,2534,7],[15,2534,1],[2536,2534,0],[24,2534,7],[10,9,1,22],[5,9,0,40],[6,7,1,42],[17,7,0,24],[0,1,18,15]]),
([w1,w16,w0,w6,w3,w5],[[2613,2,16,2568,28,11],[2586,22,16,9,11],[2586,26,7,11],[2534,1,11,2519,6,33],[2586,0,11,5,16],[2637,22,2,2568,9,20],[2534,24,569,7,2],[2534,15,20,1,2],[2534,5,2,0,34],[2586,24,5000,7,9],[2519,10,9,1,22],[2534,5,9,2586,0,40],[2534,6,7,1,42],[2534,17,7,0,24],[2534,0,1,18,15]]),
([w1,w30,w8,w0,w6,w7,w3],[[0,11,5,16],[],[22,16,9,11],[26,2601,7],[2,16,28,11],[1,11,6,33],[],[9,5,2646,0],[7,17,24,0],[2,5,34,0],[1,0,2568,18],[22,8,9,2536],[26,2536,7],[2536,2],[15,2536,1],[24,2536,7],[],[10,9,1,22],[2536,24,7],[6,7,1,42],[2536,30,2]]),
([w1,w8,w0,w6,w7,w3,w5,w17],[[],[16,11],[26,7],[2,11],[11,33],[11,18],[11,16],[8,9],[26,7],[2534],[15,8],[8,18],[8],[24,7],[],[9,15],[9,40],[9,22],[24,7],[7,15],[7,18],[7,24],[30,2],[2,34],[5000,2],[18]]),
([w9,w1,w2,w35,w7,w3,w5],[[],[8,2518,2526,569],[22,2570,9,2511],[2,2570,28,2627],[1,2570,10],[0,2627,5,2570],[8,27,2640,2526],[22,27,9,35],[2,2526,21],[1,35,6,27],[0,27,5,35],[9,8,29,20],[21,2526,2],[6,20,1,8],[17,8,0,20],[],[6,9,1,22],[5,9,0,40],[2526,30,2],[5,2,0,21],[0,1,18,15]]),
([w1,w51,w0,w6,w7,w3,w5],[[8,2522,11],[22,16,9,11],[26,2526,7,11],[2,16,28,11],[1,11,6,33],[0,11,5,16],[22,8,9,20],[26,2511,7,8],[2534,2584,2],[15,20,1,8],[2536,8,0],[2640,2522,5000,7],[],[10,9,1,22],[5,9,0,40],[2514,2522,5000,7],[6,7,1,26],[17,7,0,47],[2522,30,2],[5,2,0,34],[0,1,18,15]]),
([w18,w1,w25,w0,w6,w3,w5],[[],[2,28,2613,2534],[22,28,9,2518],[24,2693,4,28],[1,2534,6,28],[0,28,17,2684],[2,16,48,2620],[22,16,9,72],[26,2526,4,16],[1,16,6,33],[0,2620,5,16],[9,2,29,20],[],[6,20,1,2],[5,2,0,34],[24,2613,4],[10,9,1,22],[5,9,0,40],[6,4,1,42],[17,4,0,24],[0,1,18,15]]),
([w9,w49,w8,w0,w4,w3,w5],[[2565,16,2551,7],[],[22,16,2514,7],[2,7,28,31],[1,7,10,33],[0,7,5,16],[],[],[2,2505,2707,2710],[10,2555,1,2531],[5,2505,0,2634],[2505,20],[26,2526,2,8],[15,20,1,8],[2519,8,0],[2,2505,26,22],[10,2555,1,22],[5,22,0,40],[1,30,10,2],[0,2,25,34],[0,1,18,15]]),
([w34,w8,w0,w4,w6,w3,w5],[[],[3,16,21,11],[2,11,2732,31],[2697,2520,500,7,11],[1,11,6,33],[0,11,17,16],[22,13,3,20],[2647,44,2],[2523,2544,500,7,13],[15,20,1,13],[787,0],[2,3,2638,22],[24,21,7,3],[10,45,1,3],[46,3,0,21],[],[1,30,10,2],[0,2,46,34],[6,7,1,42],[17,7,0,24],[0,1,2731,15]]),
([w1,w2,w0,w66,w7,w3,w5],[[8,13,2519,33],[22,13,9,27],[26,27,4,13],[2,33,28,13],[51,33],[0,13,5,33],[9,8,29,20],[4,20,2503,8],[28,2594,8],[6,20,38,8],[17,8,0,20],[2570,2632,506,4],[],[10,9,6,22],[5,9,0,40],[30,2502,2,4],[6,4,10,26],[0,4,5,47],[844,6],[5,2,0,34],[0,6,18,2509]]),
([w1,w2,w0,w6,w92,w7,w3,w5],[[13,16],[13,9],[27,13],[16,13],[16,13],[16,13],[13,5],[9,20],[],[20,8],[2653,8],[6,8],[8,0],[2570,4],[2509,9],[],[9,6],[5,0],[2502,4],[2502,4],[4,10],[4,0],[],[2503,6],[0,17],[30,6],[5,0],[6,18]]),
([w1,w63,w0,w6,w7,w3,w5],[[],[22,2599,9,11],[26,2526,7,11],[48,2709],[1,11,6,2594],[0,11,5,2675],[22,8,9,20],[26,2511,7,8],[2568,8],[15,20,1,8],[2719,8,0],[24,2522,7],[],[10,9,1,22],[5,9,0,40],[2514,24,7],[6,7,1,42],[17,7,0,24],[2522,2666,729,1],[5,28,0,2665],[0,1,18,15]]),
([w1,w25,w0,w6,w44,w5],[[2510,8,12,2678,729,11],[2599,22,13,2518,9,12],[2526,26,27,2503,4,12],[2584,1,12,2589,6,13],[2503,0,12,2543,5,32],[2510,9,8,2518,29,20],[],[2503,6,20,1,8],[2503,5,8,0,20],[2511,24,62,4,9],[2518,10,9,1,22],[2503,5,9,2574,0,40],[2503,6,4,1,26],[2503,17,4,0,24],[2503,0,1,701,15]]),
([w9,w30,w8,w0,w4,w3],[[2565,0,7,5,16],[],[2565,3,16,2642,19,7],[2519,2,7,2565,28,31],[2519,1,7,2565,10,33],[],[2721,3,5,2642,21,0],[2519,2,0,2650,34,25],[2519,1,0,2505,573,18],[2519,22,8,3,14],[2519,26,14,2,8],[2519,15,816,1,14],[2519,2,3,26,9],[2519,10,19,1,3],[2519,1,30,10,2]]),
([w1,w2,w0,w6,w170,w3,w5],[[8,12,5000,11],[22,13,19,12],[26,27,4,12],[2,12,28,13],[15,12,2691,13],[2503,12,5],[9,8,19,20],[],[28,2503],[15,20,2503,8],[2503,8,5],[2570,2609,545,4],[2,19,2518,22],[2518,19,15],[5,19,2518,40],[2503,4,2],[2503,4,15],[2503,4,5],[2503,30,2],[5,2,2503,34],[5,15,18]]),
([w1,w25,w51,w0,w4,w3,w5],[[2538,31,7],[2515,2524,667],[22,16,9,11],[26,11,4,31],[1,11,6,33],[0,11,5,16],[],[9,2524,29,7],[4,7,2524,2514,5000],[6,7,1,2500],[5,7,0,2500],[22,24,9,2501],[26,24,4,2506],[15,24,1,42],[2720,2501,514,0],[28,29,4],[10,9,1,22],[5,9,0,40],[1,4,10,28],[0,4,25,47],[0,1,18,15]]),
([w1,w2,w16,w0,w4,w3,w5],[[2566,31,7],[2515,16,2505,11],[22,16,9,11],[26,11,4,31],[1,11,6,33],[0,11,5,16],[2503,24,2500,7],[9,24,29,7],[4,7,2534,2584],[6,7,1,42],[17,7,0,24],[22,2506,9,2501],[26,2501,4,2506],[15,2508,1,2501],[5,2501,0],[2517,29],[10,9,1,22],[5,9,0,40],[1,4,10,26],[0,4,25,47],[0,1,18,15]]),
([w18,w2,w63,w0,w4,w3,w5],[[24,31,7],[],[22,2523,9,11],[26,11,4,31],[1,11,6,2505],[0,11,17,2505],[2503,2577,667,7],[9,24,41,7],[4,7,48,2548],[6,7,1,42],[17,7,0,24],[22,16,9,2501],[26,16,4,2506],[15,16,1,33],[2519,2501,565,0],[48,41,4,9],[10,9,1,22],[5,9,0,40],[1,4,10,26],[0,4,25,47],[0,1,18,15]]),
([w1,w2,w0,w164,w4,w3,w5],[[14,12,7,11],[3,16,19,12],[2508,12,2516,32],[2,11,4,12],[15,12,2516,27],[2501,12,18],[9,24,3,14],[2500,7,14],[4,14,2,20],[15,7,2516,14],[2501,14,18],[2501,19,3],[2,3,4,9],[2501,19,3],[18,3,2501,21],[4,2501,2],[2501,788],[2501,512,18],[2582,4,2],[18,2,2501,23],[18,15]]),
([w34,w2,w134,w8,w0,w4,w3,w5],[[31],[11,31],[],[3,11],[11,31],[11,6],[11,17],[7,2523],[],[21,7],[7,2647],[7,1],[7,0],[],[3,2643],[],[1,10],[0,46],[22,3],[2546],[15,1],[2501],[3,22],[10,3],[3,0],[1,10],[0,46],[1,15]]),
([w1,w25,w2,w0,w4,w92,w3,w5],[[13,2519],[13,16],[13,9],[27,13],[16,13],[16,13],[13,5],[],[9,29],[4,2502],[2550,2501],[6,38],[5,0],[9,29],[4,2653],[24,2501],[6,38],[17,0],[29],[2520],[9,6],[5,0],[2503],[4,10],[4,25],[2503,6],[0,17],[6,18]]),
([w1,w2,w0,w4,w168,w3,w5],[[8,12,7,11],[36,13,21,12],[2,11,4,12],[2529,13,2506,12],[1,12,6,13],[0,12,17,32],[21,8,36,7],[4,7,2,8],[2538,8,7],[6,7,1,8],[17,7,0,24],[2,21,4,40],[2506,789],[10,45,1,21],[55,21],[2501,2,2506,4],[1,4,10,2],[0,2,52,23],[10,2506,1],[2506,512,0],[0,1,2506,15]]),
([w1,w2,w0,w4,w169,w3,w5],[[8,12,7,11],[3,13,19,12],[2,11,4,12],[2508,12,2502,13],[15,12,2502,13],[2506,12,18],[9,8,3,7],[4,7,2,8],[2500,7,8],[15,7,2502,8],[2506,7,18],[2,3,4,9],[2506,19,3],[2606,19,3],[18,3,2506,21],[2501,4,2506,2],[2582,4,2],[18,2,2506,23],[2506,790],[2506,512,18],[18,15]]),
([w1,w2,w16,w30,w0,w4,w3],[[2519,31],[2519,16,11],[0,11,5,16],[22,16,9,11],[26,11,4,31],[1,11,6,33],[2536,24,7],[17,7,0,24],[9,24,29,7],[4,7,2536],[6,7,1,42],[5,2501,0,2519],[22,2506,9,2501],[26,2501,4,2506],[15,2519,1],[9,5,2680,0],[4,0,2536,25],[1,0,2517,18],[2519,29],[10,9,1,22],[1,4,10,26]]),
([w1,w2,w64,w30,w0,w4,w3],[[2519,31],[2519,16,11],[0,11,5,16],[3,16,21,11],[2,11,4,31],[1,11,6,33],[2536,24,7],[17,7,0,24],[21,24,3,7],[4,7,2,2536],[6,7,1,42],[5,2501,0,2649],[22,2506,3,2501],[26,2501,2,2506],[15,2519,1],[3,5,21,0],[2,0,23,25],[1,0,2531,18],[2,3,4,22],[53,54],[1,4,15,2]]),
([w1,w2,w16,w0,w4,w3,w5,w17],[[31],[16,11],[16,11],[11,4],[11,33],[11,18],[11,16],[24,7],[9,7],[7,2534],[7,42],[7,18],[7,24],[22,9],[26,4],[15,2501],[18,2501],[2501],[29],[9,15],[9,40],[9,22],[4,15],[4,47],[4,26],[18]]),
([w1,w2,w52,w0,w4,w7,w3,w5],[[12,7],[12,16],[16,12],[11,12],[16,12],[12,33],[12,32],[7,24],[9,7],[7],[24,7],[7,42],[7,18],[9,2501],[4,2506],[2501],[15,2501],[2501],[29],[],[9,15],[9,40],[],[4,15],[4,47],[2555],[18,2519],[18]]),
([w1,w15,w0,w40,w6,w3,w5],[[8,13,2500,31],[3,13,41,31],[2,16,28,13],[2513,2500,500,7],[1,31,6,13],[0,13,5,16],[22,8,3,20],[28,44],[2500,536,7],[10,20,1,8],[43,8,0,20],[2,3,2503,22],[2502,2500,506,7],[10,29,1,3],[5,3,0,36],[2502,2500,511,7],[1,30,6,2],[0,2,17,34],[6,7,1,2502],[17,7,0,2502],[0,1,18,15]]),
([w1,w2,w133,w0,w4,w3,w5],[[2510,12,7,11],[2506,12,2505,16],[3,13,19,12],[2,11,4,12],[15,12,10,13],[2503,12,18],[2500,7,634],[9,2502,3,7],[4,7,2,2500],[10,7,38,2651],[43,7,18,2651],[19,2506,3,2501],[4,2501,2,2506],[10,2508,2500,512],[43,2501,18],[2,3,4,9],[10,19,15,3],[18,3,2521,36],[2500,4,2],[18,2,43,23],[18,10,15]]),
([w10,w9,w2,w35,w4,w3,w5],[[13,21,2507,56],[8,21,2507,56],[3,21,2507,35],[2,21,2507,35],[1,35,6,21],[0,21,17],[8,13,2507,16],[3,13,41,39],[2,16,28,13],[1,16,10,13],[0,13,5,16],[22,8,3,20],[28,44],[6,20,1,8],[17,8,0,20],[2,3,2509,22],[6,45,1,3],[5,3,0,36],[1,30,10,2],[0,2,25,34],[0,1,18,15]]),
([w1,w2,w0,w150,w14,w3,w5],[[8,12,24,11],[2530,16,9],[2525,27,2524,12],[2,27,48,12],[1,12,6,27],[0,12,5,32],[9,8,29,20],[2502,8,2511,20],[2524,24,2,8],[6,24,1,8],[17,8,0,24],[2502,21,2550,9],[2,21,2570,9],[10,9,1,21],[5,9,0,21],[],[6,2542,1],[5,2502,0],[6,30,1,2],[5,2,0,34],[0,1,18,15]]),
([w1,w2,w0,w31,w4,w3,w5],[[8,12,2583,11],[41,39],[2513,27,2508,12],[2,11,28,12],[1,12,6,27],[0,12,5,32],[9,8,19,20],[2503,8,2500,20],[28,44],[6,20,1,8],[17,8,0,20],[2502,21,2501,19],[2,19,2518,9],[10,19,1,21],[5,19,0,21],[2,2501,28,2503],[6,2569,1,2516],[17,2501,0,2516],[1,30,10,2],[0,2,25,34],[0,1,18,15]]),
([w1,w2,w0,w31,w4,w3,w5,w17],[[12,11],[41],[27,12],[11,12],[12,27],[12,32],[12,32],[9,19],[8,20],[28],[15,8],[8,18],[2514,8],[21,19],[19,9],[19,21],[19,21],[19,21],[2,28],[2606,15],[2501,18],[2508,2516],[30,2],[2,34],[2511,2],[18]]),
([w1,w29,w0,w14,w3,w5],[[2563,8,27,24,11],[2522,22,16,9,11],[2525,2,27,2514,28,11],[2525,1,11,2563,6,27],[2563,0,11,5,16],[2533,21,8,2511,9,20],[2511,26,24,2,8],[2525,6,24,2563,1,8],[2563,17,8,0,24],[2525,2,21,26,9],[2525,10,9,1,21],[2525,5,9,0,21],[2525,6,30,1,2],[2525,5,2,0,34],[2525,0,1,18,15]]),
([w1,w2,w136,w0,w4,w3,w5],[[8,13,2563,11],[2520,13,2505,11],[22,13,21,11],[2,11,23,13],[1,11,6,13],[0,11,17,16],[2538,8,2512,659],[21,8,36,2501],[23,2501,2,8],[6,2546,1,8],[17,8,0,71],[21,2502,36,2501],[2,2501,34,2500],[6,2506,1,2516],[17,2501,0,2516],[2,21,26,22],[10,45,1,21],[55,21],[1,30,10,2],[0,2,52,23],[0,1,2512,15]]),
([w59,w1,w29,w0,w14,w3,w5],[[],[],[21,2525,9],[],[1,2525,10],[0,2525,25],[8,27,24,16],[22,16,9,27],[48,35],[1,16,6,27],[0,27,5,16],[21,8,9,20],[26,24,2,8],[6,24,1,8],[17,8,0,24],[2,21,26,9],[10,9,1,21],[5,9,0,21],[6,30,1,2],[5,2,0,34],[0,1,18,15]]),
([w1,w2,w0,w165,w14,w3,w5],[[8,13,24,16],[22,13,9,27],[2525,27,2524,13],[30,27,2574,13],[51,16,13],[0,13,5,16],[9,8,29,20],[2550,24,2503,8],[2520,24,8],[6,24,38,8],[17,8,0,24],[2502,21,9],[30,21,2502,9],[10,9,6,21],[5,9,0,21],[],[6,2502,10],[0,2502,25],[6,30,10,75],[5,2502,0],[0,6,18,2502]]),
([w122,w1,w2,w0,w14,w3,w5],[[],[8,2502,42,2563],[22,2502,9,2550],[2,2525,23],[1,2542,10],[0,2502,25],[8,35,24,16],[22,16,9,35],[2,16,23,35],[1,16,10,33],[0,2525,5],[9,8,29,20],[23,24,2,8],[10,24,1,8],[17,8,0,24],[2,21,26,9],[10,9,1,21],[5,9,0,21],[2525,30,2],[5,2,0,23],[0,1,18,15]]),
([w1,w2,w0,w54,w4,w3,w5],[[14,12,7,31],[3,13,19,12],[2515,13,2508,12],[48,35],[1,12,6,13],[0,12,5,32],[49,20],[2503,14,2508,7],[4,14,28,20],[6,7,1,14],[17,14,0,37],[2506,3,2501,19],[23,3,4,29],[10,19,1,3],[5,3,0,36],[23,2501,4,2506],[1,2541,6],[0,2501,5],[1,4,10,23],[0,4,25,23],[0,1,18,15]]),
([w9,w1,w2,w143,w4,w3,w5],[[],[8,2510,2507,2500,551],[3,2502,19,2508],[2,2546,28,2503],[1,2569,10,2502],[0,2506,5,2502],[8,35,2505,2532,551],[3,2507,35],[2,35,28],[1,35,6,2659],[0,2607,5,35],[9,8,3,20],[28,44],[6,20,1,8],[17,8,0,20],[2,3,2522,9],[10,19,1,3],[5,3,0,21],[1,30,10,2],[0,2,25,34],[0,1,18,15]])]
noncomputable def mtopD6 : List StD := [
([w1,w16,w0,w26,w3,w5],[[2,16,23,11],[67,16,29,11],[26,2534,7],[1,11,6,33],[0,11,5,16],[67,2,29,20],[24,23,7,2],[15,20,1,2],[5,2,0,23],[24,2534,7],[10,29,1,67],[5,29,0,68],[6,7,1,42],[17,7,0,24],[0,1,18,15]]),
([w1,w29,w0,w67,w3,w5],[[8,35,7,11],[22,16,9,11],[2,16,28,11],[1,11,6,33],[0,11,5,16],[22,8,9,7],[26,24,2,7],[6,7,1,8],[17,7,0,24],[2,2546,9],[10,9,1,22],[5,9,0,40],[2546,30,2],[5,2,0,34],[0,1,18,15]]),
([w9,w16,w0,w4,w3,w5],[[14,16,2565,7],[22,16,9,7],[26,7,2584,31],[1,7,10,33],[0,7,5,16],[22,8,9,14],[26,14,2579,8],[15,20,1,14],[5,14,0,37],[2526,29],[10,9,1,22],[5,9,0,40],[1,2579,10],[0,26,25,47],[0,1,18,15]]),
([w9,w16,w0,w6,w3,w5],[[2,16,28,11],[22,16,9,11],[],[1,11,10,33],[0,11,5,16],[22,2,9,27],[26,27,2623,2],[15,20,1,2],[5,2,0,34],[2526,9],[10,9,1,22],[5,9,0,40],[6,2623,1,26],[17,26,0,47],[0,1,18,15]]),
([w9,w8,w35,w7,w3,w5],[[],[22,16,9,11],[2,16,28,11],[1,11,10,33],[0,11,5,16],[22,8,9,20],[2668,2673,2],[15,20,1,8],[2650,8,0],[],[6,9,1,22],[5,9,0,40],[2526,30,2],[5,2,0,21],[0,1,18,15]]),
([w1,w16,w30,w0,w6,w3],[[2,16,28,11],[0,11,5,16],[22,16,9,11],[26,2601,7],[1,11,6,33],[5,2,0,34],[22,2,9,2536],[24,2536,7],[15,30,1,2],[9,5,68,0],[7,17,24,0],[1,0,2534,18],[24,2536,7],[10,9,1,22],[6,7,1,42]]),
([w1,w52,w0,w6,w7,w3,w5],[[12,16],[16,12],[26,12],[2,12],[12,33],[12,32],[9,20],[7,8],[2534],[15,8],[8,18],[24,7],[],[9,15],[9,40],[24,7],[7,15],[7,18],[30,2],[2,34],[18]]),
([w1,w16,w0,w6,w3,w5],[[2,16,28,11],[22,16,9,11],[26,2534,7],[1,11,6,33],[0,11,5,16],[22,2,9,20],[24,2534,7],[15,20,1,2],[5,2,0,34],[24,2534,7],[10,9,1,22],[5,9,0,40],[6,7,1,42],[17,7,0,24],[0,1,18,15]]),
([w9,w8,w0,w67,w3,w5],[[],[22,16,9,7],[2,16,28,7],[1,7,10,33],[0,7,5,16],[22,8,9,20],[26,2579,2],[15,20,1,8],[2519,8,0],[2,2600,9],[10,9,1,22],[5,9,0,40],[2600,30,2],[5,2,0,34],[0,1,18,15]]),
([w1,w2,w137,w0,w4,w3,w5],[[12,7],[12,2505],[16,12],[11,12],[12,33],[12,5],[7,2508],[9,7],[7,2534],[7,42],[7,5],[19,2501],[4,2506],[15,2501],[5,2501],[19,4],[19,15],[19,40],[4,15],[4,25],[5,18]])]
noncomputable def mtopD5 : List StD := [
([w9,w16,w35,w3,w5],[[2,16,28,11],[22,16,9,11],[1,11,10,33],[0,11,5,16],[22,2,9,20],[15,20,1,2],[5,2,0,21],[6,9,1,22],[5,9,0,40],[0,1,18,15]])]
def mtopD4 : List StD := []
theorem mtopI4 : LevelN false mtopT 4 mtopD4 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem mtopC5x0 : levelOK false mtopT mtopt 4 (mtopD4.map Prod.fst) ((mtopD5.drop (0*32)).take 32) = true := by decide +kernel
theorem mtopI5 : LevelN false mtopT 5 mtopD5 := levelStep mtopB mtopW mtopI4 (chunks 32 mtopD5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact mtopC5x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem mtopC6x0 : levelOK false mtopT mtopt 5 (mtopD5.map Prod.fst) ((mtopD6.drop (0*32)).take 32) = true := by decide +kernel
theorem mtopI6 : LevelN false mtopT 6 mtopD6 := levelStep mtopB mtopW mtopI5 (chunks 32 mtopD6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact mtopC6x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem mtopC7x0 : levelOK false mtopT mtopt 6 (mtopD6.map Prod.fst) ((mtopD7.drop (0*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem mtopC7x1 : levelOK false mtopT mtopt 6 (mtopD6.map Prod.fst) ((mtopD7.drop (1*32)).take 32) = true := by decide +kernel
theorem mtopI7 : LevelN false mtopT 7 mtopD7 := levelStep mtopB mtopW mtopI6 (chunks 32 mtopD7 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact mtopC7x0
  · exact mtopC7x1
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem mtopC8x0 : levelOK false mtopT mtopt 7 (mtopD7.map Prod.fst) ((mtopD8.drop (0*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem mtopC8x1 : levelOK false mtopT mtopt 7 (mtopD7.map Prod.fst) ((mtopD8.drop (1*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem mtopC8x2 : levelOK false mtopT mtopt 7 (mtopD7.map Prod.fst) ((mtopD8.drop (2*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem mtopC8x3 : levelOK false mtopT mtopt 7 (mtopD7.map Prod.fst) ((mtopD8.drop (3*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem mtopC8x4 : levelOK false mtopT mtopt 7 (mtopD7.map Prod.fst) ((mtopD8.drop (4*32)).take 32) = true := by decide +kernel
theorem mtopI8 : LevelN false mtopT 8 mtopD8 := levelStep mtopB mtopW mtopI7 (chunks 32 mtopD8 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact mtopC8x0
  · exact mtopC8x1
  · exact mtopC8x2
  · exact mtopC8x3
  · exact mtopC8x4
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem mtopC9x0 : levelOK false mtopT mtopt 8 (mtopD8.map Prod.fst) ((mtopD9.drop (0*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem mtopC9x1 : levelOK false mtopT mtopt 8 (mtopD8.map Prod.fst) ((mtopD9.drop (1*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem mtopC9x2 : levelOK false mtopT mtopt 8 (mtopD8.map Prod.fst) ((mtopD9.drop (2*32)).take 32) = true := by decide +kernel
theorem mtopI9 : LevelN false mtopT 9 mtopD9 := levelStep mtopB mtopW mtopI8 (chunks 32 mtopD9 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact mtopC9x0
  · exact mtopC9x1
  · exact mtopC9x2
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem mtopC10x0 : levelOK false mtopT mtopt 9 (mtopD9.map Prod.fst) ((mtopD10.drop (0*32)).take 32) = true := by decide +kernel
theorem mtopI10 : LevelN false mtopT 10 mtopD10 := levelStep mtopB mtopW mtopI9 (chunks 32 mtopD10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact mtopC10x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem mtopC11x0 : levelOK false mtopT mtopt 10 (mtopD10.map Prod.fst) ((mtopD11.drop (0*32)).take 32) = true := by decide +kernel
theorem mtopI11 : LevelN false mtopT 11 mtopD11 := levelStep mtopB mtopW mtopI10 (chunks 32 mtopD11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact mtopC11x0
  ))
theorem mtopL : LowN false mtopR mtopT 12 := lowSearch mtopB mtopI11 (by decide +kernel)
def target (x : Fin 6 → Bool) : Bool := (18368193764706525312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graph : Sig := W stopT
theorem sameT : mtopT = stopT := rfl
theorem graph_proper : proper graph := (baseOK_ok stopB).prop
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList,List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl
theorem physical (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u=false → ∀ g ∈ C.gates, isNot g=false)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u graph k theInputs.toFinset := by
  have b := baseOK_ok stopB
  have goalEq : (execute C.gates theInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
  have out := get_rep (u:=u) (execute C.gates theInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W stopT) = false
    have := b.plain
    unfold plainWord at this
    simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=u) C.gates theInputs legal mono graph_proper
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5] stopT L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem tooSmall (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11) : False := by
  classical
  obtain ⟨C,legal,hs,correct⟩ := h
  have hs' : C.gates.length ≤ 11 := hs
  by_cases mono : ∀ g ∈ C.gates, isNot g = false
  · obtain ⟨k,hk,run⟩ := physical false C legal (fun _ => mono) correct
    have le := List.countP_le_length (p := fun g => !isNot g) (l := C.gates)
    exact excludes (u:=false) (L:=12) mtopL k (by omega) run
  · push Not at mono
    obtain ⟨g,hg,hop⟩ := mono
    have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
      rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
      · exact h
      · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
        simp [hop] at eq
    obtain ⟨k,hk,run⟩ := physical true C legal (by simp) correct
    exact excludes (u:=true) (L:=11) stopL k (by omega) run

open PEqualNP.MetaComplexity

def tableWitness : Circuit :=
  ⟨[⟨.or, [1, 0]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.and, [13, 8]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 target 12 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

theorem lower (t : ℕ) (h : HasCircuitSize 6 target t) : 12 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  apply tooSmall
  exact ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_79810__k12

theorem PEqualNP.Outside.V_meta_79810__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368193764706525312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368193764706525312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_79810__k12.upper, PEqualNP.Outside.V_meta_79810__k12.lower⟩
