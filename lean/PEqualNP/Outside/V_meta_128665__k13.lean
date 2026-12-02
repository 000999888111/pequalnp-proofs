import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128665__k13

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
-- Generic verifier adapted from b-chase's V_meta_127691__k13 (Apache-2.0).
-- All row-specific search states, hints and circuit gates are regenerated.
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

def w0 : Nat := 0x000000cc000000cc
def w1 : Nat := 0x0000aaaa0000aaaa
def w2 : Nat := 0x0000cccc0000cccc
def w3 : Nat := 0x0000eeeeeeeeeeee
def w4 : Nat := 0x0000fff00000fff0
def w5 : Nat := 0x000c00cc000c00cc
def w6 : Nat := 0x000f0000000f0000
def w7 : Nat := 0x0033003000330030
def w8 : Nat := 0x00aa00aa00aa00aa
def w9 : Nat := 0x00cc00c000cc00c0
def w10 : Nat := 0x00cc00cc00cc00cc
def w11 : Nat := 0x00dc00cc00dc00cc
def w12 : Nat := 0x00ee00ee00ee00ee
def w13 : Nat := 0x00f000f000f000f0
def w14 : Nat := 0x00fc00cc00fc00cc
def w15 : Nat := 0x00ff000000ff0000
def w16 : Nat := 0x00ff00f000ff00f0
def w17 : Nat := 0x0202222202022222
def w18 : Nat := 0x0303333300000000
def w19 : Nat := 0x0a0a0a0a0a0a0a0a
def w20 : Nat := 0x0a0aaaaa0a0aaaaa
def w21 : Nat := 0x0c0c0c0c0c0c0c0c
def w22 : Nat := 0x0e0eeeee0c0ccccc
def w23 : Nat := 0x0e0eeeee0e0eeeee
def w24 : Nat := 0x0f000f000f000f00
def w25 : Nat := 0x0f0f00000f0f0000
def w26 : Nat := 0x0f0f0f000f0f0f00
def w27 : Nat := 0x0f0fffff00000000
def w28 : Nat := 0x1010000010100000
def w29 : Nat := 0x1010cccc1010cccc
def w30 : Nat := 0x1111000011110000
def w31 : Nat := 0x1111111100000000
def w32 : Nat := 0x1111ffff00000000
def w33 : Nat := 0x2222222222222222
def w34 : Nat := 0x2222aaaa2222aaaa
def w35 : Nat := 0x3030000030300000
def w36 : Nat := 0x3030cccc3030cccc
def w37 : Nat := 0x3232222230300000
def w38 : Nat := 0x3232222232322222
def w39 : Nat := 0x3300330033003300
def w40 : Nat := 0x3322332233223322
def w41 : Nat := 0x3333000033330000
def w42 : Nat := 0x3333303033333030
def w43 : Nat := 0x3333333300000000
def w44 : Nat := 0x3333ffff00000000
def w45 : Nat := 0x4444444444444444
def w46 : Nat := 0x5050000050500000
def w47 : Nat := 0x5454444454544444
def w48 : Nat := 0x5505550055055500
def w49 : Nat := 0x5555000055550000
def w50 : Nat := 0x55550000ffff0000
def w51 : Nat := 0x5555550055555500
def w52 : Nat := 0x5555555500000000
def w53 : Nat := 0x5f5fffff00000000
def w54 : Nat := 0x8888888888888888
def w55 : Nat := 0xa0a00000a0a00000
def w56 : Nat := 0xa8a88888a8a88888
def w57 : Nat := 0xa8a8a8a8a8a8a8a8
def w58 : Nat := 0xaa00aa00aa00aa00
def w59 : Nat := 0xaa0aaa00aa0aaa00
def w60 : Nat := 0xaa22aa22aa22aa22
def w61 : Nat := 0xaaaa0000aaaa0000
def w62 : Nat := 0xaaaaaa00aaaaaa00
def w63 : Nat := 0xaaaaaaaa00000000
def w64 : Nat := 0xaaaaaaaaaaaaaaaa
def w65 : Nat := 0xaaaaffff00000000
def w66 : Nat := 0xaaeeaaeeaaeeaaee
def w67 : Nat := 0xbbbbbbbbaaaaaaaa
def w68 : Nat := 0xccc0ccc0ccc0ccc0
def w69 : Nat := 0xcccc0000cccc0000
def w70 : Nat := 0xcccc0000ffff0000
def w71 : Nat := 0xccccc0c0ccccc0c0
def w72 : Nat := 0xcccccc00cccccc00
def w73 : Nat := 0xccccccc0ccccccc0
def w74 : Nat := 0xcccccccccccccccc
def w75 : Nat := 0xccffccccccffcccc
def w76 : Nat := 0xcfcfffffcccccccc
def w77 : Nat := 0xdc00cc00dc00cc00
def w78 : Nat := 0xdcdc0000dcdc0000
def w79 : Nat := 0xdcdccc00dc00cc00
def w80 : Nat := 0xdcdcccccdcdccccc
def w81 : Nat := 0xdd00dd00dd00dd00
def w82 : Nat := 0xdddd0000dddd0000
def w83 : Nat := 0xddddccccddddcccc
def w84 : Nat := 0xe0e00000e0e00000
def w85 : Nat := 0xecec0000ecec0000
def w86 : Nat := 0xececccccececcccc
def w87 : Nat := 0xee00eeeeee00eeee
def w88 : Nat := 0xeeee000000000000
def w89 : Nat := 0xeeee0000cccc0000
def w90 : Nat := 0xeeee0000eeee0000
def w91 : Nat := 0xeeee0000ffff0000
def w92 : Nat := 0xeeeeaaaaeeeeaaaa
def w93 : Nat := 0xeeeeeeee00000000
def w94 : Nat := 0xeeeeeeeeaaaaaaaa
def w95 : Nat := 0xeeeeeeeecccccccc
def w96 : Nat := 0xeeeeeeeeeeeeeeee
def w97 : Nat := 0xf0f0000000000000
def w98 : Nat := 0xf0f00000f0f00000
def w99 : Nat := 0xf0f0f0f0f0f0f0f0
def w100 : Nat := 0xf2f22222f2f22222
def w101 : Nat := 0xf3f33333f0f00000
def w102 : Nat := 0xfaf0faf0faf0faf0
def w103 : Nat := 0xfafaaaaaf0f00000
def w104 : Nat := 0xfafaaaaafafaaaaa
def w105 : Nat := 0xfc00cc00fc00cc00
def w106 : Nat := 0xfcfccc00fc00cc00
def w107 : Nat := 0xfcfccccc00000000
def w108 : Nat := 0xfcfccccccccccccc
def w109 : Nat := 0xfcfcccccfcfccccc
def w110 : Nat := 0xfcfcfcfcfcfcfcfc
def w111 : Nat := 0xfefeeeee00000000
def w112 : Nat := 0xfefeeeeef0f00000
def w113 : Nat := 0xfefeeeeefcfccccc
def w114 : Nat := 0xfefeeeeefefeeeee
def w115 : Nat := 0xff00ff00ff00ff00
def w116 : Nat := 0xff0fff00ff0fff00
def w117 : Nat := 0xff22ff22ff22ff22
def w118 : Nat := 0xff33ff30ff33ff30
def w119 : Nat := 0xff33ff33ff00ff00
def w120 : Nat := 0xffaaffaaffaaffaa
def w121 : Nat := 0xffccf0c0ffccf0c0
def w122 : Nat := 0xffccff00ffccff00
def w123 : Nat := 0xffccffc0ffccffc0
def w124 : Nat := 0xffccffccffccffcc
def w125 : Nat := 0xfff00000fff00000
def w126 : Nat := 0xfff0ff00fff0ff00
def w127 : Nat := 0xfff0fff0fff0fff0
def w128 : Nat := 0xffff000000000000
def w129 : Nat := 0xffff0000ffff0000
def w130 : Nat := 0xffffccc0ffffccc0
def w131 : Nat := 0xffffcccccccccccc
def w132 : Nat := 0xfffff0f0fffff0f0
def w133 : Nat := 0xffffff00ff00ff00
def w134 : Nat := 0xffffff00ffffff00
def w135 : Nat := 0xfffffff0fffffff0
def w136 : Nat := 0xffffffff00000000
def s0_T : Nat := 0x6666666666666666
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := rfl
def s0_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by
  intro q h; cases h
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,4,s0_C.map (mkCut true s0_Z),(RN (RN (RL (1,0)) (RL (2,0))) (RN (RL (1,3)) (RL (2,3)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D1 : BTree StP := BL []
theorem s0_I1 : LevelNT true s0_T 1 s0_D1 := levelEmpty
noncomputable def s0_G2x0 : List StP := [([w64,w74],[1,4,3,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_ok : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := rfl
noncomputable def s0_D2 : BTree StP := (BL s0_G2x0)
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (LL s0_B s0_W s0_I1 s0_G2x0_ok)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearchT s0_B s0_I2 0 rfl
def s1_T : Nat := 0x2c2c2c2c2c2c2c2c
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_slice : SliceN true s1_R s1_T (0x00000000000000aa,3,[1,2]) := mkSlice (w := 1) s1_B s0_B s0_L rfl
theorem s1_L : LowN true s1_R s1_T 4 := lowProjected (k := 3) s1_B s1_slice (by decide)
def s2_T : Nat := 0x1e1e1e1e1e1e1e1e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_slice : SliceN true s2_R s2_T (0x0000000000000033,3,[0,2]) := mkSlice (w := 0) s2_B s0_B s0_L rfl
theorem s2_L : LowN true s2_R s2_T 4 := lowProjected (k := 3) s2_B s2_slice (by decide)
def s3_T : Nat := 0x03ac03ac03ac03ac
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0x0000000000003333,4,[0,3,2]),(0x000000000000aaaa,4,[1,2,3]),(0x0000000000000505,3,[1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_Y : ∀ q ∈ s3_Z, SliceN true s3_R s3_T q := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s3_B s1_B s1_L rfl,mkSlice (w := 1) s3_B s2_B s2_L rfl,mkSlice (w := 0) s3_B s0_B s0_L rfl,by simp⟩
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s3_t : Tabs := (3,7,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (2,6)) (RL (5,13))) (RN (RL (5,1)) (RL (8,12)))) (RN (RN (RL (3,1)) (RL (8,10))) (RL (5,4)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s3_D4 : BTree StP := BL []
theorem s3_I4 : LevelNT true s3_T 4 s3_D4 := levelEmpty
noncomputable def s3_G5x0 : List StP := [([w64,w74,w99,w115],[5,4,2,1,6,3,7,10,8,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_G5x0_ok : K true s3_T s3_t 4 s3_D4 s3_G5x0 = true := rfl
noncomputable def s3_D5 : BTree StP := (BL s3_G5x0)
theorem s3_I5 : LevelNT true s3_T 5 s3_D5 := (LL s3_B s3_W s3_I4 s3_G5x0_ok)
theorem s3_L : LowN true s3_R s3_T 6 := lowSearchT s3_B s3_I5 0 rfl
def s4_T : Nat := 0x03ec03ec03ec03ec
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0x0000000000003333,4,[0,3,2]),(0x000000000000aaaa,4,[1,2,3]),(0x0000000000000505,3,[1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_Y : ∀ q ∈ s4_Z, SliceN true s4_R s4_T q := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s4_B s1_B s1_L rfl,mkSlice (w := 1) s4_B s2_B s2_L rfl,mkSlice (w := 0) s4_B s0_B s0_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s4_t : Tabs := (3,7,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RL (2,1)) (RL (6,4))) (RN (RL (5,4)) (RL (8,12)))) (RN (RN (RL (5,1)) (RL (8,10))) (RL (5,13)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s4_D4 : BTree StP := BL []
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := levelEmpty
noncomputable def s4_G5x0 : List StP := [([w64,w74,w99,w115],[4,3,5,7,2,6,1,10,8,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_G5x0_ok : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
noncomputable def s4_D5 : BTree StP := (BL s4_G5x0)
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_G5x0_ok)
theorem s4_L : LowN true s4_R s4_T 6 := lowSearchT s4_B s4_I5 0 rfl
def s5_T : Nat := 0x2828282828282828
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_slice : SliceN true s5_R s5_T (0x00000000000000aa,3,[1,2]) := mkSlice (w := 1) s5_B s0_B s0_L rfl
theorem s5_L : LowN true s5_R s5_T 4 := lowProjected (k := 3) s5_B s5_slice (by decide)
def s6_T : Nat := 0x0ae00ae00ae00ae0
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0x0000000000003333,4,[0,2,3]),(0x000000000000cccc,4,[0,2,3]),(0x0000000000002222,3,[2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_Y : ∀ q ∈ s6_Z, SliceN true s6_R s6_T q := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s6_B s5_B s5_L rfl,mkSlice (w := 2) s6_B s1_B s1_L rfl,mkSlice (w := 1) s6_B s0_B s0_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s6_t : Tabs := (3,17,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RN (RN (RL (5,4)) (RL (11,10))) (RL (6,10))) (RN (RL (5,1)) (RL (6,12)))) (RN (RN (RL (9,1)) (RL (9,3))) (RN (RL (5,13)) (RL (9,15))))) (RN (RN (RN (RL (6,4)) (RL (6,14))) (RN (RL (9,13)) (RL (9,0)))) (RN (RN (RL (9,10)) (RL (9,8))) (RN (RL (6,2)) (RL (6,0)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s6_D2 : BTree StP := BL []
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := levelEmpty
noncomputable def s6_G3x0 : List StP := [([0x0aaa0aaa0aaa0aaa,w74,w99,w115],[1,2,8,10,3,5,4]),([0xaaa0aaa0aaa0aaa0,w74,w99,w115],[1,2,8,6,10,7,4]),([w13,w24,w64,w74],[1,2,8,5,3,9,14,11,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_G3x0_ok : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
noncomputable def s6_D3 : BTree StP := (BL s6_G3x0)
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_G3x0_ok)
noncomputable def s6_G4x0 : List StP := [([w64,w74,0xf000f000f000f000,w99,w115],[1,2,8,3,5,4,14,11,6,7,9,20,19,0]),([w64,w74,w99,w115,w127],[1,2,12,6,7,4,15,13,9,5,3,20,19,0]),([w13,w64,w74,w99,w115],[12,2,1,6,3,5,7,4,15,11,18,19,0]),([w24,w64,w74,w99,w115],[1,2,12,5,7,6,3,4,16,13,19,18,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_G4x0_ok : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
noncomputable def s6_D4 : BTree StP := (BL s6_G4x0)
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_G4x0_ok)
noncomputable def s6_G5x0 : List StP := [([w64,w74,w99,w115],[8,10,1,17,3,2,6,20,19,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_G5x0_ok : K true s6_T s6_t 4 s6_D4 s6_G5x0 = true := rfl
noncomputable def s6_D5 : BTree StP := (BL s6_G5x0)
theorem s6_I5 : LevelNT true s6_T 5 s6_D5 := (LL s6_B s6_W s6_I4 s6_G5x0_ok)
theorem s6_L : LowN true s6_R s6_T 6 := lowSearchT s6_B s6_I5 0 rfl
def s7_T : Nat := 0x0288028802880288
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_slice : SliceN true s7_R s7_T (0x0000000000000f0f,4,[0,1,3]) := mkSlice (w := 0) s7_B s5_B s5_L rfl
theorem s7_L : LowN true s7_R s7_T 5 := lowProjected (k := 4) s7_B s7_slice (by decide)
def s8_T : Nat := 0x0028002800280028
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_slice : SliceN true s8_R s8_T (0x00000000000000ff,4,[0,1,2]) := mkSlice (w := 0) s8_B s5_B s5_L rfl
theorem s8_L : LowN true s8_R s8_T 5 := lowProjected (k := 4) s8_B s8_slice (by decide)
def s9_T : Nat := 0x1a1a1a1a1a1a1a1a
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_slice : SliceN true s9_R s9_T (0x0000000000000033,3,[0,2]) := mkSlice (w := 0) s9_B s0_B s0_L rfl
theorem s9_L : LowN true s9_R s9_T 4 := lowProjected (k := 3) s9_B s9_slice (by decide)
def s10_T : Nat := 0xacacacacacacacac
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_Y : ∀ q ∈ s10_Z, SliceN true s10_R s10_T q := by
  intro q h; cases h
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s10_t : Tabs := (0,5,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (2,6))) (RN (RL (2,1)) (RL (3,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s10_D1 : BTree StP := BL []
theorem s10_I1 : LevelNT true s10_T 1 s10_D1 := levelEmpty
noncomputable def s10_G2x0 : List StP := [([w64,w74,w99],[1,3,5,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_G2x0_ok : K true s10_T s10_t 1 s10_D1 s10_G2x0 = true := rfl
noncomputable def s10_D2 : BTree StP := (BL s10_G2x0)
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := (LL s10_B s10_W s10_I1 s10_G2x0_ok)
theorem s10_L : LowN true s10_R s10_T 3 := lowSearchT s10_B s10_I2 0 rfl
def s11_T : Nat := 0x00ac00ac00ac00ac
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_slice : SliceN true s11_R s11_T (0x00000000000000ff,3,[0,1,2]) := mkSlice (w := 0) s11_B s10_B s10_L rfl
theorem s11_L : LowN true s11_R s11_T 4 := lowProjected (k := 3) s11_B s11_slice (by decide)
def s12_T : Nat := 0xaac0aac0aac0aac0
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_slice : SliceN true s12_R s12_T (0x000000000000cccc,3,[0,2,3]) := mkSlice (w := 2) s12_B s10_B s10_L rfl
theorem s12_L : LowN true s12_R s12_T 4 := lowProjected (k := 3) s12_B s12_slice (by decide)
def s13_T : Nat := 0x0606060606060606
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_slice : SliceN true s13_R s13_T (0x000000000000000f,3,[0,1]) := mkSlice (w := 0) s13_B s0_B s0_L rfl
theorem s13_L : LowN true s13_R s13_T 4 := lowProjected (k := 3) s13_B s13_slice (by decide)
def s14_T : Nat := 0x000eaac0000eaac0
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0x00000000cccccccc,6,[0,2,3,4]),(0x00000000aaaaaaaa,6,[1,3,2,4]),(0x000000000f0f0f0f,6,[0,1,4,3]),(0x0000000003030303,4,[0,3,4]),(0x0000000000550055,4,[1,2,4]),(0x0000000088888888,4,[2,3,4]),(0x0000000033333333,5,[0,3,2,4]),(0x0000000055555555,5,[1,2,4,3]),(0x0000000002020202,3,[3,4]),(0x0000000000ff00ff,6,[1,0,4,2]),(0x0000000000aa00aa,4,[1,4,2]),(0x0000000022222222,4,[3,2,4]),(0x00000000f0f0f0f0,4,[0,1,3,4]),(0x000000000000ffff,4,[0,1,2,3]),(0x000000000000f0f0,3,[0,1,3]),(0x000000000c0c0c0c,4,[0,4,3]),(0x0000000044444444,4,[2,4,3]),(0x000000000000cccc,3,[0,2,3]),(0x0000000000440044,3,[2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_Y : ∀ q ∈ s14_Z, SliceN true s14_R s14_T q := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s14_B s3_B s3_L rfl,mkSlice (w := 1) s14_B s4_B s4_L rfl,mkSlice (w := 0) s14_B s6_B s6_L rfl,mkSlice (w := 0) s14_B s5_B s5_L rfl,mkSlice (w := 0) s14_B s5_B s5_L rfl,mkSlice (w := 3) s14_B s2_B s2_L rfl,mkSlice (w := 0) s14_B s7_B s7_L rfl,mkSlice (w := 0) s14_B s8_B s8_L rfl,mkSlice (w := 1) s14_B s0_B s0_L rfl,mkSlice (w := 0) s14_B s6_B s6_L rfl,mkSlice (w := 1) s14_B s1_B s1_L rfl,mkSlice (w := 1) s14_B s9_B s9_L rfl,mkSlice (w := 4) s14_B s11_B s11_L rfl,mkSlice (w := 0) s14_B s12_B s12_L rfl,mkSlice (w := 4) s14_B s10_B s10_L rfl,mkSlice (w := 2) s14_B s1_B s1_L rfl,mkSlice (w := 2) s14_B s13_B s13_L rfl,mkSlice (w := 2) s14_B s10_B s10_L rfl,mkSlice (w := 2) s14_B s0_B s0_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(1,1,2)]))) (RN (RL (1,[(1,1,2)])) (RL (1,[(1,2,3),(2,4,0)])))) (RN (RN (RL (7,[(2,0,3)])) (RL (9,[(2,1,3),(3,4,2)]))) (RL (9,[(2,2,3)])))) (RN (RN (RN (RL (2,[(3,0,1)])) (RL (4,[(2,0,1)]))) (RL (1,[(2,0,2)]))) (RN (RN (RL (0,[(0,0,3)])) (RL (2,[(0,2,3)]))) (RL (0,[(1,2,3)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (9,[(0,0,3)]))) (RN (RL (6,[(3,2,3)])) (RL (1,[(3,1,3)])))) (RN (RN (RL (1,[(2,0,3)])) (RL (2,[(1,2,3)]))) (RL (1,[(0,0,3)])))) (RN (RN (RN (RL (2,[(2,0,3)])) (RL (1,[(1,1,2),(1,1,3),(1,5,0)]))) (RL (9,[(1,2,3)]))) (RN (RN (RL (0,[(2,0,3)])) (RL (1,[(1,2,3),(0,4,0)]))) (RL (1,[(2,0,3),(1,4,1)])))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (1,[(1,1,2),(0,4,0)]))) (RN (RL (7,[(2,0,1)])) (RL (9,[(1,1,3),(3,4,2)])))) (RN (RN (RL (2,[(1,0,2),(2,4,3)])) (RL (9,[(3,2,3)]))) (RL (18,[])))) (RN (RN (RN (RL (9,[])) (RL (9,[(3,1,2)]))) (RL (1,[(1,0,1)]))) (RN (RN (RL (2,[(2,0,2)])) (RL (1,[(3,1,2)]))) (RL (1,[(1,1,3)]))))) (RN (RN (RN (RN (RL (6,[])) (RL (9,[(1,0,2),(0,4,3)]))) (RL (9,[(2,0,3)]))) (RN (RN (RL (1,[(1,2,3)])) (RL (9,[(3,2,3),(2,2,3)]))) (RL (4,[(0,0,2)])))) (RN (RN (RN (RL (11,[])) (RL (9,[(0,1,2)]))) (RL (0,[(1,1,3)]))) (RN (RN (RL (15,[])) (RL (9,[(1,2,3),(2,4,0)]))) (RL (9,[(2,0,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (2,[(2,1,2)]))) (RN (RL (7,[(1,1,3)])) (RL (0,[(1,2,3),(0,4,0)])))) (RN (RN (RL (12,[])) (RL (7,[(1,1,3),(1,2,3)]))) (RL (9,[(3,0,1)])))) (RN (RN (RN (RL (8,[])) (RL (1,[(1,1,2),(1,1,3)]))) (RL (2,[(1,1,3)]))) (RN (RN (RL (14,[])) (RL (2,[(2,2,3)]))) (RL (0,[(1,2,3),(1,1,2)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (9,[(3,0,3)]))) (RL (9,[(1,0,2),(2,4,3)]))) (RN (RN (RL (2,[(0,0,2)])) (RL (2,[(1,2,3),(0,4,1)]))) (RL (9,[(0,0,2)])))) (RN (RN (RN (RL (0,[(2,0,2)])) (RL (2,[(1,2,3),(0,4,0)]))) (RL (17,[]))) (RN (RN (RL (2,[(1,0,2)])) (RL (13,[(0,1,2)]))) (RL (4,[(2,0,2)])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (4,[(0,0,1)]))) (RN (RL (0,[(3,1,3)])) (RL (0,[(1,2,3),(2,4,0)])))) (RN (RN (RL (6,[(2,0,1)])) (RL (9,[(0,2,3)]))) (RL (2,[(0,1,2)])))) (RN (RN (RN (RL (10,[])) (RL (9,[(2,1,3),(0,4,2)]))) (RL (7,[(1,0,3)]))) (RN (RN (RL (1,[(3,2,3)])) (RL (0,[(2,1,2)]))) (RL (9,[(3,0,2)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (2,[(0,1,3)]))) (RL (16,[]))) (RN (RN (RL (13,[])) (RL (2,[(1,2,3),(2,4,0)]))) (RL (2,[(0,1,2),(1,4,3)])))) (RN (RN (RN (RL (1,[(2,0,1)])) (RL (0,[(1,1,2),(1,2,3),(2,5,0)]))) (RL (9,[(1,2,3),(0,4,0)]))) (RN (RN (RL (6,[(1,1,2)])) (RL (2,[(3,1,2)]))) (RL (9,[(0,2,3),(3,4,0)]))))))))
def s14_t : Tabs := (101,85,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RN (RN (RN (RN (RL (17,16)) (RL (6,16))) (RL (9,4))) (RN (RN (RL (6,5)) (RL (17,20))) (RL (6,1)))) (RN (RN (RN (RL (17,25)) (RL (9,16))) (RL (13,21))) (RN (RL (9,10)) (RL (9,27))))) (RN (RN (RN (RN (RL (18,16)) (RL (7,4))) (RL (11,23))) (RN (RN (RL (18,24)) (RL (19,27))) (RL (11,8)))) (RN (RN (RN (RL (11,10)) (RL (13,1))) (RL (13,4))) (RN (RL (18,26)) (RL (9,23)))))) (RN (RN (RN (RN (RN (RL (6,4)) (RL (6,31))) (RL (9,0))) (RN (RN (RL (13,29)) (RL (19,23))) (RL (6,20)))) (RN (RN (RN (RL (9,1)) (RL (11,1))) (RL (17,5))) (RN (RL (9,29)) (RL (11,25))))) (RN (RN (RN (RN (RL (6,22)) (RL (7,12))) (RL (7,23))) (RN (RL (17,23)) (RL (18,0)))) (RN (RN (RN (RL (18,22)) (RL (13,23))) (RL (17,0))) (RN (RL (13,5)) (RL (18,8))))))) (RN (RN (RN (RN (RN (RN (RL (17,21)) (RL (6,30))) (RL (11,27))) (RN (RN (RL (13,12)) (RL (17,27))) (RL (6,8)))) (RN (RN (RN (RL (6,14)) (RL (9,20))) (RL (9,3))) (RN (RL (9,21)) (RL (11,3))))) (RN (RN (RN (RN (RL (6,2)) (RL (7,8))) (RL (6,23))) (RN (RL (6,0)) (RL (11,21)))) (RN (RN (RN (RL (6,10)) (RL (13,14))) (RL (15,14))) (RN (RL (6,12)) (RL (17,2)))))) (RN (RN (RN (RN (RN (RL (9,8)) (RL (7,1))) (RL (13,25))) (RN (RN (RL (9,5)) (RL (19,25))) (RL (7,2)))) (RN (RN (RN (RL (7,5)) (RL (13,0))) (RL (18,20))) (RN (RL (7,3)) (RL (7,22))))) (RN (RN (RN (RN (RL (9,25)) (RL (7,16))) (RL (9,12))) (RN (RL (18,2)) (RL (9,2)))) (RN (RN (RN (RL (17,1)) (RL (17,8))) (RL (18,10))) (RN (RL (13,8)) (RL (6,3)))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s14_D2 : BTree StP := BL []
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := levelEmpty
noncomputable def s14_G3x0 : List StP := [([w5,w62,w127,w129],[3,33,2,6,26,51,47,162])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G3x0_ok : K true s14_T s14_t 2 s14_D2 s14_G3x0 = true := rfl
noncomputable def s14_D3 : BTree StP := (BL s14_G3x0)
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := (LL s14_B s14_W s14_I2 s14_G3x0_ok)
noncomputable def s14_G4x0 : List StP := [([w4,w64,w74,w126,w134],[6,26,3,1,4,24,16,17,44,2,14])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G4x0_ok : K true s14_T s14_t 3 s14_D3 s14_G4x0 = true := rfl
noncomputable def s14_G4x1 : List StP := [([w64,w68,w74,w125,w134],[4,6,14,37,11,13,26,22,7,153]),([w62,w74,w125,w127,w134],[3,4,6,26,14,25,73,33,54,63,55,2,7,24,161]),([w4,w62,w74,w127,w134],[3,1,14,4,24,26,54,6,25,33,2,23,55]),([w62,w74,w126,w127,w129],[3,4,1,26,24,5,25,14,2,0]),([w7,w16,w64,w127,w129],[11,1,2,7,3,50,20,17,5,70,61,35,38]),([w48,w74,w116,w127,w129],[3,5,6,7,9,4,1,14,33,74]),([w16,w64,w99,w118,w129],[4,9,3,8,7,11,31,1,40,32])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G4x1_ok : K true s14_T s14_t 3 s14_D3 s14_G4x1 = true := rfl
noncomputable def s14_G4x2 : List StP := [([w16,w64,w74,w116,w129],[6,9,3,15,11,7,8,17,69]),([w62,w73,w99,w115,w129],[3,4,10,9,7,8,2,25,32,22])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G4x2_ok : K true s14_T s14_t 3 s14_D3 s14_G4x2 = true := rfl
noncomputable def s14_G4x3 : List StP := [([w51,w74,w125,w127,w134],[3,4,6,26,33,53,80,14,54,63,62,2,38,35,166]),([w9,w16,w64,w127,w129],[11,8,1,7,2,3,50,17,23,33,20,35]),([w59,w74,w116,w127,w129],[3,6,9,8,7,5,25,4,33]),([w16,w62,w74,w99,w129],[10,9,35,3,7,8,2,56,76,23]),([w64,w73,w115,w116,w129],[22,1,8,7,4,15,2,49,21,9,14])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G4x3_ok : K true s14_T s14_t 3 s14_D3 s14_G4x3 = true := rfl
noncomputable def s14_G4x4 : List StP := [([w4,w51,w74,w127,w134],[3,1,33,4,47,26,54,6,53,14,2,23,62]),([w5,w64,w127,w129,w134],[3,2,6,4,5,1,17,33,16,0]),([w16,w64,w99,w123,w129],[30,1,11,7,3,8,21,71,40,32,5]),([w6,w9,w64,w115,w129],[4,1,22,8,7,23,2,9,16,49,50])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G4x4_ok : K true s14_T s14_t 3 s14_D3 s14_G4x4 = true := rfl
noncomputable def s14_G4x5 : List StP := [([w64,w74,w115,w125,w130],[65,13,14,11,7,6,2,16,72,37,8]),([w25,w64,w115,w123,w129],[4,1,50,21,22,5,8,11]),([w64,w71,w115,w116,w129],[22,1,8,7,4,15,2,49,21,9,10]),([w62,w71,w99,w115,w129],[3,4,10,9,7,8,2,78,32,22])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G4x5_ok : K true s14_T s14_t 3 s14_D3 s14_G4x5 = true := rfl
noncomputable def s14_D4 : BTree StP := (BN (BN (BN (BN (BN (BL s14_G4x0) (BN (BL s14_G4x1) (BL s14_G4x2))) (BN (BL s14_G4x3) (BL s14_G4x4))) (BL [])) (BL [])) (BL s14_G4x5))
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := (LN (LN (LN (LN (LN (LL s14_B s14_W s14_I3 s14_G4x0_ok) (LN (LL s14_B s14_W s14_I3 s14_G4x1_ok) (LL s14_B s14_W s14_I3 s14_G4x2_ok))) (LN (LL s14_B s14_W s14_I3 s14_G4x3_ok) (LL s14_B s14_W s14_I3 s14_G4x4_ok))) levelEmpty) levelEmpty) (LL s14_B s14_W s14_I3 s14_G4x5_ok))
noncomputable def s14_G5x0 : List StP := [([w64,w74,w125,w127,w134],[3,4,6,14,16,26,12,5,13,28,37,2,7,48,111,90,134,0]),([w4,w64,w74,w127,w134],[1,5,16,14,12,26,15,13,2,37,6,111,167,168,0]),([w51,w74,w99,w127,w129,w134],[3,5,4,8,45,1,41,9,32,40,10,6,33,48,38,173]),([w25,w64,w71,w115,w129],[1,5,9,10,46,15,7,27,2,68,8,179,122,0]),([w64,w74,w115,w116,w129,w135],[3,1,8,7,4,15,6,2,17,52,21,9,14,172,0]),([w15,w62,w74,w99,w129,w134],[3,2,6,5,4,1,41,25,35,66,164]),([w51,w74,w99,w115,w129,w135],[3,4,45,2,8,38,1,53,32,23,21,9,6,35,47,163,100,185]),([w26,w51,w74,w99,w115,w129],[18,3,45,5,1,9,38,8,2,21])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G5x0_ok : K true s14_T s14_t 4 s14_D4 s14_G5x0 = true := rfl
noncomputable def s14_G5x1 : List StP := [([w64,w74,w122,w127,w129],[3,4,14,6,8,1,2,20,16,15,143,117,140,88]),([w64,w73,w115,w127,w129],[1,5,13,7,14,20,8,15,12,2,11,16,111,133]),([w64,w99,w115,w123,w129],[4,15,7,1,8,3,30,84,2,5,18,12,16,11,133,141,92,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G5x1_ok : K true s14_T s14_t 4 s14_D4 s14_G5x1 = true := rfl
noncomputable def s14_G5x2 : List StP := [([w51,w74,w127,w129,w134],[3,5,6,15,4,26,1,33,13,2,37,14,160,159,165,95,164,0]),([w16,w64,w74,w99,w129,w134],[4,9,3,2,8,11,1,21,6,41,17,32,23,59,42,27,77,7,130,0]),([w6,w16,w64,w74,w115,w129],[4,3,1,7,8,23,2,43,22,14,17,42,11,96,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G5x2_ok : K true s14_T s14_t 4 s14_D4 s14_G5x2 = true := rfl
noncomputable def s14_G5x3 : List StP := [([w64,w99,w115,w121,w129,w132],[4,30,11,18,7,2,3,5,60,36,79,16,131]),([w10,w25,w64,w115,w129,w132],[4,1,3,9,11,23,2,17,30,51,19,22,36,27,122]),([w4,w6,w64,w74,w115],[1,13,5,12,14,6,8,20,24,16,43,9,111,172]),([w16,w42,w64,w99,w115,w129],[3,4,2,1,57,7,11,23,19,103,180,133,0]),([w7,w16,w64,w99,w115,w129],[2,4,1,8,7,3,5,22,30,32,11,133,180,0]),([w48,w74,w99,w115,w116,w129],[3,6,7,5,9,8,4,1,32,21,81,35,161,184,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G5x3_ok : K true s14_T s14_t 4 s14_D4 s14_G5x3 = true := rfl
noncomputable def s14_G5x4 : List StP := [([w21,w64,w74,w115,w116,w129],[34,4,7,22,6,29,9,2,52,5,49,23,8,10,123,120]),([w64,w68,w74,w115,w125,w129],[4,14,6,5,16,2,11,13,47,22,44,55,7,153,156,157,0]),([w6,w64,w68,w74,w115,w129],[4,5,1,6,14,7,8,13,11,15,2,44,9,16,22]),([w62,w74,w127,w129,w134],[2,6,3,26,5,4,1,14,25,33,136,160,163,0]),([w62,w74,w99,w127,w129,w134],[3,5,4,8,10,1,41,9,25,40,32,45,6,14,48,7,163]),([w62,w74,w99,w115,w129,w135],[3,4,10,9,7,8,2,25,32,23,6,24,173,183,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G5x4_ok : K true s14_T s14_t 4 s14_D4 s14_G5x4 = true := rfl
noncomputable def s14_G5x5 : List StP := [([w8,w16,w64,w74,w99,w129],[10,12,15,39,2,8,3,7,11,1,45,35,29,104,105]),([w64,w99,w115,0xff33f030ff33f030,w129,w132],[4,11,1,31,2,7,19,18,23,3,36,22,55,133]),([w64,w68,w74,w127,w129,w134],[4,14,26,20,13,37,2,1,3,6,44,5,7,157,0]),([w64,w74,w126,w127,w129,w134],[3,1,4,5,26,6,17,2,14,16,95,169,143,170,0]),([w16,w64,w74,w127,w129],[14,4,3,11,15,8,7,1,20,5,12,13,103,130,168,0]),([w64,w74,w116,w127,w129],[3,4,14,6,9,7,8,5,20,1,12,13,134,103,0]),([w59,w74,w99,w115,w116,w129],[3,6,7,8,4,5,9,25,40,1,21,15,10,184,161,0]),([w26,w62,w74,w99,w115,w129],[18,3,10,9,5,7,8,4,2,25]),([w15,w51,w74,w99,w129,w134],[3,2,6,4,1,82,9,41,53,32,10,59,8,56,35,67,160])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G5x5_ok : K true s14_T s14_t 4 s14_D4 s14_G5x5 = true := rfl
noncomputable def s14_G5x6 : List StP := [([w64,w72,w74,w127,w129,w134],[4,6,2,26,13,37,15,20,5,136]),([w0,w64,w74,w127,w129,w134],[4,2,6,5,26,20,3,25,136,159]),([w9,w16,w64,w99,w115,w129],[2,8,7,4,1,3,17,23,31,32,11,180,133,0]),([w64,w73,w99,w115,w129,w134],[3,4,2,5,1,9,8,17,21,27,7,111,100,171,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G5x6_ok : K true s14_T s14_t 4 s14_D4 s14_G5x6 = true := rfl
noncomputable def s14_G5x7 : List StP := [([w2,w64,w74,w127,w129,w134],[4,2,6,20,14,13,1,3,37,26,5,61,16]),([w64,w71,w99,w115,w129,w134],[3,4,2,5,1,9,8,17,21,27,7,111,178,137,0]),([w64,w99,w115,w123,w129,w132],[4,1,30,3,2,21,5,18,36,7,11,8,133,180,0]),([w64,w99,w115,w118,w129,w132],[4,3,31,1,2,9,7,18,17,23,36,22,30,19,8,180,133,0]),([w64,w74,w115,w116,w129,w132],[3,1,4,15,9,36,7,6,2,17,21,10,8,96,0]),([w16,w25,w64,w74,w115,w129],[4,3,1,6,11,2,7,27,14,23,8,17,42,96,122,0]),([w62,w74,w99,w115,w129,w132],[3,4,10,9,18,7,2,19,25,23,36,6,8,183,164,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G5x7_ok : K true s14_T s14_t 4 s14_D4 s14_G5x7 = true := rfl
noncomputable def s14_G5x8 : List StP := [([w64,w99,w115,w121,w129],[4,15,30,3,7,11,16,18,2,1,5,19,12,21,133,131]),([w64,w71,w115,w127,w129],[1,5,46,7,10,20,8,15,12,2,11,16,111,133]),([w4,w25,w64,w74,w115],[1,5,9,14,13,6,27,24,16,12,8,111,172]),([w16,w64,w71,w99,w115,w129],[4,3,2,8,7,1,11,17,23,103,133,180,0]),([w25,w59,w74,w99,w115,w129],[4,3,10,9,5,1,6,15,8,25,40,7,27]),([w25,w62,w74,w99,w115,w129],[4,3,10,9,5,1,6,2,8,25,40,7,27])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G5x8_ok : K true s14_T s14_t 4 s14_D4 s14_G5x8 = true := rfl
noncomputable def s14_G5x9 : List StP := [([w64,w74,w115,0xfff03330fff03330,w127,w129],[4,5,8,16,14,20,13,6,52,47,3,22,57,58,2,149]),([w64,w74,w115,w127,w129,w130],[4,5,1,14,2,20,7,13,44,51,3,11,37,6,8,133,156,0]),([0x000ccccc000ccccc,w64,w115,w127,w129],[5,1,13,8,24,20,14,12,2,6,11,111,149])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G5x9_ok : K true s14_T s14_t 4 s14_D4 s14_G5x9 = true := rfl
noncomputable def s14_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s14_G5x0) (BL s14_G5x1)) (BN (BL s14_G5x2) (BL s14_G5x3))) (BN (BL s14_G5x4) (BN (BL s14_G5x5) (BL s14_G5x6)))) (BL [])) (BL [])) (BN (BL s14_G5x7) (BN (BL s14_G5x8) (BL s14_G5x9))))
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := (LN (LN (LN (LN (LN (LN (LL s14_B s14_W s14_I4 s14_G5x0_ok) (LL s14_B s14_W s14_I4 s14_G5x1_ok)) (LN (LL s14_B s14_W s14_I4 s14_G5x2_ok) (LL s14_B s14_W s14_I4 s14_G5x3_ok))) (LN (LL s14_B s14_W s14_I4 s14_G5x4_ok) (LN (LL s14_B s14_W s14_I4 s14_G5x5_ok) (LL s14_B s14_W s14_I4 s14_G5x6_ok)))) levelEmpty) levelEmpty) (LN (LL s14_B s14_W s14_I4 s14_G5x7_ok) (LN (LL s14_B s14_W s14_I4 s14_G5x8_ok) (LL s14_B s14_W s14_I4 s14_G5x9_ok))))
noncomputable def s14_G6x0 : List StP := [([w64,0xc4c4c4c4c4c4c4c4,w99,w115,w129],[8,12,10,7,9,46,6,2,1,5,90,94,92]),([w8,w10,w64,w99,w129],[7,3,6,2,12,39,11,1,9,5,95,102]),([w21,w64,w74,w115,w127,w129],[1,8,2,20,4,7,10,3,5,12,16,111,116,117,120]),([w10,w66,w99,w115,w129],[8,4,2,1,6,31,3,56,18,9,136,89]),([w10,w60,w99,w115,w129],[2,31,6,8,5,3,4,1,17,30,9,90,89]),([w60,w74,w99,w115,w129],[10,7,13,6,2,8,3,1,5,9,89,135,93]),([w64,w68,w74,w115,w127,w129],[4,7,8,14,20,5,1,13,2,16,6,44,11,117,154,111,153,152,155,157,0]),([0x000c000c000c000c,w64,w74,w115,w127,w129],[1,7,13,3,14,20,8,24,2,12,5,22,111,116,117,118,90,158,124]),([w51,w74,w99,w115,w129,w134],[3,6,5,4,15,9,8,29,13,18,2,34,19,35,160,144,164,100,185,173,0]),([w26,w64,w74,w99,w115,w129,w134],[18,3,5,1,9,19,8,2,17,21,6,7,111,170,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G6x0_ok : K true s14_T s14_t 5 s14_D5 s14_G6x0 = true := rfl
noncomputable def s14_G6x1 : List StP := [([w64,w74,w99,w115,w122,w129],[13,34,1,6,16,3,29,2,15,12,85,89,139,140,87,142,109,0]),([w64,w74,w99,w115,0xff00ffccff00ffcc,w129],[1,2,5,18,8,10,58,16,6,34,19,131,92,148,147,146,88,103])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G6x1_ok : K true s14_T s14_t 5 s14_D5 s14_G6x1 = true := rfl
noncomputable def s14_G6x2 : List StP := [([0xaaaaa0a0aaaaa0a0,w64,w74,w99,w115,w129,w132],[3,10,7,15,2,12,31,11,18,19,6,95,125]),([w62,w74,w99,w115,w129],[2,9,8,3,4,6,10,7,5,25,18,125,164,163,0]),([w64,w74,w99,w115,w129,w134,w135],[3,4,2,5,1,9,8,17,21,27,6,7,111,170,90,144,142,168,0]),([w15,w64,w74,w99,w129,w134],[1,5,6,2,12,10,11,9,13,8,29,34,111,90,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G6x2_ok : K true s14_T s14_t 5 s14_D5 s14_G6x2 = true := rfl
noncomputable def s14_G6x3 : List StP := [([w4,w64,w74,w115,w127,w129],[1,5,13,14,20,24,15,12,2,16,6,7,9,111,168,119,118,117,150,88,0]),([w6,w64,w74,w115,w127,w129],[1,5,13,14,20,7,8,6,12,2,16,28,11,111,134,119,118,117,150,0]),([w64,w74,w99,w115,w125,w129],[1,3,18,11,10,24,6,16,12,28,43,48,7,131,174,169,93,87,86,92]),([w4,w64,w74,w99,w115,w129],[1,5,9,2,10,13,24,12,15,16,6,7,111,168,93,87,92,86,0]),([w6,w64,w74,w99,w115,w129],[4,3,6,10,7,8,1,5,11,12,13,2,9,16,28,103,134,109,93,87,92,86,175]),([w16,w64,w74,w99,w115,w129],[4,3,2,8,7,11,1,12,15,58,13,5,6,10,175,130,92,86,93,87,103,0]),([w64,w74,w99,w115,w116,w129],[3,4,6,7,8,29,5,12,28,9,13,1,2,10,134,170,93,87,92,86,109,0]),([w26,w64,w74,w99,w115,w129],[4,5,9,8,10,7,12,6,1,13,2,103,170,134,93,87,92,86])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G6x3_ok : K true s14_T s14_t 5 s14_D5 s14_G6x3 = true := rfl
noncomputable def s14_G6x4 : List StP := [([w64,w71,w99,w115,w129,w132],[10,4,7,46,3,11,5,19,1,9,95,103,181,133,0]),([w62,w74,w99,w115,w129,w134],[2,3,6,4,8,29,5,1,19,25,18,9,10,136,160,163,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G6x4_ok : K true s14_T s14_t 5 s14_D5 s14_G6x4 = true := rfl
noncomputable def s14_G6x5 : List StP := [([w21,w64,w74,w99,w115,w129,w134],[4,9,8,2,3,29,13,34,5,6,1,22,27,7,111,116,92,125,126]),([w64,w74,w127,w129,w134],[3,4,6,2,5,26,14,1,20,12,90,111,143,159,88,170,0]),([w64,w74,w115,w125,w127,w129],[1,5,13,14,20,24,6,12,16,28,11,2,7,43,111,169,118,90,150,117,88,0]),([w64,w74,w115,w127,w129,w135],[1,5,13,14,20,7,8,15,12,2,9,43,6,16,111,130,90,118,150,117,0]),([w64,w74,w99,w127,w129,w134],[1,5,12,29,8,10,31,13,9,41,34,48,111,170,90,0]),([w64,w74,w99,w115,w129,w135],[3,4,15,10,9,7,8,1,12,2,13,5,6,11,16,103,130,93,87,92,86,170,168]),([w64,w74,w99,0xf0fff0f0f0fff0f0,w115,w129],[4,11,7,8,5,10,12,15,13,2,6,111,130,92,86,93,87])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G6x5_ok : K true s14_T s14_t 5 s14_D5 s14_G6x5 = true := rfl
noncomputable def s14_G6x6 : List StP := [([w64,w72,w74,w99,w115,w129,w134],[4,6,9,8,2,29,13,34,15,5,11,136,100,0]),([w0,w64,w74,w99,w115,w129,w134],[4,2,6,5,1,9,8,3,25,21,11,136,100,144,131,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G6x6_ok : K true s14_T s14_t 5 s14_D5 s14_G6x6 = true := rfl
noncomputable def s14_G6x7 : List StP := [([w25,w64,w74,w115,w129,w132],[1,9,3,4,6,5,11,15,10,7,28,19,2,36,12,27,131,103,96,0]),([w25,0xa0a0aaaaa0a0aaaa,w64,w74,w99,w115,w129],[3,10,9,1,5,6,7,12,28,39,11,15,24,4,27,113,93])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G6x7_ok : K true s14_T s14_t 5 s14_D5 s14_G6x7 = true := rfl
noncomputable def s14_G6x8 : List StP := [([w42,w64,w99,w115,w129,w132],[4,10,1,9,3,15,7,19,12,11,22,103,181,132,137,125,182,180,0]),([w16,w64,w74,w99,w115,w129,w132],[4,3,1,2,19,7,11,17,23,42,36,8,103,89,132,130,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G6x8_ok : K true s14_T s14_t 5 s14_D5 s14_G6x8 = true := rfl
noncomputable def s14_G6x9 : List StP := [([w21,w25,w64,w74,w115,w129],[4,9,10,1,2,27,7,5,116,122,120,103,0]),([w10,w25,w64,w99,w115,w129],[4,31,9,3,5,1,18,17,30,19,2,95,134,0]),([w25,w64,w74,w99,w115,w116,w129],[4,3,5,9,1,6,7,19,8,17,21,27,103,134,113,0]),([w25,w64,w74,w99,w115,w129,w134],[4,3,5,9,1,6,2,8,17,21,19,27,7,111,169,113,88,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G6x9_ok : K true s14_T s14_t 5 s14_D5 s14_G6x9 = true := rfl
noncomputable def s14_G6x10 : List StP := [([w8,w64,w74,w99,w115,w129,w132],[3,15,7,10,4,2,12,39,1,18,19,6,95,97,93,99,0]),([w64,w74,w99,0xfafaf0f0fafaf0f0,w115,w129],[19,12,5,24,10,11,4,2,18,83,9,90,108,107,92,86,109]),([w64,w74,w99,0xf0f0fafaf0f0fafa,w115,w129],[19,12,5,24,10,9,18,1,28,46,90,103,112,92,86]),([w1,w64,w74,w99,w115,w129,w132],[3,10,11,2,1,7,12,4,39,15,38,5,6,9,112,100,103,93,114]),([w64,w99,w115,w124,w129,w132],[4,1,30,3,15,7,42,2,5,19,12,6,11,21,127,132,130,129,128,131,0]),([w10,w64,w99,w115,w129,w132],[4,31,3,7,1,11,5,18,9,17,30,6,95,130,136,0]),([w64,w74,w115,w127,w129,w132],[1,5,13,15,10,31,7,36,12,2,11,43,6,8,111,130,150,119,118,117,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G6x10_ok : K true s14_T s14_t 5 s14_D5 s14_G6x10 = true := rfl
noncomputable def s14_G6x11 : List StP := [([0x4444cccc4444cccc,w64,w99,w115,w129],[10,12,2,9,5,4,6,1,90,89]),([w34,w74,w99,w115,w129],[10,12,28,9,2,4,1,5,90,89]),([w64,w69,w74,w99,w115,w129,w134],[4,6,3,15,9,29,8,2,17,1,5,34,59,41,10,16,125,144,90,138,145,92,111]),([w2,w64,w74,w115,w127,w129],[4,1,14,6,8,5,16,2,13,20,3,11,117,150,148,147,118,103,151,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G6x11_ok : K true s14_T s14_t 5 s14_D5 s14_G6x11 = true := rfl
noncomputable def s14_G6x12 : List StP := [([w8,w25,w64,w74,w99,w115,w129],[3,6,7,4,10,5,29,12,28,39,1,2,95,93,97]),([w1,w25,w64,w74,w99,w115,w129],[3,10,9,6,1,5,12,28,11,7,4,39,2,24,38,115,93,87,112]),([w25,w64,w99,w115,w124,w129],[1,21,3,18,5,6,7,30,28,2,42,12,39,11,131,134,127,129,128]),([w64,w69,w74,w115,w127,w129],[1,13,6,3,8,14,20,2,12,15,5,7,51,11,111,139,117,118,90,140,0]),([w2,w64,w74,w99,w115,w129,w134],[4,2,6,9,5,1,3,34,8,57,16,131,92,125,106,0]),([w25,w64,w74,w115,w127,w129],[1,5,13,6,14,20,7,27,12,2,8,28,11,111,134,119,118,117,150,122,0]),([w64,w71,w99,w115,w129],[15,10,7,3,4,8,1,9,17,100,137,133,111,0]),([w64,w74,w99,w115,w129,w132,w134],[3,4,2,1,9,5,17,21,19,36,6,8,7,111,88,108,142,96,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G6x12_ok : K true s14_T s14_t 5 s14_D5 s14_G6x12 = true := rfl
noncomputable def s14_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s14_G6x0) (BL s14_G6x1)) (BL s14_G6x2)) (BN (BN (BL s14_G6x3) (BL s14_G6x4)) (BN (BL s14_G6x5) (BL s14_G6x6)))) (BL [])) (BL s14_G6x7)) (BN (BN (BN (BL s14_G6x8) (BN (BL s14_G6x9) (BL s14_G6x10))) (BL s14_G6x11)) (BL s14_G6x12)))
theorem s14_I6 : LevelNT true s14_T 6 s14_D6 := (LN (LN (LN (LN (LN (LN (LL s14_B s14_W s14_I5 s14_G6x0_ok) (LL s14_B s14_W s14_I5 s14_G6x1_ok)) (LL s14_B s14_W s14_I5 s14_G6x2_ok)) (LN (LN (LL s14_B s14_W s14_I5 s14_G6x3_ok) (LL s14_B s14_W s14_I5 s14_G6x4_ok)) (LN (LL s14_B s14_W s14_I5 s14_G6x5_ok) (LL s14_B s14_W s14_I5 s14_G6x6_ok)))) levelEmpty) (LL s14_B s14_W s14_I5 s14_G6x7_ok)) (LN (LN (LN (LL s14_B s14_W s14_I5 s14_G6x8_ok) (LN (LL s14_B s14_W s14_I5 s14_G6x9_ok) (LL s14_B s14_W s14_I5 s14_G6x10_ok))) (LL s14_B s14_W s14_I5 s14_G6x11_ok)) (LL s14_B s14_W s14_I5 s14_G6x12_ok)))
noncomputable def s14_G7x0 : List StP := [([w54,w64,w74,w99,w115,w129],[10,2,6,9,13,12,17,91,89,90]),([w19,w64,w74,w99,w115,w129],[10,7,3,5,18,9,4,28,17,6,52,15,95,90,86,0]),([w8,w64,w74,w99,w115,w129],[3,6,7,8,10,2,4,5,29,1,35,97,93,100,99,98,0]),([w61,w64,w74,w99,w115,w129],[2,10,9,12,6,5,4,7,24,1,60,90,100,111,110,86,88,87,0]),([w1,w64,w74,w99,w115,w129],[12,28,10,11,2,5,1,7,24,9,4,38,90,100,114,112,87,0]),([w21,w64,w74,w99,w115,w129],[18,10,7,34,2,1,9,5,6,3,22,116,100,124,111,0]),([w64,w99,w115,w124,w129],[6,4,7,1,2,30,16,21,3,18,5,11,96,86,128,90,127,0]),([w10,w64,w99,w115,w129],[4,2,8,7,6,3,5,31,12,18,1,9,30,96,89,136,101,86,0]),([w10,w64,w74,w99,w115,w129],[8,4,2,1,6,13,31,3,10,75,9,136,89,87,86,0]),([w64,w74,w115,w127,w129],[3,4,7,1,8,6,2,14,5,12,20,16,11,96,150,90,118,88,0]),([w64,w74,w99,w115,w127,w129],[3,4,7,1,10,16,5,18,17,31,8,88,96,118,150,90,89,111,0]),([w13,w64,w74,w115,w129],[4,5,8,7,12,6,2,29,11,13,1,14,96,88,90,176,89,177])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G7x0_ok : K true s14_T s14_t 6 s14_D6 s14_G7x0 = true := rfl
noncomputable def s14_G7x1 : List StP := [([w64,w74,w99,w115,w129,w134],[3,4,6,2,5,8,29,1,18,9,19,17,10,96,142,144,90,170,92,87,0]),([w15,w64,w74,w99,w115,w129],[4,3,6,2,5,1,8,11,10,12,34,19,9,96,131,90,111,186,175,92,86,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G7x1_ok : K true s14_T s14_t 6 s14_D6 s14_G7x1 = true := rfl
noncomputable def s14_G7x2 : List StP := [([w64,w69,w74,w99,w115,w129],[10,15,29,13,3,1,19,16,6,5,89,100,86,139,87,109,0]),([w2,w64,w74,w99,w115,w129],[10,13,6,19,5,1,16,9,3,2,89,100,86,148,131,0]),([w64,w74,w99,w115,w129,w132],[3,4,10,1,11,7,19,15,2,5,9,17,6,88,108,132,89,130,111,93,86,0]),([w25,w64,w74,w99,w115,w129],[4,3,10,9,1,5,7,19,6,2,17,64,88,113,121,89,134,109,93,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G7x2_ok : K true s14_T s14_t 6 s14_D6 s14_G7x2 = true := rfl
noncomputable def s14_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s14_G7x0) (BL [])) (BL [])) (BL s14_G7x1)) (BL [])) (BL [])) (BL s14_G7x2))
theorem s14_I7 : LevelNT true s14_T 7 s14_D7 := (LN (LN (LN (LN (LN (LN (LL s14_B s14_W s14_I6 s14_G7x0_ok) levelEmpty) levelEmpty) (LL s14_B s14_W s14_I6 s14_G7x1_ok)) levelEmpty) levelEmpty) (LL s14_B s14_W s14_I6 s14_G7x2_ok))
noncomputable def s14_G8x0 : List StP := [([w64,w74,w99,w115,w129],[3,4,6,10,9,7,8,2,1,5,13,18,87,86,88,96,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G8x0_ok : K true s14_T s14_t 7 s14_D7 s14_G8x0 = true := rfl
noncomputable def s14_D8 : BTree StP := (BL s14_G8x0)
theorem s14_I8 : LevelNT true s14_T 8 s14_D8 := (LL s14_B s14_W s14_I7 s14_G8x0_ok)
theorem s14_L : LowN true s14_R s14_T 9 := lowSearchT s14_B s14_I8 0 rfl
def s15_T : Nat := 0x0aaae0000aaae000
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,1,17)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_slice : SliceN true s15_R s15_T (0x00000000f0f0f0f0,6,[0,1,3,4]) := mkSlice (w := 4) s15_B s6_B s6_L rfl
theorem s15_L : LowN true s15_R s15_T 7 := lowProjected (k := 6) s15_B s15_slice (by decide)
def s16_T : Nat := 0x03ececec03ececec
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,16,24),(4,8,24)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_slice : SliceN true s16_R s16_T (0x00000000ff00ff00,6,[0,1,2,4]) := mkSlice (w := 8) s16_B s4_B s4_L rfl
theorem s16_L : LowN true s16_R s16_T 7 := lowProjected (k := 6) s16_B s16_slice (by decide)
def s17_T : Nat := 0x6a6a6a6a6a6a6a6a
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_slice : SliceN true s17_R s17_T (0x00000000000000cc,3,[0,2]) := mkSlice (w := 2) s17_B s0_B s0_L rfl
theorem s17_L : LowN true s17_R s17_T 4 := lowProjected (k := 3) s17_B s17_slice (by decide)
def s18_T : Nat := 0x06ac06ac06ac06ac
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0x0000000000003333,4,[0,2,3]),(0x000000000000aaaa,4,[1,2,3]),(0x0000000000000f0f,4,[1,0,3]),(0x000000000000cccc,3,[3,2,0]),(0x000000000000ff00,4,[0,1,2]),(0x00000000000000ff,3,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_Y : ∀ q ∈ s18_Z, SliceN true s18_R s18_T q := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s18_B s5_B s5_L rfl,mkSlice (w := 1) s18_B s2_B s2_L rfl,mkSlice (w := 0) s18_B s17_B s17_L rfl,phaseSlice (w := 2) (flip := true) s10_B s10_L rfl,mkSlice (w := 8) s18_B s13_B s13_L rfl,mkSlice (w := 0) s18_B s10_B s10_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (0,[])) (RL (4,[(1,1,2)]))) (RL (0,[(2,0,2),(2,0,1)]))) (RN (RN (RL (4,[])) (RL (0,[(2,0,2)]))) (RL (0,[(0,0,2)])))) (RN (RN (RN (RL (2,[])) (RL (0,[(0,0,1),(0,0,2)]))) (RL (1,[(2,0,1)]))) (RN (RL (2,[(2,1,2)])) (RL (2,[(0,1,2)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (1,[(1,0,1)]))) (RL (0,[(2,0,1)]))) (RN (RN (RL (5,[])) (RL (0,[(0,0,1)]))) (RL (4,[(1,0,2)])))) (RN (RN (RN (RL (3,[])) (RL (4,[(2,1,2)]))) (RL (4,[(2,0,2),(2,1,2)]))) (RN (RL (4,[(2,0,2)])) (RL (4,[(1,0,2),(1,1,2)]))))))
def s18_t : Tabs := (22,33,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RN (RN (RL (2,0)) (RL (10,14))) (RL (5,0))) (RN (RL (9,13)) (RL (2,12)))) (RN (RN (RL (2,6)) (RL (7,11))) (RN (RL (9,1)) (RL (5,15))))) (RN (RN (RN (RL (3,11)) (RL (2,8))) (RN (RL (9,8)) (RL (3,4)))) (RN (RN (RL (9,11)) (RL (10,12))) (RN (RL (9,0)) (RL (7,13)))))) (RN (RN (RN (RN (RL (5,4)) (RL (5,11))) (RN (RL (2,11)) (RL (3,0)))) (RN (RN (RL (5,1)) (RL (7,15))) (RN (RL (7,6)) (RL (7,4))))) (RN (RN (RN (RL (5,13)) (RL (5,6))) (RN (RL (3,1)) (RL (5,12)))) (RN (RN (RL (2,4)) (RL (2,1))) (RN (RL (10,11)) (RL (9,12))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s18_D2 : BTree StP := BL []
theorem s18_I2 : LevelNT true s18_T 2 s18_D2 := levelEmpty
noncomputable def s18_G3x0 : List StP := [([w8,w19,w21],[10,6,17,3,1,12]),([w58,w64,w102,w110],[1,7,8,3,27,49,48]),([w57,w58,w99,w110],[3,15,8,2,26,18,48,52]),([w57,w58,w74,w99],[2,3,1,5,4,10,20,17,52]),([w64,w102,w110,w115],[8,1,7,2,18,11,25,49])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G3x0_ok : K true s18_T s18_t 2 s18_D2 s18_G3x0 = true := rfl
noncomputable def s18_D3 : BTree StP := (BL s18_G3x0)
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := (LL s18_B s18_W s18_I2 s18_G3x0_ok)
noncomputable def s18_G4x0 : List StP := [([w64,w74,w99,0xf2f2f2f2f2f2f2f2,w115],[1,2,16,4,3,6,12,5,37,36]),([w8,w19,w74,w99],[2,3,1,12,5,10,15,6,40,41,35,42,0]),([w19,w21,w64,w115],[1,7,4,3,17,6,9,11,44,43,36,45,0]),([w58,w64,w74,0xeecceecceecceecc,w99],[5,6,2,14,3,10,31,7,4,21,1]),([w58,w64,w74,w99,w102],[1,7,9,2,4,5,48,47,0]),([w58,w64,w99,w110],[8,1,7,3,2,4,13,10,6,48,51,50,46,0]),([w58,w64,w74,w99,w110],[4,2,3,13,5,10,20,30,8,1,6,48,35,46,0]),([w21,w58,w64,w99],[1,7,6,4,3,2,9,8,10,48,46,53,44]),([w64,w74,w99,w102,w115],[1,2,4,7,9,5,48,47,0]),([w58,w64,w99,w110,w115],[8,1,7,2,3,6,50,48,0]),([w21,w58,w64,w99,w115],[1,7,6,9,2,8,11,3,28,48,53]),([w8,w64,w99,w110],[8,1,12,3,10,4,13,15,2,6,51,50,40,54]),([w8,w64,w74,w99,w110],[4,15,3,10,13,5,2,8,1,6,51,54]),([w8,w21,w64,w99],[1,12,9,4,3,15,6,10,2,8,40,44,53,54,0]),([w57,w64,w99,w110,w115],[13,8,3,11,2,1,18,51,55,0]),([w64,w99,0xfc00fc00fc00fc00,w110,w115],[11,2,8,23,16,6,7,3,19,13,1]),([w57,w64,w74,w99,w115],[1,5,13,3,11,2,12,6,24,32,4,55,36,0]),([0x88aa88aa88aa88aa,w64,w74,w99,w115],[1,5,3,6,12,2,4,15,29,21,40,39]),([w64,w74,w99,0xf3f0f3f0f3f0f3f0,w115],[1,11,3,4,2,16,9,7,5,37,36]),([0xa0aaa0aaa0aaa0aa,w64,w74,w99,w115],[1,5,4,6,12,2,19,40,39])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G4x0_ok : K true s18_T s18_t 3 s18_D3 s18_G4x0 = true := rfl
noncomputable def s18_D4 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s18_G4x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := (LN (LN (LN (LN (LN (LN (LL s18_B s18_W s18_I3 s18_G4x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s18_G5x0 : List StP := [([w33,w64,w74,w99,w115],[5,9,3,4,14,1,16,12,37,34,35,36,38,39,0]),([w19,w64,w74,w99,w115],[1,4,3,7,2,5,14,36,35,41,43,37,39,0]),([w58,w64,w74,w99],[1,5,9,7,4,3,2,10,14,35,48,46,39,38,0]),([w58,w64,w74,w99,w115],[1,5,9,7,2,14,3,38,39,48,34,37,0]),([w8,w64,w74,w99],[1,5,6,12,4,3,15,2,10,38,35,40,54,0]),([w64,w99,w110,w115],[11,2,3,1,7,8,23,13,6,36,51,37,50,34,0]),([w64,w74,w99,w110,w115],[2,3,11,4,5,33,13,1,37,34,51,39,38,0]),([w21,w64,w99,w115],[2,16,4,3,1,7,6,8,9,34,36,44,53,0]),([w39,w64,w74,w99,w115],[2,5,9,11,1,3,22,7,37,34,39,35,36,38,0]),([w24,w64,w74,w99,w115],[2,1,11,7,5,4,6,14,9,22,39,36,35,37,34,38,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G5x0_ok : K true s18_T s18_t 4 s18_D4 s18_G5x0 = true := rfl
noncomputable def s18_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s18_G5x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := (LN (LN (LN (LN (LN (LN (LL s18_B s18_W s18_I4 s18_G5x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s18_G6x0 : List StP := [([w64,w74,w99,w115],[1,2,5,9,3,7,11,4,14,34,35,36,38,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G6x0_ok : K true s18_T s18_t 5 s18_D5 s18_G6x0 = true := rfl
noncomputable def s18_D6 : BTree StP := (BL s18_G6x0)
theorem s18_I6 : LevelNT true s18_T 6 s18_D6 := (LL s18_B s18_W s18_I5 s18_G6x0_ok)
theorem s18_L : LowN true s18_R s18_T 7 := lowSearchT s18_B s18_I6 0 rfl
def s19_T : Nat := 0x002888a0002888a0
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,3,19)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_slice : SliceN true s19_R s19_T (0x00000000aaaaaaaa,7,[1,2,3,4]) := mkSlice (w := 1) s19_B s18_B s18_L rfl
theorem s19_L : LowN true s19_R s19_T 8 := lowProjected (k := 7) s19_B s19_slice (by decide)
def s20_T : Nat := 0xeac8eac8eac8eac8
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_Y : ∀ q ∈ s20_Z, SliceN true s20_R s20_T q := by
  intro q h; cases h
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s20_t : Tabs := (0,9,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RN (RL (3,1)) (RL (9,12))) (RL (6,10))) (RN (RL (6,2)) (RL (9,0)))) (RN (RN (RL (3,2)) (RL (6,12))) (RN (RL (6,4)) (RL (9,1))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s20_D2 : BTree StP := BL []
theorem s20_I2 : LevelNT true s20_T 2 s20_D2 := levelEmpty
noncomputable def s20_G3x0 : List StP := [([w64,w74,w99,w115],[4,2,3,8,1,9,7,6,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G3x0_ok : K true s20_T s20_t 2 s20_D2 s20_G3x0 = true := rfl
noncomputable def s20_D3 : BTree StP := (BL s20_G3x0)
theorem s20_I3 : LevelNT true s20_T 3 s20_D3 := (LL s20_B s20_W s20_I2 s20_G3x0_ok)
theorem s20_L : LowN true s20_R s20_T 4 := lowSearchT s20_B s20_I3 0 rfl
def s21_T : Nat := 0x000eeae0000eeae0
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0x00000000cccccccc,6,[0,2,3,4]),(0x000000000f0f0f0f,6,[0,1,4,3]),(0x0000000055555555,5,[1,2,3,4]),(0x0000000000330033,4,[0,2,4]),(0x0000000000550055,4,[1,2,4]),(0x0000000022222222,4,[2,3,4]),(0x000000000000ffff,4,[0,2,1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_Y : ∀ q ∈ s21_Z, SliceN true s21_R s21_T q := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s21_B s4_B s4_L rfl,mkSlice (w := 0) s21_B s6_B s6_L rfl,mkSlice (w := 0) s21_B s7_B s7_L rfl,mkSlice (w := 0) s21_B s5_B s5_L rfl,mkSlice (w := 0) s21_B s5_B s5_L rfl,mkSlice (w := 1) s21_B s2_B s2_L rfl,mkSlice (w := 0) s21_B s20_B s20_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (6,[]))) (RL (1,[]))) (RN (RN (RL (2,[])) (RL (1,[(2,2,3)]))) (RL (5,[])))) (RN (RN (RN (RL (1,[(3,0,1)])) (RL (0,[(3,2,3)]))) (RL (4,[]))) (RN (RL (3,[])) (RL (1,[(1,2,3)])))))
def s21_t : Tabs := (11,19,s21_C.map (mkCut true s21_Z),(RN (RN (RN (RN (RN (RL (9,1)) (RL (9,8))) (RL (11,10))) (RN (RL (17,21)) (RL (14,30)))) (RN (RN (RN (RL (14,10)) (RL (11,3))) (RL (6,4))) (RN (RL (5,1)) (RL (5,21))))) (RN (RN (RN (RN (RL (9,25)) (RL (9,10))) (RL (18,26))) (RN (RL (18,16)) (RL (17,25)))) (RN (RN (RL (17,16)) (RL (14,12))) (RN (RL (5,4)) (RL (6,22)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s21_D5 : BTree StP := BL []
theorem s21_I5 : LevelNT true s21_T 5 s21_D5 := levelEmpty
noncomputable def s21_G6x0 : List StP := [([w45,w64,w99,w115,w129],[3,16,2,17,1,10,5,4,18,6,11,23,21,22]),([w64,w74,w99,w115,w129,w134],[9,3,13,8,11,7,2,6,10,5,14,4,1,23,25,27,28]),([w15,w64,w74,w99,w115,w129],[7,12,6,8,5,2,9,13,3,4,1,14,19,25,28,30,29])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_G6x0_ok : K true s21_T s21_t 5 s21_D5 s21_G6x0 = true := rfl
noncomputable def s21_D6 : BTree StP := (BL s21_G6x0)
theorem s21_I6 : LevelNT true s21_T 6 s21_D6 := (LL s21_B s21_W s21_I5 s21_G6x0_ok)
noncomputable def s21_G7x0 : List StP := [([w64,w74,w99,w115,w129],[8,7,1,15,10,4,9,12,3,2,6,5,20,24,25,26,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_G7x0_ok : K true s21_T s21_t 6 s21_D6 s21_G7x0 = true := rfl
noncomputable def s21_D7 : BTree StP := (BL s21_G7x0)
theorem s21_I7 : LevelNT true s21_T 7 s21_D7 := (LL s21_B s21_W s21_I6 s21_G7x0_ok)
theorem s21_L : LowN true s21_R s21_T 8 := lowSearchT s21_B s21_I7 0 rfl
def s22_T : Nat := 0x03acfcac03acfcac
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,8,24)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_slice : SliceN true s22_R s22_T (0x0000000055555555,7,[3,1,2,4]) := mkSlice (w := 0) s22_B s18_B s18_L rfl
theorem s22_L : LowN true s22_R s22_T 8 := lowProjected (k := 7) s22_B s22_slice (by decide)
def s23_T : Nat := 0x2ce02ce02ce02ce0
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0x000000000000aaaa,4,[2,1,3]),(0x0000000000004444,3,[2,3]),(0x000000000000ff00,4,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_Y : ∀ q ∈ s23_Z, SliceN true s23_R s23_T q := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s23_B s17_B s17_L rfl,mkSlice (w := 2) s23_B s0_B s0_L rfl,mkSlice (w := 8) s23_B s1_B s1_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s23_t : Tabs := (3,6,s23_C.map (mkCut true s23_Z),(RN (RN (RN (RL (5,1)) (RL (10,2))) (RL (6,4))) (RN (RN (RL (5,4)) (RL (11,9))) (RL (6,14)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s23_D4 : BTree StP := BL []
theorem s23_I4 : LevelNT true s23_T 4 s23_D4 := levelEmpty
noncomputable def s23_G5x0 : List StP := [([w64,w74,w99,w115],[1,2,3,6,4,5,8,9,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_G5x0_ok : K true s23_T s23_t 4 s23_D4 s23_G5x0 = true := rfl
noncomputable def s23_D5 : BTree StP := (BL s23_G5x0)
theorem s23_I5 : LevelNT true s23_T 5 s23_D5 := (LL s23_B s23_W s23_I4 s23_G5x0_ok)
theorem s23_L : LowN true s23_R s23_T 6 := lowSearchT s23_B s23_I5 0 rfl
def s24_T : Nat := 0x0ae0ea000ae0ea00
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,5,21)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_slice : SliceN true s24_R s24_T (0x00000000cccccccc,6,[0,2,3,4]) := mkSlice (w := 2) s24_B s23_B s23_L rfl
theorem s24_L : LowN true s24_R s24_T 7 := lowProjected (k := 6) s24_B s24_slice (by decide)
def s25_T : Nat := 0x2e2e2e2e2e2e2e2e
def s25_R : List Nat := [0,1,2]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_Y : ∀ q ∈ s25_Z, SliceN true s25_R s25_T q := by
  intro q h; cases h
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s25_t : Tabs := (0,6,s25_C.map (mkCut true s25_Z),(RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (1,7))) (RN (RN (RL (1,4)) (RL (5,6))) (RL (2,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s25_D1 : BTree StP := BL []
theorem s25_I1 : LevelNT true s25_T 1 s25_D1 := levelEmpty
noncomputable def s25_G2x0 : List StP := [([w64,w74,w99],[1,4,5,6,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G2x0_ok : K true s25_T s25_t 1 s25_D1 s25_G2x0 = true := rfl
noncomputable def s25_D2 : BTree StP := (BL s25_G2x0)
theorem s25_I2 : LevelNT true s25_T 2 s25_D2 := (LL s25_B s25_W s25_I1 s25_G2x0_ok)
theorem s25_L : LowN true s25_R s25_T 3 := lowSearchT s25_B s25_I2 0 rfl
def s26_T : Nat := 0x0aea0aea0aea0aea
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_slice : SliceN true s26_R s26_T (0x000000000000cccc,3,[0,2,3]) := mkSlice (w := 2) s26_B s25_B s25_L rfl
theorem s26_L : LowN true s26_R s26_T 4 := lowProjected (k := 3) s26_B s26_slice (by decide)
def s27_T : Nat := 0xeacaeacaeacaeaca
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_slice : SliceN true s27_R s27_T (0x00000000000000ff,3,[1,0,2]) := mkSlice (w := 0) s27_B s10_B s10_L rfl
theorem s27_L : LowN true s27_R s27_T 4 := lowProjected (k := 3) s27_B s27_slice (by decide)
def s28_T : Nat := 0x00acecac00acecac
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14),(4,10,26)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := [(0x00000000f0f0f0f0,4,[0,1,3,4]),(0x000000000000ffff,4,[1,0,2,3]),(0x00000000ffff0000,4,[0,1,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_Y : ∀ q ∈ s28_Z, SliceN true s28_R s28_T q := by
  unfold s28_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 4) s28_B s26_B s26_L rfl,mkSlice (w := 0) s28_B s27_B s27_L rfl,mkSlice (w := 16) s28_B s11_B s11_L rfl,by simp⟩
def s28_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s28_t : Tabs := (3,13,s28_C.map (mkCut true s28_Z),(RN (RN (RN (RN (RL (2,0)) (RL (13,29))) (RN (RL (7,6)) (RL (21,29)))) (RN (RN (RL (3,1)) (RL (14,12))) (RL (13,9)))) (RN (RN (RN (RL (2,6)) (RL (14,6))) (RL (10,26))) (RN (RN (RL (5,4)) (RL (19,27))) (RL (13,12))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_W : TabsP true s28_R s28_T s28_t := ⟨cutsGoodT s28_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s28_D4 : BTree StP := BL []
theorem s28_I4 : LevelNT true s28_T 4 s28_D4 := levelEmpty
noncomputable def s28_G5x0 : List StP := [([w64,w74,w99,w115,w129],[1,4,2,10,6,12,9,7,11,3,5,8,13,15,14,16])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_G5x0_ok : K true s28_T s28_t 4 s28_D4 s28_G5x0 = true := rfl
noncomputable def s28_D5 : BTree StP := (BL s28_G5x0)
theorem s28_I5 : LevelNT true s28_T 5 s28_D5 := (LL s28_B s28_W s28_I4 s28_G5x0_ok)
theorem s28_L : LowN true s28_R s28_T 6 := lowSearchT s28_B s28_I5 0 rfl
def s29_T : Nat := 0x2888288828882888
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_slice : SliceN true s29_R s29_T (0x000000000000aaaa,4,[1,2,3]) := mkSlice (w := 1) s29_B s17_B s17_L rfl
theorem s29_L : LowN true s29_R s29_T 5 := lowProjected (k := 4) s29_B s29_slice (by decide)
def s30_T : Nat := 0x0288888802888888
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,25,29),(3,17,25),(4,9,25)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_slice : SliceN true s30_R s30_T (0x000000000f0f0f0f,5,[0,1,3,4]) := mkSlice (w := 0) s30_B s29_B s29_L rfl
theorem s30_L : LowN true s30_R s30_T 6 := lowProjected (k := 5) s30_B s30_slice (by decide)
def s31_T : Nat := 0x2ac02ac02ac02ac0
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_slice : SliceN true s31_R s31_T (0x000000000000aaaa,4,[3,1,2]) := mkSlice (w := 1) s31_B s17_B s17_L rfl
theorem s31_L : LowN true s31_R s31_T 5 := lowProjected (k := 4) s31_B s31_slice (by decide)
def s32_T : Nat := 0x88b888b888b888b8
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_slice : SliceN true s32_R s32_T (0x00000000000000ff,3,[0,2,1]) := mkSlice (w := 0) s32_B s10_B s10_L rfl
theorem s32_L : LowN true s32_R s32_T 4 := lowProjected (k := 3) s32_B s32_slice (by decide)
def s33_T : Nat := 0x0880088008800880
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_slice : SliceN true s33_R s33_T (0x000000000000aaaa,4,[1,2,3]) := mkSlice (w := 1) s33_B s5_B s5_L rfl
theorem s33_L : LowN true s33_R s33_T 5 := lowProjected (k := 4) s33_B s33_slice (by decide)
def s34_T : Nat := 0x0ee00ee00ee00ee0
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_slice : SliceN true s34_R s34_T (0x0000000000003333,4,[0,2,3]) := mkSlice (w := 0) s34_B s5_B s5_L rfl
theorem s34_L : LowN true s34_R s34_T 5 := lowProjected (k := 4) s34_B s34_slice (by decide)
def s35_T : Nat := 0xeee2eee2eee2eee2
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s35_slice : SliceN true s35_R s35_T (0x00000000000000ff,3,[2,0,1]) := mkSlice (w := 0) s35_B s10_B s10_L rfl
theorem s35_L : LowN true s35_R s35_T 4 := lowProjected (k := 3) s35_B s35_slice (by decide)
def s36_T : Nat := 0x88a088a088a088a0
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s36_slice : SliceN true s36_R s36_T (0x000000000000aaaa,3,[1,2,3]) := mkSlice (w := 1) s36_B s10_B s10_L rfl
theorem s36_L : LowN true s36_R s36_T 4 := lowProjected (k := 3) s36_B s36_slice (by decide)
def s37_T : Nat := 0xeac8e2c0eac8e2c0
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := rfl
def s37_Z : List SliceD := [(0x00000000aaaaaaaa,4,[3,1,2,4]),(0x000000000f0f0f0f,4,[0,4,3,1]),(0x00000000ff00ff00,4,[0,2,1,4]),(0x000000000000ffff,4,[2,0,3,1]),(0x00000000ffff0000,4,[0,1,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s37_Y : ∀ q ∈ s37_Z, SliceN true s37_R s37_T q := by
  unfold s37_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s37_B s35_B s35_L rfl,mkSlice (w := 0) s37_B s36_B s36_L rfl,mkSlice (w := 8) s37_B s27_B s27_L rfl,mkSlice (w := 0) s37_B s12_B s12_L rfl,mkSlice (w := 16) s37_B s20_B s20_L rfl,by simp⟩
def s37_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s37_t : Tabs := (5,21,s37_C.map (mkCut true s37_Z),(RN (RN (RN (RN (RN (RL (6,2)) (RL (13,12))) (RL (9,17))) (RN (RN (RL (19,18)) (RL (22,0))) (RL (6,12)))) (RN (RN (RN (RL (9,8)) (RL (14,10))) (RL (6,3))) (RN (RL (6,18)) (RL (9,5))))) (RN (RN (RN (RN (RL (9,1)) (RL (14,2))) (RL (6,0))) (RN (RL (6,4)) (RL (7,3)))) (RN (RN (RN (RL (19,3)) (RL (19,17))) (RL (6,8))) (RN (RL (9,11)) (RL (13,5)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s37_W : TabsP true s37_R s37_T s37_t := ⟨cutsGoodT s37_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s37_D3 : BTree StP := BL []
theorem s37_I3 : LevelNT true s37_T 3 s37_D3 := levelEmpty
noncomputable def s37_G4x0 : List StP := [([w21,w64,w74,w115,w129],[4,5,3,2,1,10,8,18,7,12,21,9]),([w39,w64,w74,w99,w129],[5,1,4,3,2,6,20,13,15,9,11,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s37_G4x0_ok : K true s37_T s37_t 3 s37_D3 s37_G4x0 = true := rfl
noncomputable def s37_D4 : BTree StP := (BL s37_G4x0)
theorem s37_I4 : LevelNT true s37_T 4 s37_D4 := (LL s37_B s37_W s37_I3 s37_G4x0_ok)
noncomputable def s37_G5x0 : List StP := [([w64,w74,w99,w115,w129],[6,3,1,2,4,5,8,14,16,17,19,26,25,22,23,24,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s37_G5x0_ok : K true s37_T s37_t 4 s37_D4 s37_G5x0 = true := rfl
noncomputable def s37_D5 : BTree StP := (BL s37_G5x0)
theorem s37_I5 : LevelNT true s37_T 5 s37_D5 := (LL s37_B s37_W s37_I4 s37_G5x0_ok)
theorem s37_L : LowN true s37_R s37_T 6 := lowSearchT s37_B s37_I5 0 rfl
def s38_T : Nat := 0x1aaa1aaa1aaa1aaa
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,8,12),(3,4,12)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s38_slice : SliceN true s38_R s38_T (0x0000000000003333,4,[0,2,3]) := mkSlice (w := 0) s38_B s17_B s17_L rfl
theorem s38_L : LowN true s38_R s38_T 5 := lowProjected (k := 4) s38_B s38_slice (by decide)
def s39_T : Nat := 0x02a802a802a802a8
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s39_B : baseOK s39_T s39_R s39_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s39_slice : SliceN true s39_R s39_T (0x0000000000000f0f,4,[0,1,3]) := mkSlice (w := 0) s39_B s5_B s5_L rfl
theorem s39_L : LowN true s39_R s39_T 5 := lowProjected (k := 4) s39_B s39_slice (by decide)
def stop_T : Nat := 0x1e1eee221c00cc00
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,28,29),(1,8,10),(2,24,28),(3,2,10),(4,12,28),(5,1,33)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,9,[3,5,0,1,4]),(0x3333333333333333,7,[5,3,2,4,0]),(0xff00ff00ff00ff00,7,[5,1,0,2,4]),(0x00ff00ff00ff00ff,8,[5,4,0,1,2]),(0xffff0000ffff0000,8,[5,3,1,0,2]),(0x3333000033330000,6,[5,3,2,0]),(0xffffffff00000000,8,[3,0,1,4,2]),(0x5555555500000000,6,[3,4,1,2]),(0x5555555555555555,7,[3,5,4,1,2]),(0xaaaaaaaaaaaaaaaa,6,[3,5,1,4,2]),(0x0000000055005500,4,[1,2,4]),(0x0a0a0a0a0a0a0a0a,4,[5,3,1,4]),(0x00ff00ff00000000,7,[4,0,1,2]),(0x00000000ffffffff,6,[3,1,0,2,4]),(0x0033003300000000,4,[0,2,4]),(0xff000000ff000000,6,[5,1,0,2]),(0x3300330033003300,5,[5,2,4,0]),(0x00000a0a00000a0a,3,[3,5,1]),(0x00000000ffff0000,5,[3,1,0,2]),(0xaaaaaaaa00000000,4,[2,4,1,3]),(0x0055005500550055,5,[4,5,1,2]),(0x5555000055550000,5,[3,5,1,2]),(0x0f0f0f0f0f0f0f0f,6,[5,1,3,0,4]),(0x0033003300330033,5,[5,0,2,4]),(0x0000000055555555,5,[3,1,2,4]),(0x00000000ff00ff00,5,[1,0,2,4]),(0x3030303030303030,6,[5,3,4,0]),(0x00ff000000ff0000,5,[5,0,1,2]),(0x00ff000000000000,4,[0,1,2]),(0x4444444444444444,4,[3,5,4,2]),(0x00000f0f00000000,3,[3,0,1]),(0x00000f0f00000f0f,4,[3,0,5,1]),(0x0f0f0f0f00000000,4,[0,1,3,4]),(0x8888888888888888,4,[3,5,4,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 4) stop_B s14_B s14_L rfl,mkSlice (w := 0) stop_B s15_B s15_L rfl,mkSlice (w := 8) stop_B s16_B s16_L rfl,mkSlice (w := 0) stop_B s19_B s19_L rfl,mkSlice (w := 16) stop_B s21_B s21_L rfl,mkSlice (w := 16) stop_B s6_B s6_L rfl,mkSlice (w := 32) stop_B s22_B s22_L rfl,mkSlice (w := 32) stop_B s23_B s23_L rfl,mkSlice (w := 0) stop_B s24_B s24_L rfl,mkSlice (w := 1) stop_B s28_B s28_L rfl,mkSlice (w := 8) stop_B s17_B s17_L rfl,mkSlice (w := 1) stop_B s27_B s27_L rfl,mkSlice (w := 32) stop_B s18_B s18_L rfl,mkSlice (w := 0) stop_B s30_B s30_L rfl,mkSlice (w := 32) stop_B s17_B s17_L rfl,mkSlice (w := 24) stop_B s4_B s4_L rfl,mkSlice (w := 8) stop_B s31_B s31_L rfl,mkSlice (w := 1) stop_B s10_B s10_L rfl,mkSlice (w := 16) stop_B s7_B s7_L rfl,phaseSlice (w := 33) (flip := true) s32_B s32_L rfl,mkSlice (w := 0) stop_B s33_B s33_L rfl,mkSlice (w := 16) stop_B s34_B s34_L rfl,mkSlice (w := 0) stop_B s37_B s37_L rfl,mkSlice (w := 0) stop_B s29_B s29_L rfl,mkSlice (w := 0) stop_B s29_B s29_L rfl,mkSlice (w := 8) stop_B s38_B s38_L rfl,mkSlice (w := 4) stop_B s6_B s6_L rfl,mkSlice (w := 16) stop_B s39_B s39_L rfl,mkSlice (w := 48) stop_B s2_B s2_L rfl,mkSlice (w := 2) stop_B s26_B s26_L rfl,mkSlice (w := 32) stop_B s10_B s10_L rfl,mkSlice (w := 0) stop_B s12_B s12_L rfl,mkSlice (w := 32) stop_B s35_B s35_L rfl,mkSlice (w := 3) stop_B s26_B s26_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[(2,2,3)])) (RL (4,[(1,2,4),(0,5,3)]))) (RL (4,[(2,0,3),(1,2,3)]))) (RN (RL (6,[(1,1,2),(1,2,3)])) (RL (12,[(0,0,2),(0,0,3)])))) (RN (RN (RL (16,[])) (RL (0,[(1,0,2)]))) (RN (RL (0,[(2,2,3),(0,1,4)])) (RL (15,[(1,1,3)]))))) (RN (RN (RN (RN (RL (3,[(1,2,3)])) (RL (26,[(1,0,1),(0,4,2)]))) (RL (7,[(1,1,2)]))) (RN (RL (1,[(0,2,3)])) (RL (2,[(2,0,2)])))) (RN (RN (RL (0,[(1,3,4),(1,2,3),(2,6,4),(0,6,4)])) (RL (4,[(0,0,3),(1,5,2)]))) (RN (RL (0,[(3,0,2),(1,2,3)])) (RL (3,[(0,1,4),(2,5,2)])))))) (RN (RN (RN (RN (RN (RL (8,[(0,2,3)])) (RL (15,[(2,0,3)]))) (RL (0,[(2,2,3),(1,2,4)]))) (RN (RL (5,[(2,2,3)])) (RL (12,[(0,0,3),(2,4,1)])))) (RN (RN (RL (5,[(2,0,3)])) (RL (0,[(0,1,4),(2,5,2)]))) (RN (RL (0,[(2,2,3),(0,1,4),(1,6,0)])) (RL (0,[(0,1,3)]))))) (RN (RN (RN (RN (RL (6,[(3,0,2),(1,1,2)])) (RL (0,[(1,1,4),(0,1,4),(1,6,0)]))) (RL (3,[(2,2,3),(2,0,3)]))) (RN (RL (1,[(0,2,3),(0,0,3)])) (RL (0,[(0,3,4),(3,5,1)])))) (RN (RN (RL (12,[(1,1,2),(3,4,0)])) (RL (6,[(0,2,3),(1,5,1)]))) (RN (RL (12,[(1,1,2),(0,4,0)])) (RL (0,[(0,3,4),(1,3,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (3,[(0,1,4),(1,5,3)]))) (RL (22,[(2,1,4)]))) (RN (RL (4,[(1,2,3),(0,5,0),(1,0,1)])) (RL (0,[(0,3,4)])))) (RN (RN (RL (4,[(1,2,3),(2,5,0)])) (RL (3,[(0,1,2)]))) (RN (RL (5,[(2,0,2),(1,0,1)])) (RL (2,[(0,3,4),(0,5,0)]))))) (RN (RN (RN (RN (RL (0,[(2,2,3),(1,0,3)])) (RL (2,[(0,3,4),(2,5,1)]))) (RL (12,[(2,1,2),(0,0,3)]))) (RN (RL (6,[(1,1,2),(0,3,4),(1,6,2),(2,7,0)])) (RL (0,[(1,0,3)])))) (RN (RN (RL (0,[(1,2,3),(3,2,4),(1,6,3)])) (RL (2,[(0,3,4),(0,0,2),(1,6,1)]))) (RN (RL (4,[(0,0,3),(1,2,3)])) (RL (4,[(0,3,4),(1,5,2)])))))) (RN (RN (RN (RN (RN (RL (7,[(0,1,2),(0,1,3)])) (RL (5,[(3,1,2)]))) (RL (6,[(0,3,4)]))) (RN (RL (0,[(2,3,4),(1,2,3),(1,3,4),(0,7,0)])) (RL (12,[(0,0,3)])))) (RN (RN (RL (3,[(1,2,3),(0,5,0)])) (RL (33,[]))) (RN (RL (7,[(3,1,2)])) (RL (0,[(2,1,3),(1,5,4),(3,2,6)]))))) (RN (RN (RN (RN (RL (5,[(0,0,3)])) (RL (12,[(1,0,2)]))) (RL (0,[(2,2,3),(3,2,4)]))) (RN (RL (4,[(1,2,3),(0,5,4),(3,6,0)])) (RL (1,[(0,2,3),(1,5,4)])))) (RN (RN (RL (12,[(1,1,2),(0,0,3)])) (RL (2,[(0,0,2)]))) (RN (RL (5,[(3,0,3),(1,0,1)])) (RL (15,[(2,2,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(1,3,4),(2,5,0)]))) (RL (3,[(2,0,2),(0,1,4)]))) (RN (RL (6,[(1,1,2),(1,0,3)])) (RL (2,[(3,1,4)])))) (RN (RN (RL (3,[(1,2,3),(0,5,1)])) (RL (0,[(3,0,2)]))) (RN (RL (0,[(3,1,4),(1,2,3)])) (RL (12,[(0,0,2),(0,0,3),(1,5,2)]))))) (RN (RN (RN (RN (RL (2,[(1,1,2)])) (RL (0,[(1,3,4),(0,1,4),(1,6,0),(0,5,7)]))) (RL (15,[(3,1,2)]))) (RN (RL (0,[(1,2,3),(1,3,4),(2,6,0)])) (RL (6,[(0,3,4),(2,5,1)])))) (RN (RN (RL (3,[(1,2,3),(0,1,4),(0,5,1)])) (RL (15,[(0,0,2),(1,4,1)]))) (RN (RL (1,[(3,0,4)])) (RL (0,[(2,1,3),(0,1,4),(1,6,0)])))))) (RN (RN (RN (RN (RN (RL (3,[(2,2,3),(1,2,3),(0,6,1)])) (RL (0,[(1,3,4),(3,5,1),(0,1,4),(1,7,0)]))) (RL (22,[(0,1,2)]))) (RN (RL (0,[(1,2,3),(2,5,4),(0,2,4),(1,7,3)])) (RL (13,[(0,3,4),(2,5,2)])))) (RN (RN (RL (4,[(1,2,3),(1,5,0)])) (RL (6,[(3,1,3)]))) (RN (RL (0,[(1,2,3),(3,0,4),(3,6,5)])) (RL (0,[(2,1,3),(1,5,0)]))))) (RN (RN (RN (RN (RL (2,[(1,1,2),(0,5,0)])) (RL (0,[(3,0,4),(1,5,2)]))) (RL (0,[(3,1,4),(2,2,3)]))) (RN (RL (6,[(1,1,2),(0,3,4),(1,6,2),(1,0,3)])) (RL (8,[(3,2,3),(0,2,4)])))) (RN (RN (RL (6,[(1,1,2),(0,3,4)])) (RL (2,[(0,1,4)]))) (RN (RL (8,[(2,2,3)])) (RL (0,[(1,2,4),(0,5,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (8,[])) (RL (4,[(1,2,4),(3,5,3)]))) (RL (0,[(0,1,3),(1,5,2)]))) (RN (RL (0,[(1,2,3),(3,5,1),(3,6,4)])) (RL (12,[(0,0,3),(1,4,1)])))) (RN (RN (RL (13,[(3,1,2),(0,3,4)])) (RL (6,[(3,1,3),(1,5,2)]))) (RN (RL (0,[(3,0,4),(2,2,3)])) (RL (0,[(3,3,4)]))))) (RN (RN (RN (RN (RL (0,[(2,1,3),(1,2,3)])) (RL (0,[(3,1,4)]))) (RL (3,[(2,2,3),(3,5,1),(0,1,4)]))) (RN (RL (5,[(1,0,2),(1,0,1)])) (RL (0,[(3,0,3)])))) (RN (RN (RL (6,[(1,1,2),(3,5,3)])) (RL (2,[(0,0,2),(1,5,1)]))) (RN (RL (0,[(0,1,2),(1,2,3)])) (RL (3,[(0,1,4),(0,5,2)])))))) (RN (RN (RN (RN (RN (RL (0,[(1,2,3),(2,2,3),(1,6,4)])) (RL (4,[(1,2,4),(3,5,0)]))) (RL (27,[]))) (RN (RL (20,[(0,0,3)])) (RL (4,[(0,0,3),(1,0,1)])))) (RN (RN (RL (4,[(1,2,3),(1,2,4)])) (RL (4,[(2,0,2)]))) (RN (RL (0,[(2,2,3),(1,0,2)])) (RL (2,[(0,3,4),(2,0,1),(1,6,5)]))))) (RN (RN (RN (RN (RL (0,[(1,2,3),(1,5,0)])) (RL (4,[(1,0,1)]))) (RL (0,[(0,1,2)]))) (RN (RL (5,[(1,2,3),(0,4,0)])) (RL (2,[(0,3,4),(3,5,2)])))) (RN (RN (RL (8,[(0,2,4),(0,1,2),(1,6,0)])) (RL (22,[(0,1,4)]))) (RN (RL (4,[(0,0,3),(1,2,3),(1,0,1)])) (RL (4,[(3,3,4)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[(0,2,3)])) (RL (3,[(0,1,4),(1,2,3),(2,6,1)]))) (RL (0,[(2,1,2),(1,2,3),(0,6,4)]))) (RN (RL (0,[(1,2,3),(0,5,1),(0,1,4)])) (RL (0,[(3,3,4),(0,1,2)])))) (RN (RN (RL (0,[(0,3,4),(1,2,3)])) (RL (12,[]))) (RN (RL (4,[(1,2,3),(0,0,4),(1,6,2)])) (RL (6,[(0,2,3),(0,3,4),(1,6,2)]))))) (RN (RN (RN (RN (RL (0,[(2,2,3),(1,2,3),(1,5,0)])) (RL (0,[(1,3,4),(0,1,4),(1,6,0)]))) (RL (20,[]))) (RN (RL (1,[(0,2,3),(0,5,1)])) (RL (0,[(3,3,4),(2,1,2)])))) (RN (RN (RL (20,[(0,0,2),(0,0,3)])) (RL (0,[(0,2,4),(0,1,2),(1,6,3)]))) (RN (RL (3,[(0,1,2),(1,2,3)])) (RL (2,[(2,0,1),(0,3,4)])))))) (RN (RN (RN (RN (RN (RL (2,[(3,1,2),(1,1,2)])) (RL (3,[(0,1,4),(0,0,1),(3,5,0)]))) (RL (0,[(3,2,3),(1,3,4)]))) (RN (RL (4,[(1,2,3),(1,2,4),(0,5,4)])) (RL (22,[(0,0,3),(0,0,4),(1,6,2)])))) (RN (RN (RL (4,[(1,2,3),(3,5,0)])) (RL (4,[(2,0,3)]))) (RN (RL (0,[(1,2,3),(3,0,4),(1,6,3)])) (RL (12,[(3,1,2),(0,0,3)]))))) (RN (RN (RN (RN (RL (5,[(1,0,1)])) (RL (0,[(3,0,4),(1,5,2),(0,6,1)]))) (RL (0,[(2,2,3),(0,5,4)]))) (RN (RL (1,[(0,2,3),(0,0,3),(1,6,1)])) (RL (0,[(2,1,3),(3,5,4)])))) (RN (RN (RL (1,[(0,0,4)])) (RL (12,[(0,0,2),(1,4,1)]))) (RN (RL (0,[(0,1,2),(3,2,4),(1,6,3)])) (RL (3,[(0,1,4),(2,2,3),(1,6,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (0,[(2,2,3),(1,2,3)])) (RL (4,[(1,2,4),(1,5,3),(0,6,0)]))) (RL (13,[(0,3,4)]))) (RN (RL (0,[(1,2,3),(3,5,1),(1,6,0)])) (RL (0,[(0,1,2),(1,5,4)])))) (RN (RN (RL (4,[(1,2,3),(0,5,0)])) (RL (0,[(2,1,2),(3,2,4),(1,6,3)]))) (RN (RL (1,[(3,1,3),(0,2,3)])) (RL (1,[(0,2,3),(3,5,0)]))))) (RN (RN (RN (RN (RL (12,[(1,1,2)])) (RL (4,[(0,0,4),(1,5,3)]))) (RL (0,[(2,2,3),(3,5,4)]))) (RN (RL (0,[(1,2,3),(0,1,4),(1,3,4)])) (RL (0,[(3,0,3),(1,5,2)])))) (RN (RN (RL (12,[(1,1,2),(2,0,1),(1,5,2)])) (RL (0,[(0,1,2),(1,5,3),(0,1,4),(1,7,0)]))) (RN (RL (18,[])) (RL (4,[(0,3,4),(3,5,0)])))))) (RN (RN (RN (RN (RN (RL (6,[(2,1,2),(1,1,2)])) (RL (0,[(1,3,4),(0,5,1)]))) (RL (0,[(2,3,4),(1,5,2)]))) (RN (RL (15,[(1,1,2),(1,1,3)])) (RL (6,[(1,0,3)])))) (RN (RN (RL (19,[])) (RL (3,[(2,1,2)]))) (RN (RL (0,[(1,2,3),(0,1,4),(1,6,0)])) (RL (0,[(1,3,4),(3,5,1)]))))) (RN (RN (RN (RN (RL (2,[(2,0,1),(1,1,2)])) (RL (4,[(1,0,3)]))) (RL (0,[(2,2,3),(0,2,4)]))) (RN (RL (4,[(1,2,3),(1,3,4),(2,6,2)])) (RL (1,[(0,2,3),(3,5,4)])))) (RN (RN (RL (3,[(0,1,4),(0,0,1),(1,2,3),(0,7,0)])) (RL (1,[(0,0,4),(0,2,3)]))) (RN (RL (0,[(0,1,2),(1,2,3),(0,1,4)])) (RL (4,[(3,3,4),(1,5,2),(2,6,1)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (6,[(0,3,4),(1,5,2),(2,6,0)]))) (RL (13,[]))) (RN (RL (7,[(1,0,1)])) (RL (12,[(2,0,2)])))) (RN (RN (RL (13,[(3,1,2)])) (RL (3,[(0,1,2),(1,5,3)]))) (RN (RL (5,[(2,0,2)])) (RL (1,[(0,2,3),(0,5,0)]))))) (RN (RN (RN (RN (RL (4,[(1,2,3)])) (RL (15,[(3,1,3)]))) (RL (0,[(2,2,3),(3,5,0)]))) (RN (RL (4,[(1,2,3),(1,2,4),(2,6,1)])) (RL (4,[(3,3,4),(2,0,3)])))) (RN (RN (RL (5,[(3,2,3)])) (RL (6,[(0,3,4),(1,0,3)]))) (RN (RL (0,[(1,2,3),(0,1,2),(3,6,4)])) (RL (15,[(0,2,3),(1,4,1)])))))) (RN (RN (RN (RN (RN (RL (8,[(0,2,3),(0,2,4)])) (RL (12,[(0,0,3),(1,4,2)]))) (RL (0,[(1,3,4),(2,5,2)]))) (RN (RL (0,[(1,2,3),(1,3,4)])) (RL (6,[(2,2,3),(0,3,4)])))) (RN (RN (RL (18,[(1,1,2)])) (RL (0,[(3,2,4),(3,5,1)]))) (RN (RL (4,[(1,2,3),(1,0,2)])) (RL (4,[(2,0,2),(1,5,4),(3,3,6)]))))) (RN (RN (RN (RN (RL (14,[])) (RL (4,[(2,1,3)]))) (RL (8,[(3,0,2),(0,2,4)]))) (RN (RL (24,[(0,2,3)])) (RL (2,[(0,3,4),(0,5,2),(3,6,0)])))) (RN (RN (RL (3,[(1,2,3),(0,1,4)])) (RL (0,[(0,1,2),(0,3,4),(1,6,2)]))) (RN (RL (3,[(0,0,2),(0,1,4)])) (RL (4,[(2,3,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (0,[(2,1,4),(1,3,4)]))) (RL (0,[(2,2,3),(0,2,4),(3,6,1)]))) (RN (RL (1,[(2,0,4)])) (RL (0,[(0,1,2),(0,2,4)])))) (RN (RN (RL (6,[(1,1,2),(0,3,4),(0,5,3)])) (RL (0,[(0,1,4),(1,5,2)]))) (RN (RL (5,[(3,0,3)])) (RL (0,[(0,1,4),(2,5,3)]))))) (RN (RN (RN (RN (RL (7,[(3,0,2)])) (RL (2,[(0,3,4),(3,5,0),(1,6,1)]))) (RL (6,[(2,1,2)]))) (RN (RL (3,[(1,2,3),(0,1,4),(3,1,3)])) (RL (0,[(0,3,4),(3,5,2)])))) (RN (RN (RL (6,[(1,1,2),(1,5,3)])) (RL (0,[(0,1,2),(3,5,4)]))) (RN (RL (30,[])) (RL (4,[(0,3,4)])))))) (RN (RN (RN (RN (RN (RL (10,[(0,1,2)])) (RL (2,[(0,3,4),(1,5,1),(3,6,0)]))) (RL (2,[(0,3,4),(0,0,4)]))) (RN (RL (4,[(1,2,3),(1,2,4),(3,6,3)])) (RL (0,[(2,1,2),(0,3,4)])))) (RN (RN (RL (4,[(1,2,3),(1,2,4),(0,6,1)])) (RL (3,[(2,0,3),(2,1,2)]))) (RN (RL (1,[(3,1,4)])) (RL (3,[(0,1,4),(1,5,2)]))))) (RN (RN (RN (RL (15,[(1,1,2)])) (RL (12,[(3,1,2)]))) (RN (RL (4,[(1,2,3),(3,3,4),(1,6,2)])) (RL (3,[(2,2,3),(0,1,3),(0,1,4)])))) (RN (RN (RL (2,[(1,1,2),(0,5,0),(0,3,4)])) (RL (3,[(0,1,3),(0,1,4)]))) (RN (RL (3,[(0,0,2),(1,2,3),(0,0,1)])) (RL (22,[(0,0,4),(1,5,2)])))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(1,3,4),(0,5,0)]))) (RL (6,[(2,1,3)]))) (RN (RL (4,[(1,2,3),(0,5,0),(1,0,2)])) (RL (12,[(0,0,2)])))) (RN (RN (RL (0,[(1,2,3),(2,5,0)])) (RL (0,[(1,0,2),(2,5,3)]))) (RN (RL (0,[(1,2,3),(0,1,4),(1,6,3)])) (RL (3,[(0,1,3),(0,1,4),(1,6,3)]))))) (RN (RN (RN (RN (RL (0,[(2,2,3),(1,5,0)])) (RL (6,[(0,3,4),(1,5,2),(1,0,3),(0,6,7)]))) (RL (3,[(2,2,3)]))) (RN (RL (0,[(2,1,4),(1,2,3),(1,3,4)])) (RL (2,[(2,0,2),(0,3,4)])))) (RN (RN (RL (5,[(1,2,3)])) (RL (0,[(0,3,4),(1,5,2)]))) (RN (RL (0,[(0,2,4),(1,2,3)])) (RL (0,[(2,1,3),(0,2,4)])))))) (RN (RN (RN (RN (RN (RL (0,[(2,2,3),(1,2,3),(0,6,4)])) (RL (0,[(0,1,4),(1,3,4),(3,6,1)]))) (RL (18,[(3,2,3)]))) (RN (RL (22,[(3,1,3)])) (RL (22,[(0,0,3),(0,0,4)])))) (RN (RN (RL (0,[(1,2,3),(0,5,4),(3,6,1)])) (RL (12,[(2,0,1)]))) (RN (RL (1,[(3,1,3)])) (RL (5,[(1,0,3)]))))) (RN (RN (RN (RN (RL (1,[(1,0,1)])) (RL (0,[(0,1,4)]))) (RL (0,[(2,2,3),(1,5,4)]))) (RN (RL (6,[(2,2,3),(1,1,2),(0,3,4)])) (RL (0,[(1,1,4)])))) (RN (RN (RL (0,[(1,2,3),(0,5,1)])) (RL (0,[(0,1,2),(0,3,4),(1,5,6)]))) (RN (RL (0,[(1,2,3),(0,1,4),(0,6,2)])) (RL (0,[(1,3,4),(3,5,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (0,[(1,2,3)])) (RL (0,[(1,3,4)]))) (RL (2,[(0,3,4)]))) (RN (RL (0,[(1,2,3),(3,5,1)])) (RL (6,[(2,1,2),(0,3,4),(1,0,3)])))) (RN (RN (RL (0,[(1,2,3),(0,5,4),(0,6,1)])) (RL (6,[(0,1,2)]))) (RN (RL (2,[(0,3,4),(3,5,0),(1,1,2)])) (RL (3,[(0,1,3),(0,0,1),(0,6,4)]))))) (RN (RN (RN (RN (RL (0,[(1,2,3),(1,0,3)])) (RL (12,[(0,0,3),(2,4,2)]))) (RL (4,[(3,2,3)]))) (RN (RL (14,[(0,1,2)])) (RL (0,[(1,0,3),(2,5,2)])))) (RN (RN (RL (21,[])) (RL (0,[(0,1,4),(0,1,2),(1,6,3)]))) (RN (RL (6,[(3,1,3),(1,1,2)])) (RL (3,[(0,1,4),(0,5,2),(3,6,0)])))))) (RN (RN (RN (RN (RN (RL (3,[(2,2,3),(0,1,4),(1,2,3),(0,7,1)])) (RL (0,[(0,1,4),(1,3,4)]))) (RL (0,[(2,2,4)]))) (RN (RL (0,[(1,2,3),(0,2,4),(1,6,3)])) (RL (0,[(0,1,2),(0,1,4)])))) (RN (RN (RL (9,[(0,3,4)])) (RL (0,[(2,1,2),(3,2,4)]))) (RN (RL (0,[(1,2,3),(0,1,4),(2,5,6)])) (RL (12,[(0,0,3),(3,4,2),(1,1,5)]))))) (RN (RN (RN (RN (RL (3,[(2,0,3),(1,2,3),(0,6,0)])) (RL (12,[(1,0,1)]))) (RL (3,[(2,2,3),(2,1,2)]))) (RN (RL (25,[(1,0,1),(0,2,3)])) (RL (2,[(0,3,4),(1,5,2)])))) (RN (RN (RL (8,[(0,2,4),(0,1,2)])) (RL (6,[(0,2,3),(0,3,4)]))) (RN (RL (2,[(0,0,2),(1,1,2),(0,3,4)])) (RL (3,[(3,1,3),(0,1,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (4,[(1,2,4),(2,5,1)]))) (RL (24,[]))) (RN (RL (8,[(0,1,2),(1,5,0)])) (RL (3,[(2,1,3)])))) (RN (RN (RL (0,[(1,2,3),(0,1,4),(3,6,3)])) (RL (0,[(0,2,4),(1,5,3)]))) (RN (RL (0,[(2,1,4),(1,2,3)])) (RL (1,[(0,2,3),(1,5,0)]))))) (RN (RN (RN (RN (RL (5,[(1,1,3)])) (RL (3,[(0,1,4),(2,5,3)]))) (RL (12,[(2,1,2)]))) (RN (RL (12,[(1,1,2),(0,0,3),(1,5,2)])) (RL (0,[(2,1,2),(0,2,4)])))) (RN (RN (RL (4,[(1,2,3),(3,5,4)])) (RL (6,[(1,1,2),(0,3,4),(1,0,3),(3,7,2)]))) (RN (RL (0,[(1,2,3),(3,2,4),(3,6,1)])) (RL (3,[(0,1,4),(0,5,2),(1,6,3)])))))) (RN (RN (RN (RN (RN (RL (11,[])) (RL (5,[(0,1,2)]))) (RL (22,[(2,1,2)]))) (RN (RL (4,[(1,2,3),(1,2,4),(2,5,4)])) (RL (15,[(0,0,2)])))) (RN (RN (RL (0,[(1,2,3),(3,5,1),(0,5,4)])) (RL (0,[(3,2,4),(3,5,1),(1,6,3)]))) (RN (RL (0,[(3,0,4),(1,2,3)])) (RL (0,[(2,1,3),(3,5,0)]))))) (RN (RN (RN (RN (RL (5,[(0,0,3),(1,0,1)])) (RL (3,[(1,1,2)]))) (RL (0,[(2,1,4),(2,2,3)]))) (RN (RL (5,[(0,2,3)])) (RL (2,[(0,3,4),(0,5,2),(1,6,1)])))) (RN (RN (RL (22,[(1,1,3)])) (RL (3,[(0,1,3)]))) (RN (RL (22,[(0,0,3)])) (RL (0,[(3,0,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (9,[])) (RL (4,[(1,2,4),(2,5,3)]))) (RL (0,[(2,1,3),(1,5,2)]))) (RN (RL (0,[(2,3,4),(1,2,3)])) (RL (2,[(0,3,4),(0,0,2),(1,6,5)])))) (RN (RN (RL (17,[])) (RL (0,[(3,2,4)]))) (RN (RL (28,[(1,0,1)])) (RL (0,[(0,1,4),(1,5,3)]))))) (RN (RN (RN (RN (RL (0,[(2,2,3),(2,1,3),(1,6,0)])) (RL (4,[(2,0,4),(1,5,3)]))) (RL (2,[(3,1,2),(0,3,4)]))) (RN (RL (3,[(1,2,3),(0,1,4),(3,1,3),(3,7,0)])) (RL (0,[(0,3,4),(1,5,2),(0,6,1)])))) (RN (RN (RL (0,[(1,2,3),(3,5,4),(3,6,1)])) (RL (0,[(1,2,4)]))) (RN (RL (0,[(0,1,2),(1,2,3),(0,6,4)])) (RL (15,[(0,2,3)])))))) (RN (RN (RN (RN (RN (RL (7,[(0,1,3)])) (RL (3,[(0,1,4),(3,1,3),(3,6,0)]))) (RL (3,[(0,1,4),(0,0,1)]))) (RN (RL (0,[(1,2,3),(1,3,4),(3,6,2)])) (RL (0,[(2,1,2)])))) (RN (RN (RL (0,[(1,2,3),(1,3,4),(0,5,4)])) (RL (2,[(2,0,1)]))) (RN (RL (0,[(1,2,3),(1,0,2)])) (RL (15,[(1,2,3)]))))) (RN (RN (RN (RN (RL (0,[(1,2,3),(1,0,2),(2,6,3)])) (RL (0,[(0,1,4),(3,5,0)]))) (RL (0,[(3,2,3),(3,5,1)]))) (RN (RL (5,[(3,2,3),(2,2,3)])) (RL (1,[(0,2,3),(2,5,4)])))) (RN (RN (RL (7,[(0,1,3),(1,0,1)])) (RL (2,[(0,1,4),(0,3,4)]))) (RN (RL (2,[(0,0,2),(1,1,2)])) (RL (22,[(0,0,4)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (6,[(0,3,4),(1,5,2),(0,6,0)]))) (RL (3,[(2,0,2)]))) (RN (RL (3,[(0,0,1),(1,2,3),(0,6,0)])) (RL (6,[(3,2,3)])))) (RN (RN (RL (0,[(1,2,3),(0,5,4)])) (RL (0,[(3,0,2),(1,5,3)]))) (RN (RL (5,[(0,0,2)])) (RL (0,[(0,3,4),(1,3,4),(2,6,0)]))))) (RN (RN (RN (RN (RL (1,[(1,1,4)])) (RL (6,[(2,2,3),(0,3,4),(1,0,3)]))) (RL (3,[(0,1,4),(2,2,3)]))) (RN (RL (0,[(1,2,3),(1,3,4),(0,6,0)])) (RL (3,[(2,1,3),(2,0,2)])))) (RN (RN (RL (1,[(0,3,4),(0,2,3)])) (RL (4,[(3,3,4),(0,0,3),(1,6,2)]))) (RN (RL (0,[(3,2,4),(1,2,3)])) (RL (0,[(2,1,3),(0,1,4)])))))) (RN (RN (RN (RN (RN (RL (7,[(0,1,2)])) (RL (32,[(1,2,3)]))) (RL (22,[]))) (RN (RL (0,[(2,3,4),(1,2,3),(1,3,4)])) (RL (2,[(0,0,2),(0,3,4),(2,6,2)])))) (RN (RN (RL (0,[(1,2,3),(1,1,4)])) (RL (4,[(0,0,3)]))) (RN (RL (12,[(1,0,2),(1,1,2)])) (RL (0,[(2,1,3)]))))) (RN (RN (RN (RN (RL (0,[(1,2,3),(0,5,1),(2,1,3),(1,7,0)])) (RL (4,[(2,1,3),(3,5,0)]))) (RL (6,[(2,1,2),(0,3,4)]))) (RN (RL (1,[(0,2,3),(0,0,3),(1,6,1),(0,5,7)])) (RL (1,[(0,2,3),(0,5,4)])))) (RN (RN (RL (0,[(1,2,3),(0,5,1),(3,6,4)])) (RL (0,[(0,1,2),(0,3,4)]))) (RN (RL (0,[(0,1,2),(1,2,3),(3,6,4)])) (RL (6,[(0,3,4),(2,1,2),(1,6,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[(2,2,3),(1,2,3)])) (RL (6,[(0,3,4),(1,5,2)]))) (RL (0,[(3,2,4),(1,5,3)]))) (RN (RL (6,[(1,1,2),(2,5,0)])) (RL (6,[(0,3,4),(1,5,1)])))) (RN (RN (RL (13,[(1,1,2),(0,3,4)])) (RL (12,[(2,0,1),(1,4,2)]))) (RN (RL (27,[(1,1,2)])) (RL (2,[(0,3,4),(3,5,0)]))))) (RN (RN (RN (RN (RL (13,[(1,1,2)])) (RL (4,[(0,0,4)]))) (RL (3,[(2,2,3),(3,5,1)]))) (RN (RL (5,[(1,0,2)])) (RL (0,[(3,0,3),(3,5,2)])))) (RN (RN (RL (0,[(1,2,3),(3,5,4)])) (RL (4,[(1,0,1),(0,0,3),(1,6,2)]))) (RN (RL (12,[(2,0,1),(1,1,2)])) (RL (25,[(0,2,3)])))))) (RN (RN (RN (RN (RN (RL (8,[(0,2,4)])) (RL (4,[(1,2,4),(0,5,0)]))) (RL (32,[]))) (RN (RL (3,[(1,2,3),(0,1,4),(1,6,3)])) (RL (0,[(0,1,2),(0,1,4),(1,6,0)])))) (RN (RN (RL (3,[(1,2,3),(3,5,0)])) (RL (0,[(3,2,4),(2,1,3)]))) (RN (RL (0,[(1,2,3),(0,1,4),(3,6,0)])) (RL (0,[(2,1,3),(1,5,4)]))))) (RN (RN (RN (RN (RL (2,[(3,1,2)])) (RL (0,[(0,1,4),(1,5,0)]))) (RL (0,[(3,2,3)]))) (RN (RL (26,[(1,2,3)])) (RL (0,[(0,3,4),(1,2,4)])))) (RN (RN (RL (6,[(1,1,2),(0,3,4),(1,0,3)])) (RL (0,[(0,3,4),(1,1,4),(0,6,2)]))) (RN (RL (0,[(0,1,2),(1,2,3),(0,1,4),(1,7,0)])) (RL (0,[(2,3,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (4,[(1,2,4),(1,5,3)]))) (RL (31,[]))) (RN (RL (0,[(1,2,3),(0,5,1),(0,1,4),(1,7,0)])) (RL (4,[(0,0,3),(1,5,4)])))) (RN (RN (RL (6,[(1,1,2),(0,5,3)])) (RL (0,[(0,2,4)]))) (RN (RL (3,[(1,2,3),(0,0,1),(0,1,4),(3,7,0)])) (RL (0,[(1,1,3),(0,5,4)]))))) (RN (RN (RN (RN (RL (6,[(1,1,2)])) (RL (6,[(0,3,4),(2,5,2)]))) (RL (5,[(2,1,3)]))) (RN (RL (1,[(0,2,3),(2,5,1)])) (RL (15,[(2,0,2)])))) (RN (RN (RL (0,[(1,2,3),(2,5,4),(0,5,4)])) (RL (0,[(0,1,2),(1,5,3),(2,6,4)]))) (RN (RL (8,[(2,1,2)])) (RL (0,[(2,3,4),(0,2,4),(1,6,3)])))))) (RN (RN (RN (RN (RN (RL (2,[(3,1,2),(1,1,2),(0,3,4)])) (RL (2,[(0,3,4),(1,5,1)]))) (RL (3,[(0,1,4)]))) (RN (RL (4,[(1,2,3),(0,3,4),(1,6,2)])) (RL (6,[(0,3,4),(1,0,3),(3,6,2)])))) (RN (RN (RL (0,[(1,2,3),(0,5,4),(0,5,1)])) (RL (0,[(3,2,4),(0,1,2)]))) (RN (RL (29,[])) (RL (1,[(0,2,3),(1,5,0),(3,4,6)]))))) (RN (RN (RN (RN (RL (0,[(2,1,3),(1,2,3),(0,6,1)])) (RL (0,[(3,0,4),(1,5,3)]))) (RL (15,[]))) (RN (RL (1,[(0,2,3),(0,5,4),(3,6,0)])) (RL (2,[(0,3,4),(0,5,2)])))) (RN (RN (RL (3,[(0,1,4),(1,2,3),(0,6,0)])) (RL (3,[(0,1,3),(1,5,2)]))) (RN (RL (3,[(0,0,2),(0,1,4),(0,0,1)])) (RL (3,[(0,1,4),(3,5,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[(3,2,3),(1,2,3)])) (RL (3,[(0,1,4),(3,5,0)]))) (RL (4,[(1,2,3),(0,3,4),(3,6,0)]))) (RN (RL (1,[(2,0,4),(0,2,3)])) (RL (4,[(3,3,4),(0,0,3)])))) (RN (RN (RL (2,[(1,1,2),(0,3,4)])) (RL (0,[(0,1,4),(2,5,2),(1,6,3)]))) (RN (RL (0,[(1,2,3),(0,1,4)])) (RL (0,[(0,1,3),(3,5,2)]))))) (RN (RN (RN (RN (RL (0,[(1,2,3),(2,1,3),(1,6,0)])) (RL (0,[(2,1,4)]))) (RL (0,[(2,2,3),(2,1,3)]))) (RN (RL (23,[(0,2,3)])) (RL (12,[(0,0,2),(3,4,1)])))) (RN (RN (RL (0,[(1,2,3),(3,5,4),(0,5,1)])) (RL (6,[(0,2,3)]))) (RN (RL (12,[(0,0,3),(1,1,2),(0,5,0)])) (RL (4,[(1,3,4)])))))) (RN (RN (RN (RN (RN (RL (3,[(2,2,3),(1,2,3),(0,1,4)])) (RL (6,[(0,3,4),(1,5,2),(1,0,3)]))) (RL (28,[]))) (RN (RL (6,[(1,1,2),(0,3,4),(1,6,2)])) (RL (3,[(2,0,2),(0,1,3)])))) (RN (RN (RL (2,[(1,1,2),(0,3,4),(1,6,1)])) (RL (0,[(0,1,2),(1,5,3)]))) (RN (RL (23,[])) (RL (15,[(3,2,3)]))))) (RN (RN (RN (RL (12,[(2,1,2),(1,1,2)])) (RL (0,[]))) (RN (RL (0,[(1,2,3),(1,5,4)])) (RL (2,[(0,3,4),(2,5,2)])))) (RN (RN (RL (8,[(0,1,2)])) (RL (2,[(0,0,2),(0,3,4)]))) (RN (RL (0,[(2,1,2),(1,2,3)])) (RL (0,[(1,3,4),(0,5,2)])))))))))))
def stop_t : Tabs := (574,203,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RN (RL (28,29)) (RL (26,56))) (RN (RL (50,22)) (RL (52,4)))) (RN (RN (RL (50,54)) (RL (26,20))) (RL (49,21)))) (RN (RN (RN (RL (33,35)) (RL (51,3))) (RL (11,8))) (RN (RN (RL (10,31)) (RL (41,61))) (RL (50,3))))) (RN (RN (RN (RN (RL (10,8)) (RL (37,5))) (RN (RL (33,21)) (RL (57,56)))) (RN (RN (RL (10,18)) (RL (33,19))) (RL (50,17)))) (RN (RN (RN (RL (28,8)) (RL (10,56))) (RL (14,13))) (RN (RN (RL (33,48)) (RL (49,40))) (RL (43,34)))))) (RN (RN (RN (RN (RN (RL (50,34)) (RL (28,9))) (RN (RL (26,9)) (RL (52,34)))) (RN (RN (RL (26,8)) (RL (28,18))) (RL (11,30)))) (RN (RN (RN (RL (28,12)) (RL (10,13))) (RL (33,40))) (RN (RN (RL (51,19)) (RL (42,61))) (RL (28,56))))) (RN (RN (RN (RN (RL (10,30)) (RL (43,61))) (RL (28,61))) (RN (RN (RL (49,1)) (RL (37,36))) (RL (28,0)))) (RN (RN (RN (RL (50,48)) (RL (14,62))) (RL (28,25))) (RN (RN (RL (50,53)) (RL (50,1))) (RL (49,20))))))) (RN (RN (RN (RN (RN (RN (RL (10,2)) (RL (27,9))) (RN (RL (33,2)) (RL (52,22)))) (RN (RN (RL (33,0)) (RL (27,1))) (RL (50,21)))) (RN (RN (RN (RL (10,34)) (RL (52,18))) (RL (28,21))) (RN (RN (RL (33,53)) (RL (42,53))) (RL (57,61))))) (RN (RN (RN (RN (RL (52,20)) (RL (42,30))) (RN (RL (49,17)) (RL (60,62)))) (RN (RN (RL (43,35)) (RL (33,63))) (RL (10,35)))) (RN (RN (RN (RL (11,9)) (RL (10,62))) (RL (11,1))) (RN (RN (RL (52,54)) (RL (49,61))) (RL (46,62)))))) (RN (RN (RN (RN (RN (RL (33,1)) (RL (28,48))) (RN (RL (52,36)) (RL (57,25)))) (RN (RN (RL (26,29)) (RL (28,32))) (RL (26,0)))) (RN (RN (RN (RL (11,3)) (RL (10,24))) (RL (50,32))) (RN (RN (RL (52,48)) (RL (47,63))) (RL (41,32))))) (RN (RN (RN (RN (RL (42,34)) (RL (49,29))) (RL (42,40))) (RN (RN (RL (10,1)) (RL (37,39))) (RL (45,53)))) (RN (RN (RN (RL (52,53)) (RL (26,16))) (RL (42,2))) (RN (RN (RL (27,30)) (RL (51,54))) (RL (11,0)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (28,20)) (RL (26,62))) (RN (RL (27,29)) (RL (52,16)))) (RN (RN (RL (26,18)) (RL (26,32))) (RL (49,34)))) (RN (RN (RN (RL (10,9)) (RL (51,53))) (RL (28,16))) (RN (RN (RL (11,29)) (RL (42,29))) (RL (51,55))))) (RN (RN (RN (RN (RL (49,53)) (RL (41,1))) (RN (RL (26,2)) (RL (60,44)))) (RN (RN (RL (10,29)) (RL (33,55))) (RL (52,21)))) (RN (RN (RN (RL (27,31)) (RL (10,61))) (RL (51,18))) (RN (RN (RL (49,32)) (RL (49,55))) (RL (45,61)))))) (RN (RN (RN (RN (RN (RL (26,30)) (RL (28,44))) (RN (RL (33,3)) (RL (57,9)))) (RN (RN (RL (15,31)) (RL (28,31))) (RL (14,12)))) (RN (RN (RN (RL (51,35)) (RL (10,21))) (RL (41,8))) (RN (RN (RL (26,24)) (RL (46,63))) (RL (33,20))))) (RN (RN (RN (RN (RL (41,9)) (RL (49,0))) (RL (41,53))) (RN (RN (RL (11,31)) (RL (37,38))) (RL (43,31)))) (RN (RN (RN (RL (26,25)) (RL (15,13))) (RL (33,17))) (RN (RN (RL (10,3)) (RL (51,23))) (RL (10,17))))))) (RN (RN (RN (RN (RN (RN (RL (33,32)) (RL (27,19))) (RN (RL (10,0)) (RL (52,30)))) (RN (RN (RL (11,2)) (RL (27,63))) (RL (52,32)))) (RN (RN (RN (RL (33,34)) (RL (58,56))) (RL (33,9))) (RN (RN (RL (50,35)) (RL (42,54))) (RL (11,35))))) (RN (RN (RN (RN (RL (28,30)) (RL (42,35))) (RL (50,19))) (RN (RN (RL (26,31)) (RL (37,13))) (RL (26,1)))) (RN (RN (RN (RL (37,53)) (RL (11,40))) (RL (14,31))) (RN (RN (RL (27,25)) (RL (50,0))) (RL (49,9)))))) (RN (RN (RN (RN (RN (RL (50,18)) (RL (33,23))) (RN (RL (28,2)) (RL (57,40)))) (RN (RN (RL (49,48)) (RL (33,18))) (RL (28,40)))) (RN (RN (RN (RL (14,30)) (RL (10,25))) (RL (10,40))) (RN (RN (RL (28,62)) (RL (49,18))) (RL (42,32))))) (RN (RN (RN (RN (RL (28,24)) (RL (49,35))) (RL (28,53))) (RN (RN (RL (51,34)) (RL (41,48))) (RL (49,25)))) (RN (RN (RN (RL (41,40)) (RL (26,17))) (RL (43,29))) (RN (RN (RL (50,2)) (RL (52,2))) (RL (15,30))))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D2 : BTree StP := BL []
theorem stop_I2 : LevelNT true stop_T 2 stop_D2 := levelEmpty
noncomputable def stop_G3x0 : List StP := [([w23,w29,w105,w136],[39,20,1,3,7,72,35,19]),([w18,w96,w98,w106],[1,4,47,73,150,109,377]),([w80,w95,w98,w133],[1,67,12,35,13,3,2]),([w22,w46,w74,w133],[12,67,2,3,13]),([w63,w74,w79,w98],[12,17,3,35,13,107,118,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G3x0_ok : K true stop_T stop_t 2 stop_D2 stop_G3x0 = true := rfl
noncomputable def stop_D3 : BTree StP := (BL stop_G3x0)
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := (LL stop_B stop_W stop_I2 stop_G3x0_ok)
noncomputable def stop_G4x0 : List StP := [([w80,w95,w98,w115,w128],[1,12,3,13,10,35,64,67,106,56,0]),([w64,w95,w98,w109,w133],[1,7,12,3,13,70,49,67,36,25,2,561]),([w64,w74,w98,w113,w133],[1,3,12,13,2,7,67,49,36,50,9,25,138,562]),([w37,w64,w74,w98,w133],[1,13,73,3,2,35,12,18,9,36,597]),([w63,w64,w74,w98,w106],[12,17,13,3,7,80,73,116,101,49,62,36,109])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x0_ok : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
noncomputable def stop_G4x1 : List StP := [([w14,w23,w90,w109,w136],[39,1,7,4,3,47,72,74,20,95,108,94,167]),([w18,w96,w98,w109,w133],[1,4,3,2,7,67,84,25,47,376,0]),([w27,w64,w74,w98,w106],[1,12,3,7,13,2,35,70,73,19,20,49,36,50]),([w18,w64,w74,w98,w106],[1,12,13,3,2,7,35,70,73,49,36,50,745,0]),([0x030333ff00000000,w64,w74,w98,w106],[1,12,13,3,7,2,35,70,73,19,20,49,36,50])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x1_ok : K true stop_T stop_t 3 stop_D3 stop_G4x1 = true := rfl
noncomputable def stop_G4x2 : List StP := [([w29,w96,w98,w105,w136],[4,39,20,3,7,11,2,42,47,19,298,0]),([w96,w98,w106,w109,w136],[4,1,7,42,3,2,178,47,19,67,383,0]),([w22,w46,w74,w115,w128],[12,2,64,3,67,13,49,142,25,117,56,0]),([w22,w64,w74,w98,w133],[1,70,12,3,2,7,35,13,25,36,0]),([w63,w74,w80,w98,w133],[35,13,3,78,2,1,12,80,107,9,0]),([w64,w74,w79,w98,w136],[12,17,3,13,7,62,36,101,49,35,2,19,73,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x2_ok : K true stop_T stop_t 3 stop_D3 stop_G4x2 = true := rfl
noncomputable def stop_G4x3 : List StP := [([w23,w29,w109,w115,w136],[39,3,7,4,5,1,69,18,168,19,0]),([w23,w90,w105,w109,w136],[39,4,1,7,3,20,74,94,47,19,105,0]),([w46,w74,w95,w98,w133],[3,2,1,49,67,35,80,13,9,136,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x3_ok : K true stop_T stop_t 3 stop_D3 stop_G4x3 = true := rfl
noncomputable def stop_D4 : BTree StP := (BN (BN (BL stop_G4x0) (BL stop_G4x1)) (BN (BL stop_G4x2) (BL stop_G4x3)))
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LN (LN (LL stop_B stop_W stop_I3 stop_G4x0_ok) (LL stop_B stop_W stop_I3 stop_G4x1_ok)) (LN (LL stop_B stop_W stop_I3 stop_G4x2_ok) (LL stop_B stop_W stop_I3 stop_G4x3_ok)))
noncomputable def stop_G5x0 : List StP := [([w74,w90,w98,w112,w115,w136],[9,5,2,11,1,3,20,10,4,61,58,6,118,15,293]),([w22,w64,w74,w98,w115,w128],[1,70,3,64,12,2,7,25,35,13,45,36,113,56,117,0]),([w63,w74,w80,w98,w115,w128],[35,13,10,3,64,12,1,31,107,57,9,2,56,106,451,0]),([w64,w74,w77,w78,w98,w136],[12,17,3,4,5,6,8,2,7,62,52,63,19,13,73])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x0_ok : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
noncomputable def stop_G5x1 : List StP := [([w84,w93,w109,w115,w129,w136],[3,9,4,5,39,61,20,15,10,42,58,35,37,41,192,281]),([w74,w84,w112,w115,w129,w136],[9,3,125,2,4,1,16,20,10,5,61,37,6,51,15,118]),([w96,w98,w109,w133,w136],[2,4,1,18,20,7,42,14,179,15,25,281,299,382,384,0]),([w63,w64,w74,w98,w109,w133],[3,7,1,12,13,2,80,110,116,49,25,281,328,611,0]),([w64,w69,w77,w80,w98,w136],[4,6,51,8,7,3,12,52,62,20,74,87,68,19,650]),([w11,w64,w69,w80,w98,w136],[6,8,7,51,3,12,68,36,62,74,17,72,52,166,47,127,103]),([w14,w36,w64,w98,w109,w136],[1,7,4,3,12,50,74,36,72,87,95,13,68,56,171,96,162,103]),([w64,w74,w98,w101,w133],[9,1,4,7,12,73,3,18,2,14,373,386,680])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x1_ok : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
noncomputable def stop_G5x2 : List StP := [([w14,w84,w96,w109,w129,w136],[7,3,4,82,47,61,39,165,20,74,41,95,1,187,42,57,58,147,135,94,45]),([w14,w23,w96,w109,w129,w136],[5,7,3,82,2,47,39,1,20,95,4,42,99,77,135,45,0]),([w14,w86,w96,w98,w129,w136],[3,8,2,11,47,4,7,39,82,68,126,108,57,58,42]),([w64,w74,w98,w106,w136],[1,12,17,13,3,7,4,2,46,23,749,748,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x2_ok : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
noncomputable def stop_G5x3 : List StP := [([w14,w90,w96,w98,w109,w136],[7,11,5,4,3,2,39,47,41,20,1,42,108,45,68,109,0]),([w64,w74,w98,w103,w133],[12,2,3,1,7,9,73,110,17,14,281,328,0]),([w64,0xcece2222cece2222,w98,w109,w115,w136],[1,12,3,7,6,9,50,52,81,36,77,37,74,56,25,72,96,88,19,302]),([w11,w64,w74,w78,w98,w136],[3,68,5,4,6,8,7,2,12,36,47,83,63,13,73]),([0x5656666656566666,w74,w98,w115,w129,w136],[81,4,1,2,7,3,6,18,93,152,69,156,13,125,19,94,45]),([w64,w74,w98,w105,w111,w129],[1,12,17,3,7,2,6,5,44,36,77,48,97,13,19,45]),([w27,w64,w74,w98,w109,w133],[1,3,4,7,12,2,139,25,735,736,281,611,0]),([w18,w64,w74,w98,w109,w133],[1,3,4,2,12,7,84,13,50,9,25,735,376,746,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x3_ok : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
noncomputable def stop_G5x4 : List StP := [([w90,w93,w98,w109,w115,w136],[1,3,5,9,39,61,20,15,37,35,25]),([w23,w90,w109,w115,w136],[1,4,39,25,2,11,5,20,14,34,30,75,15,300,0]),([w14,w64,w90,w98,w109,w136],[12,8,7,6,3,68,66,5,36,62,72,17,52,1,47,127,103,109,65]),([w22,w46,w74,w115,w129,w136],[12,20,2,8,3,44,4,6,16,25,117,19,64,0]),([w46,w74,w95,w98,w115,w128],[3,11,2,64,1,49,67,35,31,13,9,136,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x4_ok : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
noncomputable def stop_G5x5 : List StP := [([w23,w86,w109,w115,w129,w136],[39,4,2,5,8,7,3,55,1,18,82,19,300,352]),([w27,w74,w96,w98,w133],[3,2,7,25,18,1,4,20,13,15,14,104,9,281,404,279,405]),([w80,w95,w98,w115,w129,w136],[1,20,12,4,3,8,2,13,6,10,19,64,0]),([w64,w74,w98,w106,w109,w136],[1,7,4,12,13,3,2,50,17,749,383,611,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x5_ok : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
noncomputable def stop_G5x6 : List StP := [([w14,w96,w98,w109,w128,w136],[4,2,5,1,7,3,42,61,47,95,58,45,373,372]),([w36,w64,w98,w105,w109,w136],[1,4,7,12,50,3,13,74,17,56,72,170,96,103,19,169,188]),([w64,0xcfcf3333cccc0000,w98,w109,w115,w136],[1,4,12,3,8,50,9,87,6,74,56,25,72,96,19]),([w64,w74,w98,w106,w128,w136],[1,12,13,3,7,59,33,2,20,49,36,57,58,35,50,5,19,45,752]),([w64,w74,w76,w98,w133],[1,2,23,13,88,70,25,7,4,46,9,735,404,328,762])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x6_ok : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
noncomputable def stop_G5x7 : List StP := [([w17,w90,w98,w109,w115,w136],[1,3,8,7,5,4,9,39,18,85,37,25,72,99,19,301,302]),([w74,w90,w98,w111,w115],[9,1,5,25,35,2,15,10,8,20,6,30,34,11,86,225]),([w18,w96,w98,w109,w115,w128],[1,3,64,4,7,2,18,67,84,77,25,42,99,189,375,369,0]),([w77,w80,w96,w98,w129,w136],[7,4,12,2,20,3,6,10,47,19,98,105,13,94,45,378])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x7_ok : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := rfl
noncomputable def stop_G5x8 : List StP := [([w29,w96,w98,w109,w115,w136],[4,3,7,11,39,5,69,2,42,18,41,37,51,19,296,0]),([w64,w95,w98,w109,w115,w128],[1,7,3,64,12,13,70,49,67,36,113,56,25,2,65,560,381,0]),([w46,w63,w74,w98,w133],[9,3,2,35,12,49,17,78,1,43,86,80,13,606,607,328,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x8_ok : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := rfl
noncomputable def stop_G5x9 : List StP := [([w32,w96,w98,w109,w115,w136],[1,4,15,2,18,20,42,181,5,7,25,99,154]),([w84,w96,w105,w109,w129,w136],[7,3,4,20,61,39,1,10,42,161,29,57,58,147,47,41,74,19,98,100,105,94,45]),([w23,w96,w105,w109,w129,w136],[5,7,2,20,3,55,39,1,4,42,99,77,47,19,105,45,0]),([w86,w96,w98,w105,w129,w136],[3,7,2,11,20,4,39,55,1,98,105,57,58,42,19,356]),([w64,w90,w98,w105,w109,w136],[12,4,8,6,3,7,5,17,52,66,62,87,72,10,65,68,19,302])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x9_ok : K true stop_T stop_t 4 stop_D4 stop_G5x9 = true := rfl
noncomputable def stop_G5x10 : List StP := [([w74,w93,w96,w98,w133],[25,2,15,18,7,13,20,78,14,1,281,329,330,327]),([w11,w80,w96,w98,w129,w136],[8,4,12,2,3,47,7,6,20,82,126,108,13,97]),([w63,w74,w96,w98,w133],[13,3,2,7,18,25,17,43,78,14,80,1,281,328,453,327]),([w64,w74,w95,w98,w133],[1,13,3,2,70,7,25,46,23,328,564,257,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x10_ok : K true stop_T stop_t 4 stop_D4 stop_G5x10 = true := rfl
noncomputable def stop_G5x11 : List StP := [([w90,w96,w98,w105,w109,w136],[7,5,4,39,3,11,20,2,1,42,41,45,10,47,19,302,0]),([w64,w74,w98,w113,w115,w128],[1,3,64,12,13,7,2,67,49,36,113,50,9,56,25,97,138,45,484,0]),([w37,w64,w74,w98,w115,w128],[1,13,3,11,73,2,7,9,12,45,18,36,113,153,155,511,0]),([w38,w64,w74,w98,w133,w136],[1,13,3,78,7,2,9,80,88,19,281,412,470,562]),([w74,w80,w98,w111,w115,w129],[8,2,10,6,5,35,3,1,9,12,31,13,19,281]),([w64,w74,w80,w98,w133,w136],[4,13,3,78,7,12,2,196,19,281,611,412,470,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x11_ok : K true stop_T stop_t 4 stop_D4 stop_G5x11 = true := rfl
noncomputable def stop_D5 : BTree StP := (BN (BN (BN (BL stop_G5x0) (BN (BL stop_G5x1) (BL stop_G5x2))) (BN (BL stop_G5x3) (BL stop_G5x4))) (BN (BN (BN (BL stop_G5x5) (BL stop_G5x6)) (BL stop_G5x7)) (BN (BN (BL stop_G5x8) (BN (BL stop_G5x9) (BL stop_G5x10))) (BL stop_G5x11))))
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LL stop_B stop_W stop_I4 stop_G5x0_ok) (LN (LL stop_B stop_W stop_I4 stop_G5x1_ok) (LL stop_B stop_W stop_I4 stop_G5x2_ok))) (LN (LL stop_B stop_W stop_I4 stop_G5x3_ok) (LL stop_B stop_W stop_I4 stop_G5x4_ok))) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_G5x5_ok) (LL stop_B stop_W stop_I4 stop_G5x6_ok)) (LL stop_B stop_W stop_I4 stop_G5x7_ok)) (LN (LN (LL stop_B stop_W stop_I4 stop_G5x8_ok) (LN (LL stop_B stop_W stop_I4 stop_G5x9_ok) (LL stop_B stop_W stop_I4 stop_G5x10_ok))) (LL stop_B stop_W stop_I4 stop_G5x11_ok))))
noncomputable def stop_G6x0 : List StP := [([0x54544444fcfccccc,w64,w74,w98,w115,w129,w136],[4,17,12,1,43,7,10,6,22,3,8,5,13,41]),([w64,w85,w86,w98,w115,w136],[8,34,6,9,22,2,25,66,17,14,37,33,281,228,691,641]),([w64,w74,w85,w86,w98,w115,w136],[4,6,3,8,7,25,2,5,52,63,41,104,19,281,226,691]),([w64,w74,w80,w98,w115,w128,w136],[4,13,10,3,12,5,7,59,57,19,45,281,610,396,489,490,470,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
noncomputable def stop_G6x1 : List StP := [([w74,w93,w96,w99,w129,w133],[16,21,2,15,18,7,1,6,24,20,112,10,111,339,338,340,256,336,0]),([w63,w74,w96,w99,w129,w133],[6,24,3,2,7,18,1,10,17,16,21,80,456,337,455,457,336,452,0]),([w64,w74,w89,w98,w115,w136],[1,8,2,14,5,9,17,6,10,4,23,22,15,25,41,467,260,282,469]),([w64,w74,w98,w113,w115,w129,w136],[1,3,8,12,17,5,6,2,44,4,36,48,76,9,16,13,97,7,19,484,483,469,523,209,470,0]),([w64,w74,w95,w99,w129,w133],[1,6,24,3,2,70,7,16,21,112,26,38,23,337,566,568,567,336,0]),([w37,w64,w74,w98,w115,w129,w136],[1,3,8,2,6,10,5,11,9,4,12,18,36,48,76,37,13,19,511,209,596,0]),([w38,w64,w74,w98,w115,w128,w136],[1,13,10,3,5,7,2,9,31,87,88,19,45,281,703,470,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
noncomputable def stop_G6x2 : List StP := [([w74,w93,w96,w99,w119,w129],[6,15,21,5,2,8,1,33,18,16,172,9,89,257,252,255,250,256]),([w96,w98,w107,w109,w115,w129,w136],[4,3,1,5,39,61,15,18,31,7,16,42,20,8,69,67,41,45,374,296,369]),([w20,w74,w90,w98,w115,w136],[23,60,25,33,1,22,8,2,14,4,17,63,32,228,467,306]),([w64,w74,w98,0xfcfc0000cccc0000,w108,w115,w136],[1,6,3,7,8,25,31,2,59,5,44,9,104,41,19,281,711])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
noncomputable def stop_G6x3 : List StP := [([w74,w88,w96,w98,w115,w136],[2,11,25,15,10,18,20,5,13,4,1,14,9,58,45,281,279,273,283,280,282]),([w84,w96,w109,w115,w129,w136],[16,2,11,20,4,14,61,39,5,15,1,10,42,32,281,350,348,349,0]),([w23,w96,w109,w115,w129,w136],[16,2,11,5,20,14,39,1,61,31,15,4,42,281,353,351,0]),([w86,w96,w98,w115,w129,w136],[2,11,30,16,20,61,5,15,4,8,14,9,32,42,281,355,233]),([w14,w96,w98,w109,w129,w136],[1,7,11,4,2,15,5,47,39,61,160,31,20,82,42,370,359,371,368,372,299,234,0]),([w14,w64,w96,w98,w109,w129,w136],[8,3,5,12,7,6,91,2,66,36,62,17,1,47,52,48,56,82,13,65,163,234,481,0]),([w64,w74,w98,w109,w133,w136],[1,3,7,4,12,13,46,2,254,747,739,281,328,470,0]),([w64,w74,w76,w98,w115,w128],[1,2,11,88,13,70,145,23,7,40,25,46,14,33,487,470,402,325,762,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x3_ok : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
noncomputable def stop_G6x4 : List StP := [([w93,w96,w98,w109,w115,w129,w136],[3,18,5,39,61,20,1,15,2,11,4,16,42,69,281,296,233,0]),([w27,w74,w96,w98,w115,w128],[2,11,15,5,18,20,1,4,7,25,14,13,104,9,281,402,279,403,405,0]),([w74,w96,w98,w128,w133,w136],[25,2,13,15,1,18,9,7,5,124,409,281,412,279]),([w63,w96,w98,w109,w115,w129,w136],[3,18,5,39,1,146,17,8,2,4,140,121,52,48,7,16,42,69,19,442,281]),([w64,w95,w98,w109,w115,w129,w136],[1,12,3,8,17,5,6,2,44,20,36,48,76,66,56,16,13,65,70,19,467,560,354,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x4_ok : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
noncomputable def stop_G6x5 : List StP := [([w15,w96,w98,w109,w115,w136],[1,40,11,14,5,42,18,41,3,281,369,379,299]),([w64,w69,w80,w98,w115,w136],[8,34,6,51,9,17,4,14,12,22,15,32,37,281,649,442,468,0]),([w36,w64,w98,w109,w115,w136],[4,1,34,7,11,12,22,6,37,33,87,15,50,131,23,2,14,364,0]),([w17,w47,w74,w98,w115,w129,w136],[3,8,81,1,5,7,12,2,4,6,27,10,85,57,44,36,48,13,65,19,0]),([w35,w64,w74,w98,w133,w136],[2,4,9,1,17,15,13,7,180,12,281,254,562,756,470])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x5_ok : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
noncomputable def stop_G6x6 : List StP := [([w74,w96,w98,w112,w115,w129,w136],[2,11,3,18,1,5,10,20,9,61,69,6,51,15,281,320,242,0]),([w74,w82,w98,w104,w115,w136],[9,2,3,12,1,7,51,63,4,5,8,17,32,11,14,233,301]),([w64,w74,w89,w95,w98,w115,w136],[1,6,3,8,11,25,2,5,17,52,44,36,9,41,282,556,226]),([w56,w64,w69,w98,w109,w115,w136],[3,7,12,22,6,50,23,53,9,4,1,27,18,8,37,25,72,96,19,302]),([w17,w64,w69,w98,w109,w115,w136],[3,8,7,1,6,12,9,50,4,27,52,81,36,37,74,25,72,96,19,644,652,653,302,0]),([w64,w69,w98,w108,w115,w136],[1,6,3,8,14,5,9,4,17,25,33,203,2,22,26,31,23,15,37,658,654,468,584]),([w56,w74,w98,w114,w115,w129,w136],[3,7,18,5,1,6,2,4,44,36,48,76,93,9,69,67,16,13,125,119,58,19,45,321,386,0]),([w47,w64,w74,w98,w105,w129,w136],[17,12,23,7,2,8,26,6,22,5,1,13,97,19])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x6_ok : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
noncomputable def stop_G6x7 : List StP := [([w23,w74,w90,w98,w115,w136],[1,2,11,5,18,20,4,25,15,8,30,34,100,14,9,6,32,225,306,290,307,0]),([w74,w96,w98,w103,w115,w129,w136],[2,8,3,11,5,18,1,10,17,9,146,69,6,51,52,48,19,442,281]),([w64,w90,w98,w109,w115,w136],[60,34,12,22,4,6,8,14,9,23,197,17,66,32,25,442,225,468,303,0]),([w64,w69,w98,w105,w109,w136],[1,12,6,4,8,22,50,3,7,17,23,87,11,68,19,656,366,302,655,0]),([w38,w64,w98,w109,w115,w129,w136],[12,1,3,8,9,2,7,6,5,29,4,66,44,81,36,48,10,13,65,19,700])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x7_ok : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
noncomputable def stop_G6x8 : List StP := [([w90,w96,w98,w109,w115,w136],[2,11,5,30,4,20,14,39,61,15,1,42,41,75,9,32,25,281,299,303,0]),([w74,w84,w93,w98,w115,w129,w136],[9,3,4,11,1,16,5,20,15,37,6,106,58,35,82,25,194,41,233,323,315,281,0]),([w74,w82,w98,w100,w115,w136],[9,2,3,12,1,7,51,4,5,8,29,177,11,32,14,233,301]),([w46,w63,w74,w98,w115,w128],[12,11,2,35,17,10,43,22,1,49,31,13,86,608,605,451,607,0]),([w64,w74,w98,w109,w111,w115,w129],[1,7,3,5,8,2,12,6,44,48,16,65,13,19,281,386,695,726,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x8_ok : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
noncomputable def stop_G6x9 : List StP := [([w32,w74,w96,w98,w115,w136],[100,15,13,2,20,4,5,1,45,18,7,9,198,279,284,282,287,283,228,0]),([w93,w96,w99,w115,w129,w131],[6,3,24,18,2,7,11,129,98,10,184,16,21,1,15,137,14,20,195,35,333,332]),([w27,w96,w98,w109,w115,w129,w136],[1,4,3,18,5,20,15,2,11,61,16,42,69,281,365]),([w53,w64,w69,w74,w98,w115],[8,26,34,1,4,33,5,9,14,17,11,15,22,23,2,37,387,584,470,642])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x9_ok : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
noncomputable def stop_G6x10 : List StP := [([w32,w74,w90,w96,w98,w115,w136],[6,100,3,18,20,4,15,5,7,9,41,74,75,45,2,290]),([w74,w93,w96,w98,w115,w128],[2,11,25,15,5,18,20,10,7,13,14,1,281,233,320,326,330,0]),([w18,w96,w98,w109,w115,w129,w136],[1,4,3,5,8,2,18,7,16,42,39,69,19,369,375,358,354,0]),([w63,w74,w96,w98,w115,w128],[2,64,13,43,18,17,10,7,11,14,22,25,35,1,281,325,320,451,453,0]),([w64,w74,w95,w98,w115,w128],[1,13,11,145,3,25,14,70,2,46,324,325,470,260,0]),([w64,w74,w78,w80,w98,w115,w136],[4,6,51,3,8,7,2,12,5,52,19,281,502,711,0]),([w64,w74,w98,w105,w114,w129,w136],[7,1,12,17,3,5,6,2,44,36,4,48,77,29,55,13,97,19,45,234,717,718,719,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x10_ok : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
noncomputable def stop_G6x11 : List StP := [([w3,w74,w96,w98,w115,w136],[2,11,25,15,13,18,20,5,10,14,1,87,58,200,281,410,279,283]),([w64,0xbabaaaaa30300000,w74,w98,w115,w129,w136],[1,9,3,8,2,6,5,10,17,22,11,37,13,19,281,484])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x11_ok : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
noncomputable def stop_G6x12 : List StP := [([w86,w96,w98,w109,w115,w129,w136],[2,7,3,11,5,4,39,8,1,18,58,16,42,19,297,351,321,231,357,355,0]),([w17,w96,w98,w109,w115,w129,w136],[3,8,5,1,7,2,39,18,77,16,42,99,19,349,301,361,358,359,360,234,362,0]),([w96,w98,w109,w115,w128,w136],[1,40,2,18,42,5,7,19,45,281,369,373,0]),([w74,w96,w98,w111,w115,w129],[3,7,16,18,10,1,31,20,5,15,14,9,39,30,13,392,225,389,0]),([w56,w96,w98,w109,w115,w129,w136],[3,7,5,4,12,6,20,66,2,18,1,27,62,36,52,48,76,90,16,13,65,69,19,45]),([w64,w69,w86,w98,w115,w136],[50,23,27,22,8,2,14,33,4,17,32,37,41,11,228,639,584,640,641])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x12_ok : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
noncomputable def stop_G6x13 : List StP := [([w38,w96,w98,w115,w129,w136],[2,11,9,30,1,20,15,6,10,5,8,29,14,13,281,390]),([w80,w96,w98,w115,w129,w136],[2,11,4,12,30,20,14,10,6,5,15,13,281,394,0]),([w23,w46,w74,w115,w129,w136],[12,2,11,20,4,14,44,16,55,15,6,25,281,393]),([w74,0xd8d88888d8d88888,w98,w104,w115,w129,w136],[9,2,7,3,12,5,1,8,22,10,63,77,101,19,231]),([0x5151111150500000,w74,w98,w115,w129,w136],[9,1,44,12,4,3,35,2,5,11,55,49,19,677,674,293,511,675,676]),([w46,w64,w74,w98,w133,w136],[27,2,12,7,23,46,17,1,4,78,14,329,281,651,386,382,0]),([w18,w64,w74,w98,w109,w115,w128],[1,3,64,4,12,13,7,2,84,57,50,9,56,65,373,695,487,738,0]),([w27,w64,w74,w98,w133],[17,4,1,15,12,2,13,25,7,104,386,663,404,764,714,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x13_ok : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
noncomputable def stop_G6x14 : List StP := [([w74,w87,w96,w98,w115,w136],[2,11,25,15,13,8,18,20,58,10,281,407,234]),([w14,w64,w74,w98,w114,w129,w136],[7,3,91,5,1,2,12,8,6,36,44,4,48,68,82,13,143,360,720,721,695,722]),([w14,w64,w74,w98,w109,w128,w136],[1,3,5,7,12,13,4,59,33,36,95,57,50,68,45,373,695,722,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x14_ok : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
noncomputable def stop_G6x15 : List StP := [([w74,w96,w98,w133,w136],[2,25,18,1,4,13,20,9,327,254,281,283,329,0]),([w64,w74,w96,w98,w133,w136],[2,46,27,25,3,1,7,281,329,283,327,254,470,0]),([w33,w74,w98,w133,w136],[4,1,9,13,2,18,3,7,12,329,254,505,386]),([w64,w74,w98,w103,w115,w128],[12,2,64,29,1,3,11,7,73,110,14,31,281,325,601,0]),([w14,w64,w69,w98,w109,w136],[1,7,8,50,33,3,12,22,4,68,31,23,15,91,11,120,17,103,371,653,0]),([w64,w69,w98,w107,w109,w115,w136],[1,3,12,6,5,31,141,15,9,52,81,37,25,8,656]),([w18,w64,w69,w98,w109,w115,w136],[1,3,4,12,8,50,9,7,52,13,37,25,19,656,657,652,0]),([w27,w64,w74,w98,w109,w115,w128],[1,3,5,7,4,12,11,2,139,57,25,487,281,733,734,732,610,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x15_ok : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
noncomputable def stop_G6x16 : List StP := [([w96,w98,w100,w115,w129,w136],[9,2,15,11,14,1,18,5,10,20,29,115,51,8,233,225,232,234]),([w27,w74,w90,w96,w98,w115,w136],[3,18,5,4,20,25,15,6,2,10,7,9,41,11,130,290]),([w53,w74,w96,w98,w115,w129],[7,3,2,18,1,4,11,6,5,20,16,33,15,30,8,14,9,13,225,475,389,474,387]),([w22,w64,w74,w98,w115,w129,w136],[1,12,17,2,11,3,5,8,4,6,16,36,48,76,25,19,486,563,0]),([w52,w74,w80,w98,w115,w129,w136],[3,12,1,4,35,33,5,59,6,10,119,57,8,9,77,13,41,107,142,281,511,464]),([w64,w74,w77,w80,w98,w129,w136],[4,8,12,3,6,10,5,7,2,62,31,57,17,19,13,495,469,709,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x16_ok : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := rfl
noncomputable def stop_G6x17 : List StP := [([w28,w74,w93,w98,w115,w129,w136],[3,11,2,9,4,10,6,5,20,15,12,31,16,37,58,13,281,291]),([0x1f1fffff00000000,w74,w96,w98,w115,w129],[7,3,2,18,1,4,11,6,55,5,20,15,30,8,14,386,285,388,321,387,389]),([w74,w90,w98,w104,w115,w136],[60,2,8,14,34,1,5,4,133,17,9,10,63,32,15,6,467,301,290,226]),([w63,w74,w80,w98,w115,w129,w136],[3,12,1,4,8,10,6,5,2,31,85,57,35,13,442,450,0]),([w47,w63,w74,w98,w115,w129,w136],[81,3,22,6,10,1,17,5,8,12,31,85,4,13,41,19,281]),([w74,w80,w98,w114,w115,w129,w136],[2,8,5,10,6,7,3,4,31,18,12,83,13,119,58,19,349,281,393,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x17_ok : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := rfl
noncomputable def stop_G6x18 : List StP := [([w33,w90,w96,w98,w115,w136],[2,11,10,18,25,34,20,5,30,8,4,37,9,14,228,225,227,219,229]),([w96,w98,w105,w109,w129,w136],[1,4,11,7,2,20,15,5,39,10,42,47,369,298,366,367,360,368,0]),([w64,w96,w98,w105,w109,w129,w136],[8,3,5,12,6,17,7,2,66,1,62,36,20,52,48,56,10,13,65,91,19,360,480,378,0]),([w63,w64,w74,w98,w109,w115,w128],[3,22,7,1,12,13,64,2,35,110,116,49,56,25,65,281,325,451,609,610,0]),([w64,w74,w98,w104,w133,w136],[27,2,46,3,9,7,78,17,1,4,31,14,329,281,386,382,645,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x18_ok : K true stop_T stop_t 5 stop_D5 stop_G6x18 = true := rfl
noncomputable def stop_G6x19 : List StP := [([w74,w90,w93,w98,w115,w136],[10,15,5,20,1,6,2,4,11,9,25,34,32,35,290,282,260,0]),([w63,w74,w90,w96,w98,w115,w136],[6,3,18,5,10,17,11,25,8,2,52,48,4,140,121,7,69,9,1,41,19]),([w64,w74,w90,w93,w98,w115,w136],[9,5,6,3,10,17,11,15,4,37,25,41,293,470,441]),([w46,w74,w95,w98,w115,w129,w136],[3,11,2,8,20,4,1,44,31,6,9,10,49,19,64,559,558,0]),([w64,w74,w98,w101,w115,w128],[27,59,1,3,40,2,7,64,373,386,0]),([w43,w64,w74,w98,w133],[78,27,23,7,1,4,12,2,88,386,254,686,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x19_ok : K true stop_T stop_t 5 stop_D5 stop_G6x19 = true := rfl
noncomputable def stop_G6x20 : List StP := [([w74,w91,w96,w98,w115,w136],[2,15,6,100,18,7,5,20,4,1,14,30,9,225,284,283,278]),([w23,w28,w74,w115,w129,w136],[2,11,30,4,6,20,15,5,55,16,8,14,93,12,25,281,393]),([w63,w64,w69,w98,w109,w115,w136],[3,12,22,50,9,17,43,141,6,4,7,76,8,1,37,25,72]),([w63,w64,w74,w98,w133],[17,78,43,13,2,7,1,12,80,328,587,257,281,0]),([w64,w74,w98,w109,w128,w133,w136],[1,2,7,12,13,4,59,33,3,176,185,25,5,124,19,281,751,750,611,470,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x20_ok : K true stop_T stop_t 5 stop_D5 stop_G6x20 = true := rfl
noncomputable def stop_G6x21 : List StP := [([w74,w90,w93,w96,w98,w115,w136],[25,3,10,18,5,20,15,11,2,9,39,41,4,7,278,293,279]),([w74,w90,w98,w114,w115,w136],[2,7,18,1,5,133,15,10,4,20,8,30,6,34,32,14,9,58,25,225,301,305,290,0]),([w96,w98,w108,w115,w129,w136],[2,4,30,8,1,20,16,61,14,15,5,31,13,281,398]),([w63,w74,w90,w98,w115,w136],[30,2,1,22,17,6,10,43,4,32,11,35,8,442,226,443]),([w64,w69,w74,w98,w103,w115,w136],[1,3,11,8,22,9,2,5,51,17,114,191,4,36,76,37,41,6,19,583]),([w15,w38,w64,w74,w98,w115,w136],[1,10,13,7,8,3,5,9,29,52,41,19,281,702,469]),([w15,w64,w74,w80,w98,w115,w136],[4,10,13,7,8,3,5,12,59,57,41,19,281,709,469,408])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x21_ok : K true stop_T stop_t 5 stop_D5 stop_G6x21 = true := rfl
noncomputable def stop_G6x22 : List StP := [([w31,w74,w90,w98,w115,w136],[6,100,3,9,1,5,35,20,8,86,4,32,30,2,34,15,79,58,11,225,284,288,291]),([w74,0xe0e00000eeeeeeee,w96,w98,w115,w129,w136],[2,11,3,20,16,5,6,18,79,69,1,4,58,13,15,281,242]),([w52,w74,w90,w98,w115,w136],[6,3,1,30,2,5,25,35,17,90,34,33,8,86,228,225]),([w11,w64,w74,w80,w98,w129,w136],[4,8,7,6,5,10,3,2,12,36,83,57,68,13,483,505,710,0]),([w14,w47,w64,w74,w98,w129,w136],[23,91,7,2,12,8,26,6,22,5,1,13,143])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x22_ok : K true stop_T stop_t 5 stop_D5 stop_G6x22 = true := rfl
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BL stop_G6x2)) (BN (BL stop_G6x3) (BN (BL stop_G6x4) (BL stop_G6x5)))) (BN (BN (BL stop_G6x6) (BL stop_G6x7)) (BN (BN (BL stop_G6x8) (BL stop_G6x9)) (BN (BL stop_G6x10) (BL stop_G6x11))))) (BN (BN (BN (BN (BL stop_G6x12) (BL stop_G6x13)) (BN (BL stop_G6x14) (BL stop_G6x15))) (BN (BL stop_G6x16) (BL stop_G6x17))) (BN (BN (BN (BL stop_G6x18) (BL stop_G6x19)) (BL stop_G6x20)) (BN (BL stop_G6x21) (BL stop_G6x22)))))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LL stop_B stop_W stop_I5 stop_G6x1_ok)) (LL stop_B stop_W stop_I5 stop_G6x2_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x3_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x4_ok) (LL stop_B stop_W stop_I5 stop_G6x5_ok)))) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x6_ok) (LL stop_B stop_W stop_I5 stop_G6x7_ok)) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x8_ok) (LL stop_B stop_W stop_I5 stop_G6x9_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x10_ok) (LL stop_B stop_W stop_I5 stop_G6x11_ok))))) (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x12_ok) (LL stop_B stop_W stop_I5 stop_G6x13_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x14_ok) (LL stop_B stop_W stop_I5 stop_G6x15_ok))) (LN (LL stop_B stop_W stop_I5 stop_G6x16_ok) (LL stop_B stop_W stop_I5 stop_G6x17_ok))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x18_ok) (LL stop_B stop_W stop_I5 stop_G6x19_ok)) (LL stop_B stop_W stop_I5 stop_G6x20_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x21_ok) (LL stop_B stop_W stop_I5 stop_G6x22_ok)))))
noncomputable def stop_G7x0 : List StP := [([w74,w96,w99,w119,w129,w136],[6,21,5,16,2,84,33,9,1,254,252,251,240,250,0]),([w64,w74,w96,w99,w119,w129,w136],[26,38,23,8,21,84,16,2,5,250,254,251,240,465]),([w33,w74,w99,w119,w129,w136],[4,24,6,5,1,28,33,18,250,254,249,246])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
noncomputable def stop_G7x1 : List StP := [([w74,w96,w99,0xff11ff11ff00ff00,w129,w136],[7,20,5,21,10,2,16,8,9,6,3,1,266,342,343,217,263]),([w75,w96,w99,w115,w129,w136],[14,1,16,21,18,98,6,3,11,407,415,414,240]),([w64,w75,w96,w99,w115,w129,w136],[14,16,24,11,10,27,3,144,29,21,23,1,159,407,415,414,216,413,240]),([w63,w64,w74,w99,w129,w133],[17,10,111,43,80,7,6,24,1,2,337,616,615,580,0]),([w27,w64,w69,w74,w98,w115,w136],[1,34,9,5,6,17,11,22,26,37,442,588,662,281,470,226]),([w64,0xaaffaaaa00000000,w74,w99,w115,w129],[17,10,43,28,8,22,1,7,6,2,465,580,766,767,217])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
noncomputable def stop_G7x2 : List StP := [([w43,w74,w93,w96,w99,w115,w129],[3,6,28,10,1,8,11,2,5,16,21,18,19,260,247,212,259,261,256,262,0]),([w74,w87,w96,w99,w115,w129,w136],[14,6,18,21,2,15,16,11,24,40,20,8,10,71,407,218,416,240,243,0]),([w49,w74,w95,w99,w115,w129,w136],[16,2,20,4,92,11,48,15,24,53,174,173,548,439,309]),([w43,w64,w74,w99,w129,w133],[4,7,3,1,9,24,111,27,88,6,10,23,254,688,466,553,337,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
noncomputable def stop_G7x3 : List StP := [([w74,w96,w99,w117,w129,w136],[3,7,5,21,6,11,47,16,241,238,212,240]),([w40,w96,w99,w115,w129,w136],[6,24,16,8,21,7,11,5,267,266,265]),([w23,w74,w96,w98,w115,w129,w136],[2,11,30,20,16,1,14,5,31,55,15,4,6,12,25,281,306,345,231,322,283,290,320,0]),([w74,w96,w99,w129,w133,w136],[4,15,7,18,1,21,24,9,16,6,2,254,422,336,240,338,0]),([w23,w64,w74,w98,w115,w129,w136],[12,2,11,1,17,16,14,5,31,55,15,4,6,22,25,281,306,485,483,469,470,484,0]),([w64,w74,w96,w99,w129,w133,w136],[26,23,38,2,7,21,16,27,338,254,422,240,465,336,0]),([w33,w74,w99,w129,w133,w136],[4,9,1,6,3,54,18,338,254,412,263,0]),([w64,w74,w98,w107,w109,w115,w129,w136],[1,3,5,12,4,6,59,33,15,31,7,66,9,16,13,8,743,738,695,741,742,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
noncomputable def stop_G7x4 : List StP := [([w52,w64,w74,w98,w109,w115,w129,w136],[3,22,12,6,1,7,59,33,15,5,53,4,8,44,77,16,13,41,281,233,627,464]),([w64,w74,w98,w104,w115,w128,w136],[9,46,3,22,10,29,7,2,1,4,31,14,45,281,233,386,380,644,489,490,645,0]),([w14,w64,w74,w98,w109,w129,w136],[7,4,11,31,3,12,33,5,26,59,1,23,15,22,68,740,234,720,724,481,722,739,0]),([w15,w35,w64,w74,w98,w115,w136],[1,11,40,9,13,14,5,12,281,757,210,756])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
noncomputable def stop_G7x5 : List StP := [([w96,w98,w109,w115,w129,w136],[4,1,2,11,14,15,18,39,20,61,5,42,296,225,359,358,363,364,354,231,0]),([w64,w96,w98,w109,w115,w129,w136],[2,11,5,12,60,17,6,14,66,22,59,33,15,18,13,281,364,479,296,231,359,358,363,0]),([w63,w64,w74,w98,w109,w115,w129,w136],[3,5,12,6,114,43,1,8,22,2,4,7,76,66,9,56,16,13,231,609,364,450,520,470,484,0]),([w64,w74,w98,w101,w115,w129,w136],[9,1,3,8,4,59,2,5,11,27,55,10,22,23,53,6,51,19,373,375,231,293,678,679,0]),([w15,w64,w74,w98,w109,w115,w136],[1,40,75,59,11,5,13,46,22,12,738,739,210,281,379,514,0]),([w27,w64,w74,w98,w115,w128],[1,29,46,40,12,15,7,17,5,2,386,612,402,713,0]),([w64,w74,w98,w128,w133,w136],[1,17,15,46,25,2,4,12,5,124,491,386,254,467,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
noncomputable def stop_G7x6 : List StP := [([w74,w96,0xeeeeffff00000000,w99,w115,w129,w136],[10,15,28,2,20,4,1,5,6,89,21,16,30,9,7,247,312,313,274,217,240,236,278]),([w74,w96,w98,w115,w128,w136],[25,18,1,40,2,13,5,15,9,324,210,281,233,409,411,0]),([w63,w74,w90,w99,w115,w129,w136],[6,9,32,3,30,43,1,21,16,35,8,34,24,260,444,441,220,217,0]),([w64,w74,w96,w98,w115,w128,w136],[2,46,22,27,25,3,7,17,10,14,281,233,210,470,491,320,490,283,0]),([w33,w74,w98,w115,w128,w136],[1,15,40,13,29,18,12,2,386,500,210,0]),([w64,w74,0xeeeeffffcccccccc,w99,w115,w129,w136],[3,6,4,53,24,10,1,79,2,5,16,175,21,11,15,23,260,466,545,312,208,207]),([w63,w74,w92,w99,w115,w129,w136],[6,128,30,1,43,2,16,22,11,17,8,4,10,7,574,220,578,436,318,432]),([w64,w74,w98,w104,w109,w115,w129,w136],[3,7,5,8,1,2,12,26,63,4,6,10,46,190,19,225,231,281,681,364,682,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
noncomputable def stop_G7x7 : List StP := [([w74,w90,w93,w96,w99,w115,w129,w136],[16,3,18,10,21,2,30,34,11,9,149,1,4,7,294,247,217,0]),([w30,w74,w93,w99,w115,w129,w136],[6,24,9,3,15,10,54,40,16,1,21,28,5,316,260,315,217,314]),([w30,w63,w74,w99,w115,w129,w136],[6,9,24,32,3,16,8,28,2,11,30,40,54,21,43,5,316,447,448,217,436,446]),([w35,w63,w64,w74,w98,w115,w129,w136],[3,1,8,2,9,11,5,6,43,17,114,22,12,16,4,186,37,13,281,231,449,575,0]),([w18,w64,w74,w98,w109,w115,w129,w136],[1,3,4,5,8,12,2,6,7,66,9,16,13,19,738,375,695,678,487,652,744,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x7_ok : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
noncomputable def stop_G7x8 : List StP := [([w64,w74,w98,w103,w115,w129,w136],[9,1,12,3,8,2,22,11,10,114,18,4,51,19,600,231,595,449,364,598,0]),([w44,w64,w74,w98,w115,w136],[1,51,15,13,4,17,5,12,2,386,588,364,637]),([w64,w69,w74,w98,w104,w115,w136],[8,34,9,26,51,1,17,5,14,22,31,2,15,63,4,37,6,281,644,645,386,586,585,438,581]),([w64,w86,w98,w115,w129,w136],[27,23,2,66,4,7,5,8,16,17,33,13,233,692,479,690,689,234,0]),([w64,w74,w86,w98,w115,w129,w136],[23,26,8,2,22,14,13,385,233,479,689,690,692,271,234,0]),([w64,w74,0xceceeeeececeeeee,w98,w115,w129,w136],[3,11,26,5,27,33,14,17,2,15,60,13,225,306,231,234,483,596,484])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x8_ok : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
noncomputable def stop_G7x9 : List StP := [([w96,w99,w115,w129,w131,w136],[16,1,21,30,2,15,4,40,98,415,397,419,418,216,0]),([w64,w96,w99,w115,w129,w131,w136],[16,21,60,23,144,7,148,1,26,129,419,415,397,418,492]),([w64,w69,w74,w97,w98,w115,w136],[1,8,34,6,5,31,9,52,4,37,2,17,11,14,281,658,581,515,586,659,660,661,0]),([w27,w64,w74,w98,w109,w115,w129,w136],[1,3,4,12,5,11,2,33,7,6,16,13,130,442,470,730,732,731,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x9_ok : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
noncomputable def stop_G7x10 : List StP := [([w31,w74,w90,w99,w115,w129,w136],[3,6,55,35,21,9,4,1,32,30,34,79,40,71,11,20,86,284,275,289,217,295,288,0]),([w65,w74,w96,w99,w115,w129,w136],[10,15,28,2,20,4,1,48,6,11,89,21,8,16,7,9,247,436,432,433,435,312,240,236,437]),([w52,w74,w90,w99,w115,w129,w136],[3,6,35,9,33,4,1,15,21,79,71,30,34,32,16,90,86,8,17,24,284,462,461,220,463,288,217,0]),([w52,w74,w83,w99,w115,w129,w136],[6,3,123,32,54,15,28,29,1,33,24,9,10,5,284,535,534,309,533]),([w64,w74,0xddddcccccccccccc,w99,w115,w129,w136],[3,6,10,8,24,4,1,29,2,5,14,21,15,148,284,217,539,536,208,207]),([w74,0xeeeeaaaa00000000,w92,w99,w115,w129,w136],[16,128,30,1,2,43,102,10,52,17,21,7,574,318,278,633,217]),([w46,w64,w74,w98,w115,w128,w136],[12,2,22,46,29,3,7,10,1,4,45,281,233,386,380,490,489,649,651,0]),([w64,w74,w98,w109,w114,w115,w129,w136],[3,7,5,1,8,2,12,6,44,4,48,10,13,65,19,281,306,723,724,652,725,727,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x10_ok : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
noncomputable def stop_G7x11 : List StP := [([w33,w90,w96,w99,w115,w129,w136],[6,3,2,18,21,9,8,16,34,11,20,24,14,223,219,221,224,222,217,0]),([w83,w96,w99,w115,w129,w136],[4,7,3,18,54,5,20,14,10,6,24,15,28,309,308,217,310]),([w64,w74,0xeeeeaaaacccc0000,w99,w115,w129,w136],[6,9,21,1,22,3,8,17,16,11,26,34,23,53,19,574,556,573,318]),([w43,w64,w74,w98,w115,w128],[10,1,40,13,27,14,3,64,12,2,386,612,210,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x11_ok : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
noncomputable def stop_G7x12 : List StP := [([w74,w90,w93,w99,w115,w129,w136],[15,20,10,21,16,4,102,11,1,2,34,6,24,32,57,35,71,290,275,291,260,292,217,0]),([w74,w84,w96,w98,w115,w129,w136],[2,11,30,4,20,16,14,55,15,9,1,6,93,32,25,281,385,266,322,320,311,290,0]),([w63,w74,w90,w96,w99,w115,w129,w136],[6,3,18,11,21,8,16,2,30,34,4,7,9,1,294,445,242,0]),([w64,w74,w90,w93,w99,w115,w129,w136],[9,6,3,21,11,10,17,15,16,34,278,217,275,466,467,0]),([w63,w64,w69,w74,w98,w115,w136],[6,43,51,8,22,17,1,34,7,37,11,2,588,582,226,442,520,0]),([w47,w64,w74,w98,w109,w115,w129,w136],[23,7,22,8,2,12,26,6,5,1,4,10,13,65,19,281,715,729,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x12_ok : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
noncomputable def stop_G7x13 : List StP := [([w74,w91,w96,w99,w115,w129,w136],[3,6,55,4,7,2,18,71,1,30,9,20,202,14,284,275,344,217,236,240,0]),([w55,w74,w96,w98,w115,w129,w136],[3,6,18,2,7,5,4,1,44,16,20,30,32,11,33,13,14,225,385,233,266,322,431,320,234,0]),([w20,w74,w96,w98,w115,w129,w136],[3,11,6,27,2,5,14,4,63,16,17,60,1,31,33,13,225,306,233,234,0]),([w33,w74,w82,w98,w115,w136],[3,8,2,51,6,14,9,4,5,12,18,85,11,233,210,496,504,502,0]),([w64,w74,w82,w98,w115,w136],[27,23,26,2,8,14,51,5,4,12,11,233,210,496,504,502,0]),([w63,w64,w74,w98,w115,w128],[17,43,10,22,13,12,7,1,2,11,325,612,470,260,281,0]),([w52,w64,w69,w74,w98,w115,w136],[26,34,22,9,2,25,53,17,14,4,33,8,1,77,37,281,228,347,621]),([w46,w64,w69,w74,w98,w115,w136],[2,7,5,9,26,23,17,11,4,22,32,1,6,44,37,51,41,8,14,442,649,647,502,585,586,226,651,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x13_ok : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
noncomputable def stop_G7x14 : List StP := [([w27,w74,w96,w98,w115,w129,w136],[15,16,6,20,4,2,1,5,7,9,13,290,324,402,401,293,233,0]),([w15,w74,w96,w98,w115,w136],[13,75,25,40,1,18,5,11,9,324,283,210,281,234,0]),([w27,w33,w74,w98,w115,w129,w136],[79,1,15,12,4,2,7,18,13,386,500,402,513]),([w15,w33,w74,w98,w115,w136],[10,29,7,1,40,11,3,12,5,18,19,234,210,495]),([w43,w64,w74,w98,w104,w115,w129,w136],[3,5,1,26,10,27,8,31,2,9,22,53,17,7,4,37,56,46,19,386,373,681,682,281]),([w64,w74,w98,0xfafaaaaa00000000,w104,w115,w129,w136],[9,3,5,17,43,26,1,10,22,31,8,12,46,7,41,386,599,449]),([w64,w74,w98,w109,w115,w128,w136],[1,12,40,13,3,5,7,46,22,2,59,19,738,210,281,741,373,325,515,470,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x14_ok : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
noncomputable def stop_G7x15 : List StP := [([w15,w64,w74,w96,w98,w115,w136],[10,11,5,3,22,13,8,25,41,1,17,19,234,281,364,488,324]),([w64,0xbabaaaaababaaaaa,w74,w98,w115,w129,w136],[3,8,6,54,10,14,1,31,5,22,17,15,4,13,281,301,483,469,470,484]),([w64,0xafafffffaaaaaaaa,w74,w98,w115,w129,w136],[11,26,22,12,2,17,15,10,1,53,13,14,281,386,761])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x15_ok : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
noncomputable def stop_G7x16 : List StP := [([w74,w96,w97,w98,w115,w129,w136],[1,18,6,3,30,7,31,4,9,11,13,19,225,324,399,266,400,0]),([w74,w96,w98,w104,w115,w129,w136],[2,11,15,60,63,17,1,10,5,8,31,14,9,93,4,6,101,22,281,301,322,283,290,320,0]),([w33,w74,w97,w98,w115,w129,w136],[1,9,59,3,4,6,18,31,7,11,13,500,399,233,349,496,512]),([w33,w74,w98,w104,w115,w129,w136],[3,9,2,12,8,14,63,10,22,1,31,27,4,29,101,11,233,301,234,495,479,476,0]),([w64,w74,w89,w95,w99,w115,w129,w136],[1,6,3,8,17,21,11,16,2,34,19,193,548,220,556,275,0]),([w35,w64,w74,w98,w115,w128,w136],[2,4,29,5,1,9,13,15,7,33,14,12,57,281,210,484,470,490,489,756,0]),([w64,w74,w76,w98,w115,w129,w136],[1,4,3,8,79,6,17,5,26,23,22,53,9,2,29,13,757,402,487,231,293,596,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x16_ok : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
noncomputable def stop_G7x17 : List StP := [([w33,w74,w81,w98,w129,w136],[6,8,4,3,29,31,7,9,20,83,2,12,19,13,11,500,499,231,498]),([w15,w46,w64,w74,w98,w115,w136],[11,5,10,3,29,12,22,46,41,1,19,234,281,604,649,406,0]),([w64,w74,w98,w133,w136],[9,1,2,13,4,17,78,7,23,12,562,469,254,329,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x17_ok : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
noncomputable def stop_G7x18 : List StP := [([w32,w74,w96,w99,w115,w129,w136],[3,6,55,4,24,71,1,8,2,20,15,89,7,9,199,284,247,285,223,236,240,275,0]),([w50,w74,w96,w99,w115,w129,w136],[6,3,4,30,2,7,28,1,48,10,24,9,20,182,14,294,260,434,236,240]),([w33,w74,w98,w100,w115,w129,w136],[3,9,2,12,8,14,10,1,31,115,11,4,5,29,233,301,509,234,349,495,0]),([w64,w74,w98,w100,w115,w129,w136],[23,9,7,2,12,8,10,22,115,11,1,4,31,29,14,233,301,509,234,349,483,0]),([w53,w64,w74,w98,w115,w129],[23,9,2,1,26,7,4,17,5,16,8,33,14,13,233,694,479,695,693,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x18_ok : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
noncomputable def stop_G7x19 : List StP := [([0x11110000ffff0000,w74,w96,w99,w115,w129,w136],[6,3,4,30,2,7,28,1,5,10,24,9,20,123,14,294,260,319,236,240]),([w74,w93,w96,w99,w115,w128,w129],[3,6,2,21,7,11,1,20,10,16,24,89,14,106,260,247,212,334,335,217,256,0]),([w28,w74,w96,w98,w115,w129,w136],[2,11,30,4,6,20,14,10,15,1,16,9,32,13,281,348,283,322,271,320,290,0]),([w3,w74,w96,w99,w115,w129,w136],[3,6,7,2,21,10,18,40,24,11,20,14,201,16,71,410,421,420,247,236,240,0]),([w63,w74,w96,w99,w115,w128,w129],[10,43,2,24,17,8,1,7,21,6,11,89,16,35,14,9,157,247,436,454,458,331,243,410,457,0]),([w64,w74,w95,w99,w115,w128,w129],[1,6,3,70,7,8,24,2,10,11,21,76,38,16,246,331,565,466,556,0]),([w38,w64,w74,w98,w115,w129,w136],[3,8,6,14,10,5,1,2,9,31,29,11,15,22,301,293,349,391,483,469,470,484,701,0]),([w47,w64,w74,w98,w115,w129,w136],[12,2,11,6,4,17,10,14,15,1,22,5,32,13,281,348,469,483,484,470,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x19_ok : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
noncomputable def stop_G7x20 : List StP := [([w32,w74,w90,w96,w99,w115,w129,w136],[6,3,55,18,21,4,20,71,15,34,7,9,24,75,2,290,275,0]),([w74,w96,w99,w128,w129,w133,w136],[16,2,15,18,6,21,1,7,24,89,4,112,134,409,247,338,422,423,0]),([w27,w64,w74,w96,w98,w115,w129,w136],[3,5,27,11,6,2,16,17,15,7,1,63,44,62,36,48,13,233,290,442,386,293,320]),([w64,w74,w80,w98,w115,w129,w136],[3,8,6,14,4,10,12,5,23,32,59,15,1,22,13,348,479,483,469,293,470,484,502,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x20_ok : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := rfl
noncomputable def stop_G7x21 : List StP := [([w74,w90,w96,w98,w115,w136],[25,2,7,34,10,5,4,30,11,8,15,20,9,39,210,281,266,304,282,270,0]),([w31,w74,w96,w98,w115,w129,w136],[6,18,55,3,7,2,5,11,8,1,13,19,225,324,286,233,266,347,0]),([w52,w74,w96,w98,w115,w129,w136],[18,6,15,1,16,2,7,22,8,90,13,225,324,460,233,347,0]),([w64,w74,w90,w96,w98,w115,w136],[2,11,5,6,27,8,25,34,10,14,17,15,60,9,225,210,266,304,282,386,0]),([w46,w74,w96,w98,w115,w129,w136],[2,11,30,4,44,20,14,10,15,1,6,9,32,49,281,348,283,322,429,320,290,477,0]),([w64,w74,w98,w105,w109,w129,w136],[4,8,1,3,5,6,7,12,26,23,22,17,11,19,737,738,717,360,480,720,0]),([w64,w74,w98,0xfafaaaaaaaaaaaaa,w115,w129,w136],[22,10,8,12,2,17,14,6,3,1,13,281,386,758])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x21_ok : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := rfl
noncomputable def stop_G7x22 : List StP := [([w33,w46,w74,w98,w115,w129,w136],[3,9,2,12,8,4,11,10,14,32,1,18,44,5,29,49,233,348,349,234,495,518]),([w64,w74,w89,w99,w115,w129,w136],[34,6,8,14,10,4,9,1,17,23,21,16,15,40,151,24,467,260,220,275,208,207,0]),([w46,w63,w74,w98,w115,w129,w136],[12,2,8,40,17,11,43,44,10,5,1,32,31,35,49,442,231,604,602,603,0]),([w64,w67,w74,w98,w115,w129,w136],[23,26,8,27,22,12,14,1,2,13,386,669,670,293,473]),([w20,w64,w74,w98,w109,w115,w129,w136],[3,8,5,7,12,2,1,6,4,26,44,16,13,65,19,225,231,281,708,707])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x22_ok : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := rfl
noncomputable def stop_G7x23 : List StP := [([w74,w93,w96,w98,w115,w129,w136],[15,10,18,16,5,2,6,1,9,7,13,290,324,260,233,321,317,0]),([w74,w96,w98,w114,w115,w129,w136],[2,11,5,30,20,10,15,6,1,31,14,12,93,4,16,13,281,301,322,266,320,213,290,0]),([w63,w74,w96,w98,w115,w129,w136],[6,3,18,5,1,10,43,16,2,8,4,22,7,30,11,13,324,260,231,449,410,321,440,0]),([w64,w74,w93,w96,w98,w115,w129,w136],[3,6,5,10,27,11,17,15,2,16,1,131,13,293,233,386,278,0]),([w64,w74,w98,w114,w115,w129,w136],[12,2,11,6,17,10,14,1,31,5,15,4,22,9,16,13,281,301,483,469,438,484,395]),([w64,w74,w95,w98,w115,w129,w136],[6,3,53,5,1,16,26,2,17,22,11,13,19,324,260,231,479,556,555,0]),([w46,w52,w74,w98,w115,w129,w136],[12,2,1,44,22,3,90,10,17,86,8,49,281,233,626,464,625,0]),([w15,w64,w74,w98,w104,w115,w136],[8,29,10,3,5,22,46,14,41,4,234,281,644,600,406,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x23_ok : K true stop_T stop_t 6 stop_D6 stop_G7x23 = true := rfl
noncomputable def stop_G7x24 : List StP := [([w33,w96,w98,w115,w129,w136],[3,9,2,18,6,7,16,11,12,10,20,13,14,233,219,235,225,234,214,0]),([w33,w74,w98,w117,w129,w136],[3,6,85,83,9,7,2,47,4,12,13,11,241,233,496,237]),([0x1111000033330000,w64,w74,w99,w115,w129,w136],[1,2,11,102,17,6,23,14,16,4,10,21,24,8,5,467,438,448,208,207,312]),([w64,w69,w98,w109,w115,w136],[1,3,8,4,6,14,9,17,12,22,33,50,2,11,37,364,281,442,653,652,0]),([w43,w46,w64,w74,w98,w115,w129,w136],[3,4,9,8,2,12,26,5,10,17,7,1,18,62,57,90,56,46,19,386,373,683,231,293,684,467,685]),([w27,w64,w74,w98,w104,w115,w129,w136],[9,3,5,17,1,11,2,15,12,22,10,7,26,4,23,106,46,164,386,484,293,231])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x24_ok : K true stop_T stop_t 6 stop_D6 stop_G7x24 = true := rfl
noncomputable def stop_G7x25 : List StP := [([w64,w74,w90,w98,w115,w136],[6,3,8,5,10,14,60,23,25,34,9,2,11,210,442,266,304,271,226,293,470,0]),([w33,w74,0xd0d00000d0d00000,w98,w115,w129,w136],[3,9,2,12,8,4,11,10,14,32,18,1,5,29,115,51,233,348,349,234,495,510]),([w56,w64,w74,w98,w109,w115,w129,w136],[3,7,5,12,6,53,4,26,23,22,2,1,8,66,9,16,13,65,19,360,479,478,482,234,715,716,0]),([w17,w64,w74,w98,w109,w115,w129,w136],[3,8,5,7,1,2,12,6,4,44,36,48,66,9,16,13,65,19,301,360,701,225,652,724,234,728,0]),([w64,w74,w98,w108,w115,w129,w136],[1,3,6,5,8,4,31,59,2,14,26,13,738,399,225,231,479,659,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x25_ok : K true stop_T stop_t 6 stop_D6 stop_G7x25 = true := rfl
noncomputable def stop_G7x26 : List StP := [([w74,w88,w96,w99,w115,w129,w136],[16,2,15,18,21,7,10,4,1,24,11,6,20,30,71,9,40,28,75,14,247,277,216,273,223,240,236,278,275,276,0]),([w55,w64,w69,w74,w98,w115,w136],[6,23,8,4,22,27,2,33,14,1,26,63,32,37,41,17,228,639,584,515,586,271,581,643,0]),([w20,w64,w69,w74,w98,w115,w136],[8,22,2,6,34,9,25,17,14,4,26,1,44,37,33,281,228,646,648]),([w64,w70,w74,w98,w115,w136],[1,6,54,51,15,4,5,27,22,12,2,588,438,210,281,638]),([w38,w64,w74,w98,w104,w115,w129,w136],[3,8,2,7,1,5,26,10,9,22,63,37,6,46,19,293,476,704,699,647,349])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x26_ok : K true stop_T stop_t 6 stop_D6 stop_G7x26 = true := rfl
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BN (BL stop_G7x4) (BL stop_G7x5))) (BN (BN (BN (BL stop_G7x6) (BL stop_G7x7)) (BN (BN (BL stop_G7x8) (BL stop_G7x9)) (BL stop_G7x10))) (BN (BN (BL stop_G7x11) (BL stop_G7x12)) (BL stop_G7x13)))) (BN (BN (BN (BN (BL stop_G7x14) (BL stop_G7x15)) (BN (BL stop_G7x16) (BL stop_G7x17))) (BN (BL stop_G7x18) (BN (BL stop_G7x19) (BL stop_G7x20)))) (BN (BN (BN (BL stop_G7x21) (BL stop_G7x22)) (BN (BL stop_G7x23) (BL stop_G7x24))) (BN (BL stop_G7x25) (BL stop_G7x26)))))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LL stop_B stop_W stop_I6 stop_G7x1_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x2_ok) (LL stop_B stop_W stop_I6 stop_G7x3_ok))) (LN (LL stop_B stop_W stop_I6 stop_G7x4_ok) (LL stop_B stop_W stop_I6 stop_G7x5_ok))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x6_ok) (LL stop_B stop_W stop_I6 stop_G7x7_ok)) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x8_ok) (LL stop_B stop_W stop_I6 stop_G7x9_ok)) (LL stop_B stop_W stop_I6 stop_G7x10_ok))) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x11_ok) (LL stop_B stop_W stop_I6 stop_G7x12_ok)) (LL stop_B stop_W stop_I6 stop_G7x13_ok)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x14_ok) (LL stop_B stop_W stop_I6 stop_G7x15_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x16_ok) (LL stop_B stop_W stop_I6 stop_G7x17_ok))) (LN (LL stop_B stop_W stop_I6 stop_G7x18_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x19_ok) (LL stop_B stop_W stop_I6 stop_G7x20_ok)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x21_ok) (LL stop_B stop_W stop_I6 stop_G7x22_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x23_ok) (LL stop_B stop_W stop_I6 stop_G7x24_ok))) (LN (LL stop_B stop_W stop_I6 stop_G7x25_ok) (LL stop_B stop_W stop_I6 stop_G7x26_ok)))))
noncomputable def stop_G8x0 : List StP := [([w43,w74,w96,w99,w115,w129,w136],[6,24,1,3,8,4,2,16,21,5,19,258,210,248,212,243,236,0]),([w15,w74,w96,w99,w115,w129,w136],[6,21,8,24,40,11,10,9,16,246,210,240,417,217,218,0]),([w15,w33,w74,w99,w115,w129,w136],[7,4,29,10,1,102,3,40,75,28,18,19,218,210,408,0]),([w49,w52,w74,w99,w115,w129,w136],[54,6,92,32,34,1,35,79,24,15,8,16,2,28,53,22,541,217,549,542,212,0]),([w64,w67,w74,w99,w115,w129,w136],[26,38,27,23,8,21,54,14,1,4,5,465,522,473,669,217,0]),([w64,w74,w99,w119,w129,w136],[4,84,120,3,8,5,27,26,38,1,23,2,515,672,250,253,0]),([w64,0xaaffaaaaaaffaaaa,w74,w99,w115,w129,w136],[17,10,22,3,8,14,1,6,21,218,770,768,217,211,769,0]),([w64,w74,w75,w99,w115,w129,w136],[14,4,3,29,8,5,23,16,26,38,9,21,488,210,771,772,216,217,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
noncomputable def stop_G8x1 : List StP := [([w31,w74,w96,w99,w115,w129,w136],[6,24,18,71,2,15,55,30,11,7,8,1,5,246,217,341,284,212,0]),([w52,w74,w96,w99,w115,w129,w136],[16,21,18,5,15,2,30,1,6,8,7,90,246,217,459,284,212,0]),([w43,w64,w74,w96,w99,w115,w129,w136],[10,28,15,5,2,16,21,6,62,8,53,465,246,210,248,216,217,0]),([w31,w64,w74,w99,w115,w129,w136],[9,24,15,71,1,55,26,4,11,38,2,5,438,246,341,212,207]),([w15,w64,w74,w96,w99,w115,w129,w136],[10,11,38,3,21,16,6,28,8,19,281,218,210,217,216,488,0]),([w33,w43,w74,w99,w115,w129,w136],[10,28,15,1,4,24,6,8,18,79,9,5,465,210,507,493,506,508,263,0]),([w64,0xbbbbbbbb00000000,w74,w99,w115,w129,w136],[6,24,1,3,28,43,10,9,27,5,522,210,521,466]),([w43,w49,w64,w74,w99,w115,w129,w136],[10,23,6,53,28,27,2,4,54,8,17,38,32,22,19,465,210,551,554,217,309,515,553,550,544])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
noncomputable def stop_G8x2 : List StP := [([w74,w93,w96,w99,w115,w129,w136],[16,21,5,18,2,15,10,30,6,1,246,317,260,212,217,290,0]),([w63,w74,w96,w99,w115,w129,w136],[6,24,18,43,21,2,8,28,30,11,16,17,4,10,7,5,246,440,216,260,258,217,0]),([w64,w74,w93,w99,w115,w129,w136],[9,24,15,28,1,10,6,2,7,5,438,246,317,212]),([w64,w74,w93,w96,w99,w115,w129,w136],[16,2,21,27,5,6,3,158,60,1,11,7,294,246,465,317,217,278,0]),([w49,w63,w74,w99,w115,w129,w136],[9,26,43,4,92,2,1,28,40,24,8,20,10,35,11,22,309,541,547,0]),([w64,w74,w95,w99,w115,w129,w136],[6,24,1,21,3,8,2,16,11,17,26,38,5,19,246,555,216,556,260,419,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
noncomputable def stop_G8x3 : List StP := [([w33,w96,w99,w115,w129,w136],[3,8,5,18,9,29,14,10,20,2,28,21,11,15,16,214,218,219,215,216,230,217,0]),([w33,w74,w96,w99,w115,w129,w136],[3,8,24,6,28,2,14,16,21,11,10,5,210,212,214,215,218,236,240,0]),([w74,w96,w99,w115,w124,w129,w136],[6,21,1,8,5,11,16,9,10,28,246,210,245,240,218]),([w74,w96,w99,w115,0xffeeffeeffeeffee,w129,w136],[21,7,55,5,6,11,8,71,9,2,266,246,264,268,217,0]),([w12,w74,w96,w99,w115,w129,w136],[24,7,10,28,18,16,21,11,6,3,8,5,266,246,269,218]),([w74,w96,w99,w115,w120,w129,w136],[21,8,5,33,16,11,20,266,246,425,216,268,0]),([w8,w74,w96,w99,w115,w129,w136],[24,7,10,28,18,16,21,11,17,4,6,62,8,5,266,246,428,216,427]),([w61,w74,w96,w99,w115,w129,w136],[26,3,7,4,60,5,2,21,132,75,32,11,92,16,210,212,429,430,266]),([w49,w74,w96,w99,w115,w129,w136],[6,3,8,4,48,14,18,2,92,15,24,9,28,32,11,210,217,431,439,240,438,0]),([w64,w74,w96,w99,w115,w124,w129,w136],[10,28,8,3,7,5,16,21,11,27,62,19,218,210,245,236,216,217]),([w12,w64,w74,w96,w99,w115,w129,w136],[10,28,17,14,8,16,21,5,6,3,1,218,246,266,269,426]),([w33,w74,w99,w117,w129,w136],[6,24,9,2,3,85,29,83,5,28,8,7,47,4,33,212,237,241,263,494,493,0]),([w33,w74,w99,w115,w117,w129,w136],[24,8,33,10,28,7,5,18,3,496,497,237,216,240]),([w33,w74,w81,w99,w129,w136],[6,24,28,8,9,7,4,3,29,20,83,19,5,497,498,499,216,236,0]),([w33,w74,w99,w115,w124,w129,w136],[4,1,28,8,10,5,3,137,6,18,29,19,218,210,244]),([w64,w74,w99,w117,w129,w136],[91,23,26,38,2,83,85,8,7,16,21,5,212,515,237,0]),([w33,w74,w99,w115,w120,w129,w136],[24,8,33,10,28,7,5,18,4,29,496,497,424,216,425,239]),([w33,w49,w74,w99,w115,w129,w136],[3,8,9,14,29,4,34,6,10,32,48,18,92,212,210,516,517,496]),([w40,w64,w74,w99,w115,w129,w136],[6,24,8,7,32,26,38,5,268,497,515,525,217,0]),([w64,w74,0xcceecceecceeccee,w99,w115,w129,w136],[6,32,7,24,16,21,8,14,5,246,515,527,216]),([0x5544554455445544,w64,w74,w99,w115,w129,w136],[6,24,9,8,5,427,515,522,217,629]),([w66,w74,w99,w115,w129,w136],[6,24,1,9,2,5,121,26,11,7,21,246,210,630]),([w64,w66,w74,w99,w115,w129,w136],[6,24,9,2,43,26,38,8,7,11,21,5,246,210,630]),([w60,w74,w99,w115,w129,w136],[3,4,8,14,9,5,1,29,18,6,24,10,15,210,631,493,216]),([0x22222222aaaaaaaa,w74,w99,w115,w129,w136],[3,6,27,4,1,24,29,5,8,10,14,210,506,667,216]),([w43,w64,w74,w99,w119,w129,w136],[15,27,4,120,84,23,8,2,56,5,258,465,438,672,673])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x3_ok : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
noncomputable def stop_G8x4 : List StP := [([w74,w94,w99,w115,w129,w136],[6,21,1,9,5,2,15,26,7,11,246,210,472]),([w64,w74,w94,w99,w115,w129,w136],[6,24,9,3,11,14,26,23,38,21,5,246,210,472]),([w64,w74,w99,w129,w133,w136],[9,4,15,7,17,1,26,38,23,21,776,775,338,207,254,614,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x4_ok : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
noncomputable def stop_G8x5 : List StP := [([w64,w74,w98,w109,w115,w129,w136],[3,4,8,1,14,6,5,33,12,26,23,2,11,22,210,727,724,652,479,725,231,438,483,515,0]),([w35,w64,w74,w98,w115,w129,w136],[1,3,11,4,9,14,6,17,5,2,23,12,26,22,54,13,210,479,755,753,754,231,596,438,225,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x5_ok : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
noncomputable def stop_G8x6 : List StP := [([w30,w74,w96,w99,w115,w129,w136],[16,3,11,18,14,2,24,32,15,21,9,20,28,5,210,217,311,316,240,0]),([w64,w74,w90,w99,w115,w129,w136],[3,8,14,9,4,6,21,34,23,60,16,210,271,275,272,266,217,466,442,220,0]),([w30,w64,w74,w99,w115,w129,w136],[3,8,5,9,16,14,2,11,24,15,54,21,32,28,210,217,311,316,207,466,0]),([w64,w74,w83,w99,w115,w129,w136],[7,23,5,54,10,14,6,24,28,15,32,8,9,309,210,471,535,207,208,466,0]),([0x5555000000000000,w64,w74,w99,w115,w129,w136],[9,6,24,29,3,1,7,40,33,123,8,16,2,21,53,22,19,541,217,540,542,205,207,212,0]),([w74,w92,w99,w115,w129,w136],[3,7,9,4,1,52,16,17,21,10,14,23,11,15,242,557,205,579,266,217,572,0]),([w64,w74,w92,w99,w115,w129,w136],[9,3,21,16,11,22,14,17,217,557,205,242,572,579,266,466,0]),([w64,w74,w98,w115,w128,w136],[9,1,13,3,40,5,10,7,27,29,22,12,23,2,19,612,210,386,491,765,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x6_ok : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
noncomputable def stop_G8x7 : List StP := [([w64,w70,w74,w99,w115,w129,w136],[4,15,9,27,23,10,6,71,28,7,24,438,589,638,210,216,217,0]),([w64,w74,w99,w115,w129,w131,w136],[6,1,3,40,21,38,8,29,16,2,14,26,23,9,5,772,210,665,492,217,419,466,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x7_ok : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
noncomputable def stop_G8x8 : List StP := [([w74,w90,w96,w99,w115,w129,w136],[3,7,4,18,16,8,10,30,34,2,11,21,9,19,210,271,266,275,272,217,281,0]),([w64,w74,w90,w96,w99,w115,w129,w136],[3,6,8,14,27,21,34,60,16,2,11,9,210,217,271,275,272,266,465,0]),([w64,w65,w74,w99,w115,w129,w136],[9,6,1,24,15,17,10,28,7,2,22,541,546,466,543,212,205,0]),([w64,w69,w74,w98,w115,w136],[6,8,34,51,1,4,5,9,14,17,22,23,2,11,364,515,581,586,523,0]),([0x3333000000000000,w64,w74,w99,w115,w129,w136],[6,21,10,15,38,40,9,27,23,29,28,5,594,210,466,666,216,217,207]),([w55,w64,w74,w98,w115,w129,w136],[27,23,2,7,12,4,6,8,1,26,63,5,16,13,233,698,479,696,697,210,537,515,483,484,234,0]),([w20,w64,w74,w98,w115,w129,w136],[27,23,2,8,22,14,12,6,1,16,26,44,13,11,233,706,707,479,708,306,569,485,234,0]),([w64,w74,w99,w115,w129,0xffffaaaaaaaaaaaa,w136],[27,26,38,23,7,1,76,16,2,21,22,19,465,773,538,774,217])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x8_ok : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
noncomputable def stop_G8x9 : List StP := [([w44,w64,w74,w99,w115,w129,w136],[1,6,24,54,4,15,17,10,28,23,589,636,466,205,552,216,217,0]),([w64,w74,w98,w104,w115,w129,w136],[9,3,8,14,17,26,1,10,2,5,31,22,12,11,63,46,699,293,231,479,599,301,681,682,438,569,0]),([w64,w74,w97,w98,w115,w129,w136],[9,1,6,3,7,27,5,59,31,22,8,26,23,11,13,19,612,479,759,399,233,225,515,760,0]),([w27,w64,w74,w98,w115,w129,w136],[4,9,15,6,17,1,16,5,26,12,2,23,22,438,612,402,763,479,386,231,0]),([w15,w64,w74,w98,w115,w136],[1,9,13,10,75,5,40,27,8,12,22,29,11,612,469,210,234,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x9_ok : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
noncomputable def stop_G8x10 : List StP := [([w50,w64,w74,w99,w115,w129,w136],[9,15,4,10,7,8,22,1,6,18,28,2,438,541,570,216,205,0]),([w63,w64,w69,w74,w99,w115,w129,w136],[6,21,43,17,8,10,28,34,7,1,24,589,318,220,543,575,0]),([w41,w52,w64,w74,w99,w115,w129,w136],[3,6,7,33,9,24,1,15,5,17,23,79,26,38,54,21,8,37,14,284,622,591,623,212,217,592,448,620]),([w43,w64,w74,w99,w115,w128,w129],[4,9,3,14,8,24,27,23,53,6,10,38,21,210,466,526,687,331,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x10_ok : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := rfl
noncomputable def stop_G8x11 : List StP := [([w33,w74,w82,w99,w115,w129,w136],[3,8,9,14,29,10,2,6,4,32,18,122,210,212,502,503,496,0]),([w64,w74,w82,w99,w115,w129,w136],[23,26,27,7,8,54,2,10,32,122,210,212,502,503,496,0]),([w64,w74,0xeeeecccceeeecccc,w99,w115,w129,w136],[23,26,38,8,14,2,21,60,16,5,210,212,529,530,266]),([w41,w63,w64,w74,w99,w115,w129,w136],[6,43,8,17,183,10,1,54,3,21,24,7,37,5,260,594,448,590,0]),([w63,w64,w74,w99,w115,w128,w129],[17,10,43,29,7,38,2,6,8,1,76,11,21,331,526,613,543,466,0]),([w52,w64,w69,w74,w99,w115,w129,w136],[6,34,21,53,1,33,15,9,71,17,23,79,26,28,8,24,14,346,618,542,571,619,212,217,576,220,620,0]),([w64,w74,w99,w128,w129,w133,w136],[17,1,15,4,2,6,24,7,16,21,111,112,134,491,465,775,777,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x11_ok : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := rfl
noncomputable def stop_G8x12 : List StP := [([w74,w96,w98,w115,w129,w136],[3,6,7,4,1,18,10,2,5,11,20,14,16,9,30,13,210,320,322,266,213,0]),([w64,w74,w96,w98,w115,w129,w136],[3,6,8,10,5,2,11,14,16,27,23,22,60,13,210,225,320,322,266,231,479,438,213,0]),([w33,w74,w98,w115,w129,w136],[3,6,4,8,10,1,14,9,12,2,11,18,13,210,233,495,496,204,0]),([w33,w64,w74,w98,w115,w129,w136],[23,8,10,6,14,9,22,12,2,27,13,11,233,210,495,496,479,515,483,204,234,0]),([w63,w64,w74,w98,w115,w129,w136],[9,43,12,1,2,10,22,8,17,6,11,7,13,612,231,543,260,479,520,0]),([w52,w64,w74,w98,w115,w129,w136],[27,23,26,22,16,1,12,2,8,7,53,13,233,438,612,284,225,617,0]),([w43,w64,w74,w98,w115,w129,w136],[4,9,15,1,6,10,5,27,23,22,12,2,13,438,612,210,386,231,479,515,671,0]),([w46,w64,w74,w98,w115,w129,w136],[12,2,11,17,4,14,23,26,5,8,1,44,10,46,479,712,624,683,684,231,293,348,569,531,438,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x12_ok : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := rfl
noncomputable def stop_G8x13 : List StP := [([w74,w96,w99,w115,w128,w129,w136],[6,1,3,18,40,21,24,7,10,9,16,2,19,246,210,411,409,247,217,212,0]),([w64,w74,w96,w99,w115,w128,w129,w136],[6,24,3,10,16,21,15,38,2,281,246,210,465,217,212,491,0]),([w33,w74,w99,w115,w128,w129,w136],[1,15,29,40,102,18,4,10,465,210,497,396,0]),([w34,w74,w99,w115,w129,w136],[3,7,27,4,1,14,6,24,15,8,5,501,634,205,216,635])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x13_ok : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := rfl
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BN (BL stop_G8x2) (BN (BL stop_G8x3) (BL stop_G8x4)))) (BL stop_G8x5)) (BN (BN (BL stop_G8x6) (BL stop_G8x7)) (BL stop_G8x8))) (BN (BN (BL stop_G8x9) (BN (BL stop_G8x10) (BL stop_G8x11))) (BN (BL stop_G8x12) (BL stop_G8x13))))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x0_ok) (LL stop_B stop_W stop_I7 stop_G8x1_ok)) (LN (LL stop_B stop_W stop_I7 stop_G8x2_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x3_ok) (LL stop_B stop_W stop_I7 stop_G8x4_ok)))) (LL stop_B stop_W stop_I7 stop_G8x5_ok)) (LN (LN (LL stop_B stop_W stop_I7 stop_G8x6_ok) (LL stop_B stop_W stop_I7 stop_G8x7_ok)) (LL stop_B stop_W stop_I7 stop_G8x8_ok))) (LN (LN (LL stop_B stop_W stop_I7 stop_G8x9_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x10_ok) (LL stop_B stop_W stop_I7 stop_G8x11_ok))) (LN (LL stop_B stop_W stop_I7 stop_G8x12_ok) (LL stop_B stop_W stop_I7 stop_G8x13_ok))))
noncomputable def stop_G9x0 : List StP := [([w52,w64,w74,w99,w115,w129,w136],[27,26,23,38,1,21,7,8,16,2,53,5,212,526,617,542,205,0]),([w43,w64,w74,w99,w115,w129,w136],[1,6,24,28,9,4,3,10,27,8,54,23,53,5,19,526,671,210,465,216,438,0]),([w15,w64,w74,w99,w115,w129,w136],[1,9,6,24,75,10,27,122,40,29,8,526,705,207,209,210,216,218,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
noncomputable def stop_G9x1 : List StP := [([w63,w64,w74,w99,w115,w129,w136],[9,43,28,24,10,17,8,1,2,54,6,7,11,5,526,216,520,543,205,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x1_ok : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
noncomputable def stop_G9x2 : List StP := [([w54,w64,w74,w99,w115,w129,w136],[23,26,38,53,9,1,4,29,5,27,18,10,14,210,212,206,204,207,208]),([w74,w96,w99,w115,w129,w136],[16,2,15,21,5,7,18,1,8,4,6,30,11,14,9,213,246,210,204,0]),([w64,w74,w96,w99,w115,w129,w136],[6,3,24,8,14,27,2,21,23,38,11,16,60,15,18,26,5,213,246,210,216,217,207,0]),([w33,w74,w99,w115,w129,w136],[6,3,24,8,28,14,9,1,2,4,29,15,18,10,5,204,497,210,212,213,0]),([w33,w64,w74,w99,w115,w129,w136],[10,28,23,8,14,24,9,29,6,27,81,5,212,204,210,493,218,213,207,208,0]),([w45,w64,w74,w99,w115,w129,w136],[3,6,8,38,4,5,1,27,14,23,15,26,81,21,210,519,522,216,213,217,207,0]),([w64,w74,w99,w115,w120,w129,w136],[9,24,8,32,27,7,33,5,29,10,38,21,3,515,526,524,216,217,205,0]),([w8,w64,w74,w99,w115,w129,w136],[9,24,7,17,28,10,6,23,1,8,5,515,526,528,216,205,0]),([w61,w64,w74,w99,w115,w129,w136],[60,26,132,24,7,4,17,5,75,8,2,10,38,21,212,531,209,515,532,205,0]),([w49,w64,w74,w99,w115,w129,w136],[9,3,7,4,8,17,26,2,22,10,15,54,38,6,24,62,28,537,209,309,217,515,550,210,544,216,0]),([w64,w74,w99,w115,w124,w129,w136],[9,4,7,24,28,27,8,10,6,5,2,515,526,628,205,218,216,0]),([w10,w64,w74,w99,w115,w129,w136],[6,24,1,8,9,5,14,27,4,33,3,26,2,38,21,210,526,632,216,207,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x2_ok : K true stop_T stop_t 8 stop_D8 stop_G9x2 = true := rfl
noncomputable def stop_G9x3 : List StP := [([w64,0xcccccccc00000000,w74,w99,w115,w129,w136],[6,24,1,9,15,23,5,27,4,26,38,11,7,33,8,21,210,526,668,216,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x3_ok : K true stop_T stop_t 8 stop_D8 stop_G9x3 = true := rfl
noncomputable def stop_G9x4 : List StP := [([w64,w69,w74,w99,w115,w129,w136],[6,8,34,4,14,1,9,23,17,21,28,10,24,205,209,596,571,577,515,216,0]),([w41,w64,w74,w99,w115,w129,w136],[3,4,6,7,1,9,17,5,38,10,14,23,8,21,37,210,664,591,515,593,216,0]),([w64,w74,w98,w115,w129,w136],[9,1,3,8,4,14,6,10,17,5,2,23,12,11,22,13,209,484,210,483,515,523,0]),([w64,w74,w99,w115,w128,w129,w136],[9,1,6,24,3,29,40,27,4,10,38,7,21,23,19,526,765,210,465,212,209,491,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x4_ok : K true stop_T stop_t 8 stop_D8 stop_G9x4 = true := rfl
noncomputable def stop_D9 : BTree StP := (BN (BN (BN (BN (BL stop_G9x0) (BN (BL stop_G9x1) (BN (BL stop_G9x2) (BL stop_G9x3)))) (BL [])) (BL [])) (BL stop_G9x4))
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LN (LN (LN (LL stop_B stop_W stop_I8 stop_G9x0_ok) (LN (LL stop_B stop_W stop_I8 stop_G9x1_ok) (LN (LL stop_B stop_W stop_I8 stop_G9x2_ok) (LL stop_B stop_W stop_I8 stop_G9x3_ok)))) levelEmpty) levelEmpty) (LL stop_B stop_W stop_I8 stop_G9x4_ok))
noncomputable def stop_G10x0 : List StP := [([w64,w74,w99,w115,w129,w136],[9,4,3,8,5,14,1,17,21,6,2,23,38,10,15,523,526,209,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G10x0_ok : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
noncomputable def stop_D10 : BTree StP := (BL stop_G10x0)
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_G10x0_ok)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (2170433900705270784 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0x1e1eee221c00cc00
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
    let r0 : Row := ⟨33, by decide⟩
    let r1 : Row := ⟨35, by decide⟩
    let r2 : Row := ⟨43, by decide⟩
    let r3 : Row := ⟨63, by decide⟩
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

def witness : Circuit := ⟨[⟨.and, [0,5]⟩,⟨.not, [1]⟩,⟨.and, [6,7]⟩,⟨.and, [4,5]⟩,⟨.or, [3,9]⟩,⟨.or, [0,1]⟩,⟨.and, [2,4]⟩,⟨.or, [1,12]⟩,⟨.and, [13,10]⟩,⟨.or, [8,14]⟩,⟨.and, [11,12]⟩,⟨.not, [16]⟩,⟨.and, [17,15]⟩], 18⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 13 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_128665__k13

theorem PEqualNP.Outside.V_meta_128665__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2170433900705270784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2170433900705270784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128665__k13.LB.upper, PEqualNP.Outside.V_meta_128665__k13.LB.lower⟩
