import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127578__k13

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
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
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
    let v := Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61) (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63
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
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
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
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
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
      (Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61)
        (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63)) 63) fun acc' =>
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
    (hr1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨127, by omega⟩ T = false)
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
  have hrw1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨127, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨127, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨127, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨127, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨127, by omega⟩ h = true := by
      cases hb : bit ⟨127, by omega⟩ h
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
    · have hle_r : wiresLe r ⟨127, by omega⟩ (w1 ++ [neg h]) :=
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
    have := congrArg (bit ⟨127, by omega⟩) h_eq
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
def w0:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w1:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w2:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w3:=0xffff0000ffff0000ffff0000ffff0000
def w4:=0xcccccccccccccccccccccccccccccccc
def w5:=0xffffffff00000000ffffffff00000000
def w6:=0xffffff00ffffff00ffffff00ffffff00
def w7:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w8:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w9:=0xffccffccffccffccffccffccffccffcc
def w10:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w11:=0xff000000ff000000ff000000ff0000
def w12:=0x54545454545454545454545454545454
def w13:=0xffffffffffffff00ffffffffffffff00
def w14:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w15:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w16:=0xfcfc0000fcfc0000fcfc0000fcfc
def w17:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w18:=0xffffffffaaaaaa00ffffffffaaaaaa00
def w19:=0x55555050555550505555505055555050
def w20:=0xffffccccffffccccffffccccffffcccc
def w21:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w22:=0xfffffcfcfffffcfcfffffcfcfffffcfc
def w23:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w24:=0xffffffccffffffccffffffccffffffcc
def w25:=0xffffff0000000000ffffff00
def w26:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w27:=0xff00fffcff00fffcff00fffcff00fffc
def w28:=0x33333333333333003333333333333300
def w29:=0xfafafafafafafafafafafafafafafafa
def w30:=0xffffffffffff0000ffffffffffff0000
def w31:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w32:=0x33333333333300003333333333330000
def w33:=0xff00f000ff00f000ff00f000ff00f0
def w34:=0x3030000030300000303000003030000
def w35:=0xffcc0000ffcc0000ffcc0000ffcc
def w36:=0x33333300333333003333330033333300
def w37:=0x55545554555455545554555455545554
def w38:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w39:=0xffffffffccccccccffffffffcccccccc
def w40:=0x33330000333300003333000033330000
def w41:=0x33333333000000003333333300000000
def w42:=0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w43:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w44:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w45:=0xaa000000aa000000aa000000aa
def w46:=0x33333333222222003333333322222200
def w47:=0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0
def w48:=0xf3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0
def w49:=0xfffc0000fffc0000fffc0000fffc
def w50:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w51:=0xfffcf0f0fffcf0f0fffcf0f0fffcf0f0
def w52:=0xfffffff0fffffff0fffffff0fffffff0
def w53:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w54:=0xaaaaaaaaaaaaaa00aaaaaaaaaaaaaa00
def w55:=0xcccccccccccc0000cccccccccccc0000
def w56:=0xff00ff00ff00ffaaff00ff00ff00ffaa
def w57:=0xffff00fcffff00fcffff00fcffff00fc
def w58:=0xaaaa000000000000aaaa
def w59:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w60:=0x22222222222222222222222222222222
def w61:=0xaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8
def w62:=0xffffffffff00ff00ffffffffff00ff00
def w63:=0xff00cc00ff00cc00ff00cc00ff00cc
def w64:=0xff00ff00aa000000ff00ff00aa0000
def w65:=0xff00ff00ff000000ff00ff00ff0000
def w66:=0xf0f00000f0f00000f0f00000f0f0000
def w67:=0x33333030333330303333303033333030
def w68:=0xcccccccc88888800cccccccc88888800
def w69:=0xcccccccccccccc00cccccccccccccc00
def w70:=0xff030000ff030000ff030000ff030000
def w71:=0xff33ff33ff33ff00ff33ff33ff33ff00
def w72:=0xaaaaaaaa00000000aaaaaaaa
def w73:=0xaa00aa00aa00aaaaaa00aa00aa00aaaa
def w74:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w75:=0xfffffffcfffffffcfffffffcfffffffc
def w76:=0xaa00000000000000aa
def w77:=0xaaaa0000aaaa0000aaaa0000aaaa
def w78:=0x330000003300000033000000330000
def w79:=0x50555050505550505055505050555050
def w80:=0x57575050575750505757505057575050
def w81:=0xeeeeeecceeeeeecceeeeeecceeeeeecc
def w82:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w83:=0xfffc0000fffc0000fffc0000fffc0000
def w84:=0x55445544554455445544554455445544
def w85:=0xccccccccffffff00ccccccccffffff00
def w86:=0xccccccccffffffccccccccccffffffcc
def w87:=0xffffff0000000000ffffff0000000000
def w88:=0xffffff33ffffff00ffffff33ffffff00
def w89:=0xffffffff00000000ffffffff00
def w90:=0xfc000000fc000000fc000000fc0000
def w91:=0xff00fc00ff00fc00ff00fc00ff00fc
def w92:=0xf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c
def w93:=0x44444444444444444444444444444444
def w94:=0x50545054505450545054505450545054
def w95:=0x555555ff00000000555555ff00000000
def w96:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w97:=0xff000300ff000300ff000300ff000300
def w98:=0xffff0f0cffff0f0cffff0f0cffff0f0c
def w99:=0xfc000000fc000000fc000000fc
def w100:=0xff00000000000000ff00000000
def w101:=0xf0fc0000f0fc0000f0fc0000f0fc
def w102:=0xffff000000000000ffff00000000
def w103:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w104:=0x88888888aaaaaaaa88888888aaaaaaaa
def w105:=0xaaaaaaaa00000000aaaaaaaa00000000
def w106:=0xccffccccccffccccccffccccccffcccc
def w107:=0xf0f3f0f0f0f3f0f0f0f3f0f0f0f3f0f0
def w108:=0xff33ff00ff33ff00ff33ff00ff33ff00
def w109:=0xff33ff33ff00ff00ff33ff33ff00ff00
def w110:=0xffeeffeeffeeffeeffeeffeeffeeffee
def w111:=0xff00aa00ff00aa00ff00aa00ff00aa
def w112:=0x303fcfc0303fcfc0303fcfc0303fcfc
def w113:=0x30303030303030303030303030303030
def w114:=0x54545c5c54545c5c54545c5c54545c5c
def w115:=0x55545050555450505554505055545050
def w116:=0x55550000555500005555000055550000
def w117:=0x55555454555554545555545455555454
def w118:=0x88888888888888888888888888888888
def w119:=0xaa22aa22aa22aa22aa22aa22aa22aa22
def w120:=0xaaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8
def w121:=0xababa0a0ababa0a0ababa0a0ababa0a0
def w122:=0xababa8a8ababa8a8ababa8a8ababa8a8
def w123:=0xcccccc00ffffff00cccccc00ffffff00
def w124:=0xcccccccccccceeeecccccccccccceeee
def w125:=0xf0fc0000f0fc0000f0fc0000f0fc0000
def w126:=0xfc00fcfcfc00fcfcfc00fcfcfc00fcfc
def w127:=0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w128:=0xfcfffcfcfcfffcfcfcfffcfcfcfffcfc
def w129:=0xff00ffffff00ff00ff00ffffff00ff00
def w130:=0xff550000ff550000ff550000ff550000
def w131:=0xfffff0fcfffff0fcfffff0fcfffff0fc
def w132:=0xffffffaaffffff00ffffffaaffffff00
def w133:=0x222222220000000022222222
def w134:=0x333333000000000033333300
def w135:=0xaaaaaa0000000000aaaaaa00
def w136:=0xffffffcc00000000ffffffcc
def w137:=0x2222000022220000222200002222
def w138:=0xffee0000ffee0000ffee0000ffee
def w139:=0x30000000300000003000000030000
def w140:=0x330030003300300033003000330030
def w141:=0xff00ff0000000000ff00ff00000000
def w142:=0xff00ff00cc00cc00ff00ff00cc00cc
def w143:=0xf000f0c0f000f0c0f000f0c0f000f0c
def w144:=0x33003300330033003300330033003300
def w145:=0x55555500ffffff0055555500ffffff00
def w146:=0x55555550555555505555555055555550
def w147:=0x57575454575754545757545457575454
def w148:=0xa0a8a0a8a0a8a0a8a0a8a0a8a0a8a0a8
def w149:=0xa0aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0
def w150:=0xa8a8aaaaa8a8aaaaa8a8aaaaa8a8aaaa
def w151:=0xaaa8a0a0aaa8a0a0aaa8a0a0aaa8a0a0
def w152:=0xaaa8afacaaa8afacaaa8afacaaa8afac
def w153:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w154:=0xaaaaaa00aaaaaaaaaaaaaa00aaaaaaaa
def w155:=0xaaaaaa88aaaaaa88aaaaaa88aaaaaa88
def w156:=0xaaaaaaaa000000aaaaaaaaaa000000aa
def w157:=0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000
def w158:=0xaaffaaaaaaffaaaaaaffaaaaaaffaaaa
def w159:=0xababaaaaababaaaaababaaaaababaaaa
def w160:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w161:=0xcccccccccccccceeccccccccccccccee
def w162:=0xcccccceecccccceecccccceeccccccee
def w163:=0xcfcfcccccfcfcccccfcfcccccfcfcccc
def w164:=0xf0f0f000f0f0f0f0f0f0f000f0f0f0f0
def w165:=0xf0f0fffcf0f0fffcf0f0fffcf0f0fffc
def w166:=0xf300f300f300f300f300f300f300f300
def w167:=0xf3f3f3f0f3f3f3f0f3f3f3f0f3f3f3f0
def w168:=0xff03ff00ff03ff00ff03ff00ff03ff00
def w169:=0xff22ff22ff22ff22ff22ff22ff22ff22
def w170:=0xff33ff30ff33ff30ff33ff30ff33ff30
def w171:=0xff33ff33ff22ff00ff33ff33ff22ff00
def w172:=0xff545754ff545754ff545754ff545754
def w173:=0xff55ff00ff55ff00ff55ff00ff55ff00
def w174:=0xffcfffccffcfffccffcfffccffcfffcc
def w175:=0xfffcfcfcfffcfcfcfffcfcfcfffcfcfc
def w176:=0xfffcff00fffcff00fffcff00fffcff00
def w177:=0xffff3333ffff0000ffff3333ffff0000
def w178:=0xffff5544ffff5544ffff5544ffff5544
def w179:=0xffffaaaaffff0000ffffaaaaffff0000
def w180:=0xffffffff000000aaffffffff000000aa
def w181:=0xffffffffffffccccffffffffffffcccc
def w182:=0xffffffffffffffccffffffffffffffcc
def w183:=0xaa00aa0000000000aa00aa
def w184:=0xcccccccc00000000cccccccc
def w185:=0x22000000220000002200000022
def w186:=0xcccc0000cccc0000cccc0000cccc
def w187:=0xffff0000cccc0000ffff0000cccc
def w188:=0xffff0000ff000000ffff0000ff00
def w189:=0xf0000000f0000000f0000000f0000
def w190:=0x220022002200220022002200220022
def w191:=0x330022003300220033002200330022
def w192:=0x33ffcc0033ffcc0033ffcc0033ffcc
def w193:=0xaaffee00aaffee00aaffee00aaffee
def w194:=0xf000f000f000f000f000f000f000f0
def w195:=0xf3000000f3000000f3000000f30000
def w196:=0xf300f000f300f000f300f000f300f0
def w197:=0xfc00f000fc00f000fc00f000fc00f0
def w198:=0xff000c00ff000c00ff000c00ff000c
def w199:=0xff00ff00ee00cc00ff00ff00ee00cc
def w200:=0x3030300030303000303030003030300
def w201:=0x303f0f00303f0f00303f0f00303f0f0
def w202:=0xf000f000f000f000f000f000f000f00
def w203:=0xf0300000f0300000f0300000f030000
def w204:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w205:=0x22222200222222002222220022222200
def w206:=0x30333030303330303033303030333030
def w207:=0x33333330333333303333333033333330
def w208:=0x33333333330033003333333333003300
def w209:=0x33ff33cc33ff33cc33ff33cc33ff33cc
def w210:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w211:=0x50505050505050505050505050505050
def w212:=0x50575050505750505057505050575050
def w213:=0x54545050545450505454505054545050
def w214:=0x55545f5c55545f5c55545f5c55545f5c
def w215:=0x5555aaaa5555aaaa5555aaaa5555aaaa
def w216:=0x55575050555750505557505055575050
def w217:=0x55ff554455ff554455ff554455ff5544
def w218:=0x5c545c5c5c545c5c5c545c5c5c545c5c
def w219:=0x5f5750505f5750505f5750505f575050
def w220:=0x70707070707070707070707070707070
def w221:=0x88888888888888aa88888888888888aa
def w222:=0x888888aa888888aa888888aa888888aa
def w223:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w224:=0xa8a8acaca8a8acaca8a8acaca8a8acac
def w225:=0xaa00aa00aaaaaaaaaa00aa00aaaaaaaa
def w226:=0xaaaa2222aaaa2222aaaa2222aaaa2222
def w227:=0xaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0
def w228:=0xaaaaaaaa22222222aaaaaaaa22222222
def w229:=0xaaaaaaaa88888888aaaaaaaa88888888
def w230:=0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00
def w231:=0xafaaafaeafaaafaeafaaafaeafaaafae
def w232:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w233:=0xcccccccc00000000cccccccc00000000
def w234:=0xcccccccccccc4444cccccccccccc4444
def w235:=0xccccffffccccccccccccffffcccccccc
def w236:=0xccffccfcccffccfcccffccfcccffccfc
def w237:=0xccffccffccccccccccffccffcccccccc
def w238:=0xcececececececececececececececece
def w239:=0xcfcfcfcccfcfcfcccfcfcfcccfcfcfcc
def w240:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w241:=0xeeeecccceeeecccceeeecccceeeecccc
def w242:=0xeeeeeeeecccccccceeeeeeeecccccccc
def w243:=0xf0f30000f0f30000f0f30000f0f30000
def w244:=0xf0fff0fcf0fff0fcf0fff0fcf0fff0fc
def w245:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w246:=0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0
def w247:=0xfcfcfc00fcfcfc00fcfcfc00fcfcfc00
def w248:=0xff00ffccff00ffccff00ffccff00ffcc
def w249:=0xff0fff00ff0fff00ff0fff00ff0fff00
def w250:=0xff0fff0cff0fff0cff0fff0cff0fff0c
def w251:=0xff33ff33aa22aa00ff33ff33aa22aa00
def w252:=0xffaaffaaff00ff00ffaaffaaff00ff00
def w253:=0xffaaffaaffaaff00ffaaffaaffaaff00
def w254:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w255:=0xffccfffcffccfffcffccfffcffccfffc
def w256:=0xffddffccffddffccffddffccffddffcc
def w257:=0xfff3f0f0fff3f0f0fff3f0f0fff3f0f0
def w258:=0xfff3fff0fff3fff0fff3fff0fff3fff0
def w259:=0xffff00aaffff00aaffff00aaffff00aa
def w260:=0xffff00ffffff0000ffff00ffffff0000
def w261:=0xffff2222ffff2222ffff2222ffff2222
def w262:=0xffffaaaaffffaa00ffffaaaaffffaa00
def w263:=0xffffccccffff0000ffffccccffff0000
def w264:=0xffffff0cffffff0cffffff0cffffff0c
def w265:=0xffffffaaffffffaaffffffaaffffffaa
def w266:=0xffffffff0000ccccffffffff0000cccc
def w267:=0xffffffff00cc00ccffffffff00cc00cc
def w268:=0xffffffff22222200ffffffff22222200
def w269:=0xffffffff22222222ffffffff22222222
def w270:=0xffffffff33333300ffffffff33333300
def w271:=0xffffffff88888888ffffffff88888888
def w272:=0xffffffffeeeeeeccffffffffeeeeeecc
def w273:=0xffffffffffccffccffffffffffccffcc
def s1_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,7,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (1,0)) (RL (3,6))) (RN (RL (5,6)) (RL (3,7)))) (RN (RN (RL (2,0)) (RL (5,7))) (RL (4,0)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0:=[([w238,w0],[1,3]),([w4,w245],[1,3,2])]
noncomputable def s1_D1:=(BL s1_G1x0)
theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0:=[([w103,w4,w0],[2,3,1,5,0]),([w4,w0,w29],[2,3,4]),([w4,w50,w0],[4,5,2]),([w60,w4,w0],[4,5,3,1,0])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0:=[([w2,w4,w0],[1,2,6,4,7,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0x6060606060606060606060606060606
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,7,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (1,4))) (RN (RL (2,6)) (RL (1,3)))) (RN (RN (RL (2,3)) (RL (1,5))) (RL (2,0)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w103,w53],[1,2]),([w29,w7],[1,2])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w103,w4,w0],[4,1,2,5,3,0]),([w4,w0,w29],[4,5,2,1,3,0]),([w2,w0,w7],[1,2,3,6,0]),([w53,w2,w0],[1,2,3,5,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w2,w4,w0],[1,4,3,6,2,7,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0xacacacacacacacacacacacacacacacac
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,6,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (2,1)) (RL (5,1))) (RL (3,6))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (5,4)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0:=[([w2,w4,w0],[2,4,5,1,3,6])]
noncomputable def s3_D2:=(BL s3_G2x0)
theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 63 (rfl)
def s4_T : Nat := 0xbb80bb80bb80bb80bb80bb80bb80bb8
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x55555555555555555555555555555555,4,[2,3,1]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,3,1]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[0,2,1])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s4_B s1_B s1_L rfl,mkSlice (w:=0) s4_B s2_B s2_L rfl,mkSlice (w:=0) s4_B s3_B s3_L rfl,mkSlice (w:=0) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (1,[])) (RL (0,[(2,0,2),(1,3,1)]))) (RL (0,[(1,0,1)]))) (RN (RL (3,[])) (RL (0,[(2,0,1)])))) (RN (RN (RN (RL (2,[])) (RL (0,[(2,0,2)]))) (RL (0,[(2,0,1),(1,3,2)]))) (RN (RL (0,[])) (RL (0,[(1,0,2)])))))
def s4_t : Tabs := (10,13,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RL (3,2)) (RL (7,15))) (RN (RL (4,6)) (RL (11,10)))) (RN (RN (RL (4,0)) (RL (7,6))) (RL (4,12)))) (RN (RN (RN (RL (11,15)) (RL (3,1))) (RL (7,13))) (RN (RN (RL (8,0)) (RL (4,2))) (RL (8,10))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D2 : BTree StP := BL []
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := levelEmpty
noncomputable def s4_G3x0:=[([w2,w4,w0,w82],[1,3,2,5,6,19,14,15]),([w2,w4,w43,w1],[1,4,12,2,6,22,16,14])]
noncomputable def s4_D3:=(BL s4_G3x0)
theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
noncomputable def s4_G4x0:=[([w2,w4,w0,w1,w38],[1,10,5,11,9,7,2,15,16]),([w53,w2,w4,w0,w1],[4,1,3,5,20,2,6,7,15,14,16,0]),([w2,w4,w0,w7,w1],[1,4,7,5,11,18,15,6,3,14]),([w2,w4,w0,w1,w9],[1,3,2,8,13,16,4,21,14]),([w23,w2,w4,w0,w1],[3,1,2,8,4,9,23,16,14,15,0])]
noncomputable def s4_D4:=(BL s4_G4x0)
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LL s4_B s4_W s4_I3 s4_C4x0)
noncomputable def s4_G5x0:=[([w2,w4,w0,w1],[14,10,2,9,3,4,1,5,8,15,17,16,0])]
noncomputable def s4_D5:=(BL s4_G5x0)
theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_C5x0)
theorem s4_L : LowN true s4_R s4_T 6 := lowSearchT s4_B s4_I5 5 (rfl)
def s5_T : Nat := 0xbcbcbcbcbcbcbcbcbcbcbcbcbcbcbcbc
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,10,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RN (RL (2,1)) (RL (2,0))) (RL (5,6))) (RN (RL (3,6)) (RL (5,1)))) (RN (RN (RN (RL (4,1)) (RL (7,6))) (RL (2,6))) (RN (RL (3,1)) (RL (4,6))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D0 : BTree StP := BL []
theorem s5_I0 : LevelNT true s5_T 0 s5_D0 := levelEmpty
noncomputable def s5_G1x0:=[([w220,w4],[1,3,2]),([w210,w0],[1,3,2])]
noncomputable def s5_D1:=(BL s5_G1x0)
theorem s5_C1x0 : K true s5_T s5_t 0 s5_D0 s5_G1x0 = true := rfl
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := (LL s5_B s5_W s5_I0 s5_C1x0)
noncomputable def s5_G2x0:=[([w223,w4,w0],[1,5,7,3,2,0]),([w211,w4,w0],[1,8,2]),([w118,w4,w0],[2,4,3,5,1,0]),([w93,w4,w0],[2,6,1])]
noncomputable def s5_D2:=(BL s5_G2x0)
set_option maxHeartbeats 0 in theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
noncomputable def s5_G3x0:=[([w2,w4,w0],[9,10,6,7,4,8,0])]
noncomputable def s5_D3:=(BL s5_G3x0)
theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
theorem s5_L : LowN true s5_R s5_T 4 := lowSearchT s5_B s5_I3 63 (rfl)
def s6_T : Nat := 0xaabcaabcaabcaabcaabcaabcaabcaabc
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,1,9)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3]),(0x33333333333333333333333333333333,3,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s6_B s2_B s2_L rfl,mkSlice (w:=0) s6_B s3_B s3_L rfl,mkSlice (w:=0) s6_B s3_B s3_L rfl,mkSlice (w:=0) s6_B s5_B s5_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (2,[]))) (RN (RL (0,[])) (RL (3,[]))))
def s6_t : Tabs := (4,9,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RN (RL (9,8)) (RL (9,1))) (RL (2,10))) (RN (RL (7,6)) (RL (4,0)))) (RN (RN (RL (2,0)) (RL (4,12))) (RN (RL (2,6)) (RL (4,6))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D3 : BTree StP := BL []
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := levelEmpty
noncomputable def s6_G4x0:=[([w2,w4,w0,w7,w1],[3,1,5,6,9,10,4,2])]
noncomputable def s6_D4:=(BL s6_G4x0)
theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_C4x0)
noncomputable def s6_G5x0:=[([w2,w4,w0,w1],[1,3,2,7,5,13,11,6,8,4,10,12,0])]
noncomputable def s6_D5:=(BL s6_G5x0)
theorem s6_C5x0 : K true s6_T s6_t 4 s6_D4 s6_G5x0 = true := rfl
theorem s6_I5 : LevelNT true s6_T 5 s6_D5 := (LL s6_B s6_W s6_I4 s6_C5x0)
theorem s6_L : LowN true s6_R s6_T 6 := lowSearchT s6_B s6_I5 5 (rfl)
def s7_T : Nat := 0x1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  intro s hs; cases hs
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s7_t : Tabs := (0,9,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (3,5))) (RN (RL (4,5)) (RL (4,6)))) (RN (RN (RL (4,0)) (RL (3,6))) (RN (RL (2,0)) (RL (1,5))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D0 : BTree StP := BL []
theorem s7_I0 : LevelNT true s7_T 0 s7_D0 := levelEmpty
noncomputable def s7_G1x0:=[([w50,w0],[1,3])]
noncomputable def s7_D1:=(BL s7_G1x0)
theorem s7_C1x0 : K true s7_T s7_t 0 s7_D0 s7_G1x0 = true := rfl
theorem s7_I1 : LevelNT true s7_T 1 s7_D1 := (LL s7_B s7_W s7_I0 s7_C1x0)
noncomputable def s7_G2x0:=[([w50,w0],[1,3,2,5]),([w4,w50,w0],[2,6,4]),([w2,w50,w0],[2,5,1]),([w60,w4,w0],[6,2,1,3,0]),([w93,w2,w0],[4,7,1,3,0])]
noncomputable def s7_D2:=(BL s7_G2x0)
set_option maxHeartbeats 0 in theorem s7_C2x0 : K true s7_T s7_t 1 s7_D1 s7_G2x0 = true := rfl
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := (LL s7_B s7_W s7_I1 s7_C2x0)
noncomputable def s7_G3x0:=[([w2,w4,w0],[1,4,2,3,7,8,9,0])]
noncomputable def s7_D3:=(BL s7_G3x0)
theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_C3x0)
theorem s7_L : LowN true s7_R s7_T 4 := lowSearchT s7_B s7_I3 63 (rfl)
def s8_T : Nat := 0xbfc0bfc0bfc0bfc0bfc0bfc0bfc0bfc
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x55555555555555555555555555555555,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s8_B s1_B s1_L rfl,mkSlice (w:=0) s8_B s7_B s7_L rfl,mkSlice (w:=0) s8_B s5_B s5_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (0,[(2,0,2),(1,3,1)]))) (RL (2,[]))) (RN (RN (RL (0,[])) (RL (0,[(2,0,2)]))) (RL (0,[(1,0,2)]))))
def s8_t : Tabs := (6,13,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RN (RL (11,10)) (RL (2,1))) (RN (RL (8,10)) (RL (7,15)))) (RN (RN (RL (11,15)) (RL (9,1))) (RL (4,0)))) (RN (RN (RN (RL (3,1)) (RL (6,12))) (RL (2,10))) (RN (RN (RL (8,0)) (RL (8,12))) (RL (11,1))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D2 : BTree StP := BL []
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := levelEmpty
noncomputable def s8_G3x0:=[([w2,w4,w43,w1],[5,1,4,3,2,8,18,14,16])]
noncomputable def s8_D3:=(BL s8_G3x0)
theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
noncomputable def s8_G4x0:=[([w2,w4,w0,w1,w9],[1,7,3,5,6,17,10,2,4,14]),([w144,w2,w4,w0,w1],[12,1,3,6,2,13,5,4,9,8,14,15]),([w2,w160,w4,w0,w1],[1,3,7,2,4,9,11,5,6,10,14,15]),([w23,w2,w4,w0,w1],[7,1,3,5,4,2,6,19,8,14,16,0])]
noncomputable def s8_D4:=(BL s8_G4x0)
set_option maxHeartbeats 0 in theorem s8_C4x0 : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := rfl
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LL s8_B s8_W s8_I3 s8_C4x0)
noncomputable def s8_G5x0:=[([w2,w4,w0,w1],[14,2,3,7,16,5,1,4,6,15,0])]
noncomputable def s8_D5:=(BL s8_G5x0)
theorem s8_C5x0 : K true s8_T s8_t 4 s8_D4 s8_G5x0 = true := rfl
theorem s8_I5 : LevelNT true s8_T 5 s8_D5 := (LL s8_B s8_W s8_I4 s8_C5x0)
theorem s8_L : LowN true s8_R s8_T 6 := lowSearchT s8_B s8_I5 5 (rfl)
def s9_T : Nat := 0xffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s1_B s1_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s9_t : Tabs := (1,0,s9_C.map (mkCut true s9_Z),RE,RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D3 : BTree StP := BL []
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := levelEmpty
noncomputable def s9_G4x0:=[([w2,w4,w0,w1],[1])]
noncomputable def s9_D4:=(BL s9_G4x0)
theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LL s9_B s9_W s9_I3 s9_C4x0)
theorem s9_L : LowN true s9_R s9_T 5 := lowSearchT s9_B s9_I4 5 (rfl)
def s10_T : Nat := 0xaafcaafcaafcaafcaafcaafcaafcaafc
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x33333333333333333333333333333333,3,[0,2,3])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s10_B s3_B s3_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s10_t : Tabs := (1,0,s10_C.map (mkCut true s10_Z),RE,RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D2 : BTree StP := BL []
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := levelEmpty
noncomputable def s10_G3x0:=[([w2,w4,w0,w1],[1])]
noncomputable def s10_D3:=(BL s10_G3x0)
theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
theorem s10_L : LowN true s10_R s10_T 4 := lowSearchT s10_B s10_I3 5 (rfl)
def s11_T : Nat := 0x1e001e001e001e001e001e001e001e
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s11_B s2_B s2_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s11_t : Tabs := (1,0,s11_C.map (mkCut true s11_Z),RE,RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D3 : BTree StP := BL []
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := levelEmpty
noncomputable def s11_G4x0:=[([w2,w4,w0,w1],[1])]
noncomputable def s11_D4:=(BL s11_G4x0)
theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_C4x0)
theorem s11_L : LowN true s11_R s11_T 5 := lowSearchT s11_B s11_I4 5 (rfl)
def s12_T : Nat := 0xabafac00abafac00abafac00abafac
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,2,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[0,1,4,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,1,3,4]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,4,[1,3,4]),(0x22222222222222222222222222222222,4,[2,3,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1,2,3,4]),(0x550055005500550055005500550055,4,[1,4,2]),(0x5050505050505050505050505050505,4,[1,3,4]),(0xf000f000f000f000f000f000f000f,4,[0,1,4]),(0xffff0000ffff0000ffff0000ffff,4,[0,1,3,2]),(0x55555555555555555555555555555555,5,[1,3,4,2]),(0x11111111111111111111111111111111,4,[3,4,2]),(0x330033003300330033003300330033,3,[0,4,2]),(0xff000000ff000000ff000000ff,3,[0,1,2]),(0x3333000033330000333300003333,3,[0,3,2])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s12_B s4_B s4_L rfl,mkSlice (w:=0) s12_B s6_B s6_L rfl,mkSlice (w:=0) s12_B s8_B s8_L rfl,mkSlice (w:=1) s12_B s1_B s1_L rfl,mkSlice (w:=1) s12_B s1_B s1_L rfl,mkSlice (w:=1) s12_B s9_B s9_L rfl,mkSlice (w:=0) s12_B s2_B s2_L rfl,mkSlice (w:=0) s12_B s7_B s7_L rfl,mkSlice (w:=0) s12_B s5_B s5_L rfl,mkSlice (w:=0) s12_B s10_B s10_L rfl,mkSlice (w:=0) s12_B s11_B s11_L rfl,mkSlice (w:=0) s12_B s2_B s2_L rfl,mkSlice (w:=0) s12_B s3_B s3_L rfl,mkSlice (w:=0) s12_B s3_B s3_L rfl,mkSlice (w:=0) s12_B s3_B s3_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (8,[])) (RL (2,[(2,1,3),(1,4,2)]))) (RN (RL (7,[(1,0,1)])) (RL (5,[(1,0,1),(2,4,3)])))) (RN (RN (RL (5,[])) (RL (1,[(1,1,3),(1,2,3),(2,5,0)]))) (RN (RL (2,[(3,1,3)])) (RL (0,[(2,1,2),(1,4,3),(3,0,1)]))))) (RN (RN (RN (RL (6,[])) (RL (1,[(1,1,3),(2,4,0),(1,2,3)]))) (RN (RL (0,[(1,2,3)])) (RL (1,[(1,2,3),(0,0,4),(1,1,3)])))) (RN (RN (RL (2,[])) (RL (5,[(1,0,1),(2,4,3),(1,2,5)]))) (RN (RL (2,[(1,1,3)])) (RL (4,[(2,0,2)])))))) (RN (RN (RN (RN (RL (12,[])) (RL (2,[(2,1,3)]))) (RN (RL (0,[(1,1,3)])) (RL (1,[(1,1,3),(0,4,0),(1,2,3)])))) (RN (RN (RL (9,[])) (RL (5,[(1,0,1),(2,4,2)]))) (RN (RL (3,[(2,0,2)])) (RL (0,[(0,1,3)]))))) (RN (RN (RN (RL (3,[])) (RL (3,[(2,0,1)]))) (RN (RL (1,[(1,1,3),(3,0,4)])) (RL (0,[(3,0,1),(2,1,3),(1,5,2)])))) (RN (RN (RL (10,[])) (RL (9,[(1,1,2)]))) (RL (4,[(2,0,1)])))))) (RN (RN (RN (RN (RN (RL (14,[])) (RL (1,[(1,2,3),(2,4,0)]))) (RN (RL (1,[])) (RL (6,[(1,1,2)])))) (RN (RN (RL (11,[])) (RL (0,[(2,1,3)]))) (RN (RL (1,[(1,1,2)])) (RL (0,[(2,2,3)]))))) (RN (RN (RN (RL (4,[])) (RL (3,[(2,0,2),(1,3,1)]))) (RN (RL (0,[(2,1,3),(1,4,2)])) (RL (0,[(3,0,1),(2,1,3)])))) (RN (RN (RL (3,[(1,0,1)])) (RL (4,[(1,0,1)]))) (RN (RL (2,[(0,1,3)])) (RL (8,[(3,0,2)])))))) (RN (RN (RN (RN (RL (7,[])) (RL (2,[(2,1,3),(1,4,2),(3,0,1)]))) (RN (RL (3,[(1,0,2)])) (RL (1,[(1,1,3),(0,4,0),(1,2,3),(3,5,6)])))) (RN (RN (RL (0,[])) (RL (2,[(2,1,3),(3,0,1)]))) (RN (RL (0,[(1,1,2)])) (RL (4,[(2,0,2),(1,3,1)]))))) (RN (RN (RN (RL (13,[])) (RL (0,[(2,1,2)]))) (RN (RL (4,[(1,0,2)])) (RL (1,[(1,1,3),(1,2,3),(0,0,5),(2,4,6)])))) (RN (RN (RL (6,[(1,0,2)])) (RL (0,[(2,1,2),(1,4,3)]))) (RL (7,[(2,0,1)])))))))
def s12_t : Tabs := (62,62,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RN (RN (RL (19,18)) (RL (21,29))) (RN (RL (16,0)) (RL (21,1)))) (RN (RN (RL (19,25)) (RL (21,20))) (RN (RL (19,1)) (RL (16,1))))) (RN (RN (RN (RL (5,4)) (RL (9,25))) (RN (RL (5,29)) (RL (16,25)))) (RN (RN (RL (16,24)) (RL (9,26))) (RN (RL (10,24)) (RL (13,31)))))) (RN (RN (RN (RN (RL (8,0)) (RL (13,29))) (RN (RL (8,12)) (RL (11,27)))) (RN (RN (RL (10,12)) (RL (15,31))) (RN (RL (10,18)) (RL (13,4))))) (RN (RN (RN (RL (16,20)) (RL (23,27))) (RN (RL (17,1)) (RL (3,27)))) (RN (RN (RL (23,29)) (RL (17,28))) (RL (13,25)))))) (RN (RN (RN (RN (RN (RL (15,14)) (RL (3,6))) (RN (RL (2,18)) (RL (11,1)))) (RN (RN (RL (15,29)) (RL (17,25))) (RN (RL (11,25)) (RL (17,20))))) (RN (RN (RN (RL (8,24)) (RL (10,26))) (RN (RL (7,6)) (RL (2,4)))) (RN (RN (RL (3,1)) (RL (23,31))) (RN (RL (9,1)) (RL (3,26)))))) (RN (RN (RN (RN (RL (2,6)) (RL (15,27))) (RN (RL (2,0)) (RL (10,1)))) (RN (RN (RL (5,1)) (RL (13,1))) (RN (RL (16,4)) (RL (19,20))))) (RN (RN (RN (RL (16,18)) (RL (10,14))) (RN (RL (19,27)) (RL (17,0)))) (RN (RN (RL (2,1)) (RL (13,27))) (RL (21,25))))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D1 : BTree StP := BL []
theorem s12_I1 : LevelNT true s12_T 1 s12_D1 := levelEmpty
noncomputable def s12_G2x0:=[([w16,w172,w8],[5,3,14,4,12]),([w19,w70,w10],[5,9,16,13,79])]
noncomputable def s12_D2:=(BL s12_G2x0)
theorem s12_C2x0 : K true s12_T s12_t 1 s12_D1 s12_G2x0 = true := rfl
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := (LL s12_B s12_W s12_I1 s12_C2x0)
noncomputable def s12_G3x0:=[([w219,w43,w1,w3],[2,15,3,16,7,63]),([w218,w47,w1,w3],[16,3,1,34,6,2,9,21,66]),([w14,w19,w1,w57],[2,5,3,13,9,16]),([w16,w121,w1,w8],[16,3,9,5,1,21,34,19,6]),([w212,w7,w1,w3],[5,16,3,7,6,2,9,21,69]),([w12,w1,w57,w8],[5,14,9,3,2,4,119]),([w12,w27,w3,w8],[5,14,9,1,34,6,107]),([w2,w70,w10,w8],[5,14,9,4,16,12,79,63,65,0])]
noncomputable def s12_G3x1:=[([w49,w11,w12,w0],[5,1,4,27,14,12,15,9]),([w14,w80,w1,w3],[5,2,16,7,3,13,15,63]),([w80,w26,w7,w1],[1,3,15,2,16,19,7]),([w216,w1,w10,w3],[2,26,7,9,16,3,63,114]),([w115,w1,w175,w3],[9,26,3,2,17,63,72]),([w49,w11,w37,w0],[5,1,4,27,14,12,15,9]),([w16,w0,w172,w3],[4,5,1,14,12,29,6,0]),([w231,w7,w27,w3],[5,6,7,1,17,9,16,21,107]),([w214,w1,w3,w8],[2,9,1,11,21,6,118,71]),([w19,w7,w1,w57],[5,3,28,2,21,26,16,119]),([w19,w7,w27,w3],[5,3,21,1,19,9,16,26,13,107]),([w80,w1,w10,w3],[2,16,7,15,63,3,21,114])]
noncomputable def s12_G3x2:=[([w49,w37,w1,w8],[5,14,9,4,17,21,2,11,66]),([w35,w12,w1,w8],[22,14,10,12,11,2,16]),([w16,w114,w1,w8],[1,3,34,6,2,21,118]),([w152,w1,w10,w3],[17,26,2,1,13,71]),([w49,w12,w1,w8],[5,14,4,9,17,16,21,2,11]),([w16,w12,w97,w8],[5,4,6,14,16,21,3,0]),([w35,w37,w1,w8],[22,14,10,12,11,2,66]),([w14,w19,w10,w3],[2,26,5,3,13,9,71,63,0]),([w101,w94,w1,w8],[3,4,6,2,21,5,69,66]),([w14,w19,w1,w70],[5,2,26,28,3,13,94,0])]
noncomputable def s12_G3x3:=[([w33,w19,w10,w3],[2,16,7,9,26,23,63]),([w11,w79,w10,w3],[5,16,7,63,23]),([w143,w12,w27,w3],[5,6,17,1,34,107,66]),([w19,w7,w1,w70],[16,5,3,23,13,19,28,66,0]),([w16,w80,w7,w1],[5,6,3,15,16,21,114]),([w152,w7,w1,w3],[1,13,7,10,17,9,72]),([w11,w19,w10,w3],[5,16,7,63,23]),([w16,w12,w27,w8],[1,6,5,4,14,3,9])]
noncomputable def s12_D3:=(BN (BN (BL s12_G3x0) (BL s12_G3x1)) (BN (BL s12_G3x2) (BL s12_G3x3)))
set_option maxHeartbeats 0 in theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C3x1 : K true s12_T s12_t 2 s12_D2 s12_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C3x2 : K true s12_T s12_t 2 s12_D2 s12_G3x2 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C3x3 : K true s12_T s12_t 2 s12_D2 s12_G3x3 = true := rfl
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LN (LN (LL s12_B s12_W s12_I2 s12_C3x0) (LL s12_B s12_W s12_I2 s12_C3x1)) (LN (LL s12_B s12_W s12_I2 s12_C3x2) (LL s12_B s12_W s12_I2 s12_C3x3)))
noncomputable def s12_G4x0:=[([w15,w2,w0,w44,w24],[4,12,26,20,14,6,9,10,25,65]),([w31,w12,w7,w1,w3],[4,6,2,1,12,17,68,7,9,44,26]),([w59,w12,w7,w1,w3],[4,3,5,12,1,13,68,19,2,9,26,49]),([w80,w7,w1,w3],[16,5,3,10,7,13,15,2,69,66,114,0]),([w147,w4,w0,w1,w3],[22,14,4,3,8,7,13,71,15,39]),([w35,w33,w2,w4,w0],[5,3,19,2,8,28,27,9,1,11,64,63]),([w148,w43,w1,w3,w8],[15,3,2,16,7,1,6,69,68,0])]
noncomputable def s12_G4x1:=[([w33,w2,w10,w3,w8],[2,7,14,1,9,63,11,0]),([w49,w2,w7,w1,w8],[7,4,5,13,23,21,3,2,9,11,66,69,63,73,0]),([w16,w2,w7,w97,w8],[1,4,23,15,3,5,21,7,70,0]),([w16,w12,w0,w1,w20],[26,3,1,4,2,15,68,27,11,49,64]),([w49,w11,w2,w4,w0],[5,1,8,7,4,27,17,9,73,63]),([w14,w21,w1,w3,w8],[2,1,16,7,3,13,15,34,6,0]),([w14,w2,w0,w176,w3],[14,5,4,3,1,9,11,10,16,6,63]),([w101,w2,w43,w1,w8],[1,3,4,26,2,7,21,9,73,63,0])]
noncomputable def s12_G4x2:=[([w122,w0,w1,w3,w22],[3,9,11,5,1,4,10,26,19,45,71]),([w16,w12,w0,w1,w22],[3,1,2,26,4,9,10,27,45,11,49,71]),([w16,w12,w0,w27,w3],[1,5,4,15,3,14,26,98,117,0]),([w11,w2,w10,w3,w8],[5,7,14,1,63,34,0]),([w31,w37,w7,w1,w3],[4,6,12,17,2,68,7,9,44,29,63]),([w92,w2,w7,w1,w3],[4,8,5,13,12,1,6,11,2,9,27,65]),([w59,w117,w7,w1,w3],[4,12,5,3,8,13,1,9,68]),([w12,w4,w47,w1,w3],[2,4,14,3,6,1,15,26,13,21,68,64,66]),([w33,w42,w0,w9,w3],[7,9,16,22,11,6,8,5,67,63])]
noncomputable def s12_G4x3:=[([w16,w12,w1,w3,w8],[3,2,1,9,14,4,10,6,68,111,0]),([w16,w12,w7,w1,w8],[3,4,6,2,15,14,21,7,5,69,66,99]),([w34,w19,w7,w1,w3],[3,5,13,16,1,7,23,19,15,10,25,69,66]),([w35,w2,w7,w1,w8],[10,28,5,23,11,2,13,20,9,63,0])]
noncomputable def s12_G4x4:=[([w2,w0,w27,w9,w3],[5,1,7,4,9,17,6,65]),([w11,w12,w0,w10,w3],[5,1,4,14,15,21,9,17,12,6,98,67,0]),([w12,w0,w126,w1,w3],[1,2,3,11,10,6,14,4,9,68,98]),([w115,w4,w1,w51,w3],[16,3,17,24,22,12,2,1,10,64,77,69,0]),([w42,w43,w1,w3,w8],[3,16,2,7,13,63,9,6,86]),([w2,w7,w1,w70,w8],[5,14,3,13,4,16,2,28,12,69,66,63,65,0]),([w80,w4,w7,w1,w3],[22,3,24,12,7,10,48,69,2,66])]
noncomputable def s12_G4x5:=[([w12,w0,w1,w27,w3],[1,2,4,10,17,11,12,3,66]),([w201,w2,w26,w7,w1],[1,3,2,14,15,4,12,11,16,25,75]),([w115,w1,w9,w51,w3],[17,10,2,12,1,3,9,65,93,67,76]),([w21,w0,w7,w27,w3],[15,3,21,6,34,5,1,19,98]),([w121,w7,w1,w3,w8],[16,3,5,10,34,2,69,9,19,21,11,66,0]),([w2,w0,w27,w255,w3],[5,4,41,7,17,6,1,74]),([w14,w42,w1,w3,w8],[5,16,3,7,13,2,9,6,63,105]),([w11,w37,w0,w10,w3],[5,1,4,14,15,21,9,17,12,6,100,67,0]),([w90,w2,w0,w10,w3],[5,1,4,14,21,17,15,8,27,16,12,63]),([w11,w2,w47,w10,w3],[5,7,14,1,63,34,0]),([w11,w2,w0,w83,w10],[5,15,17,1,4,6,16,14,21,12,8])]
noncomputable def s12_G4x6:=[([w21,w26,w7,w1,w8],[3,15,5,4,14,7,18,16,19,66,69,0]),([w12,w1,w9,w3,w8],[2,9,14,1,11,12,10,16,3,6,99,0]),([w33,w2,w29,w9,w3],[9,26,20,6,14,8,67,1]),([w21,w47,w7,w1,w3],[4,15,3,5,16,7,1,14,66,0]),([w2,w0,w1,w44,w22],[5,3,9,1,11,16,14,4,10,29,6,64]),([w2,w0,w1,w44,w75],[5,4,10,8,2,11,1,16,14,12,3,25]),([w15,w2,w9,w51,w3],[14,12,17,20,23,10,67,65,63]),([w224,w7,w1,w3,w8],[3,15,2,7,1,28,10,19,69,66,68]),([w193,w2,w0,w9,w3],[12,22,23,8,7,14,17,4,65]),([w2,w7,w1,w44,w8],[5,14,3,15,23,16,34,8,6,69,66,63,64])]
noncomputable def s12_G4x7:=[([w122,w0,w7,w1,w3],[5,3,10,18,16,11,2,19,4,9,45,66]),([w61,w1,w10,w3,w8],[2,9,11,1,16,7,3,21,6,113,69,0]),([w37,w1,w9,w3,w8],[2,9,14,1,11,12,10,30,6,66,99,0]),([w19,w1,w9,w10,w3],[2,23,26,65,7,32,93,63]),([w21,w1,w10,w3,w8],[2,15,11,1,16,7,14,3,21,6,113,0]),([w33,w2,w0,w44,w9],[2,9,11,1,20,10,28,5,8,65,63]),([w21,w48,w7,w1,w3],[4,15,3,5,1,16,7,14,66]),([w14,w2,w10,w3,w8],[2,9,3,13,1,11,21,4,30,63,0])]
noncomputable def s12_G4x8:=[([w114,w1,w3,w8],[3,2,9,1,11,10,86,118,66,69]),([w16,w19,w7,w1,w8],[3,5,23,10,7,13,1,16,34,9,25,103,89]),([w16,w2,w127,w1,w8],[14,5,3,7,6,23,16,21,29,2,9,4,89]),([w35,w33,w2,w0,w9],[5,11,28,2,9,27,1,65,63,70]),([w2,w29,w7,w27,w3],[8,6,3,21,107,1,9,17]),([w12,w0,w27,w3],[1,5,4,38,9,21,17,14,98,12,107,79,78,0]),([w34,w2,w0,w27,w3],[5,13,1,4,8,21,25,7,6,12,100,73]),([w149,w47,w7,w1,w3],[16,15,3,7,2,34,63,66,69,0]),([w35,w2,w1,w10,w8],[5,23,11,2,10,20,28,13,9,63,0])]
noncomputable def s12_G4x9:=[([w42,w26,w7,w1,w8],[3,15,16,31,5,23,7,18,66,69]),([w143,w2,w7,w27,w3],[5,6,7,21,4,1,17,12,84,75,65,0]),([w12,w4,w0,w27,w3],[5,1,4,21,3,17,11,9,14,26,25,12,117]),([w49,w11,w2,w0,w9],[5,1,4,7,17,9,27,63,65]),([w101,w94,w0,w1,w3],[3,1,2,4,15,100,10,6,72,0])]
noncomputable def s12_G4x10:=[([w14,w12,w0,w10,w3],[6,2,1,9,4,17,11,27,52,44,10,71]),([w49,w12,w0,w1,w3],[5,4,9,1,14,17,12,6,2,11,98,0]),([w99,w12,w0,w1,w3],[1,11,5,3,4,10,18,2,6,9,98]),([w16,w12,w0,w97,w3],[5,4,1,3,15,14,12,27,6,98,0]),([w14,w19,w1,w3],[2,26,5,7,16,3,13,23,9,63,105,76,0]),([w31,w37,w1,w10,w3],[6,17,4,9,2,11,7,44,63,71]),([w92,w2,w1,w10,w3],[5,11,6,9,8,12,1,2,13,27,65]),([w112,w2,w0,w1,w3],[4,13,29,5,1,3,12,6,2,11,28,73]),([w63,w2,w0,w10,w3],[5,9,21,1,3,4,8,11,30,6,65]),([w35,w37,w0,w1,w3],[22,4,9,1,12,17,14,6,2,11,21,68,0])]
noncomputable def s12_G4x11:=[([w19,w1,w10,w3],[2,23,26,9,7,16,76,63,3,103,0]),([w49,w2,w1,w10,w8],[1,4,23,9,2,21,7,13,11,63,73,0]),([w16,w2,w1,w10,w8],[1,4,23,9,2,21,7,3,11,63,70,89]),([w14,w37,w0,w10,w3],[6,2,1,9,4,17,11,27,3,44,10,71]),([w91,w2,w0,w10,w3],[2,9,10,1,3,4,8,11,30,7,6,63]),([w2,w1,w44,w10,w8],[5,23,11,9,1,2,16,14,21,3,8,6,63]),([w16,w14,w2,w1,w8],[1,10,11,2,4,23,63,9]),([w16,w2,w26,w1,w8],[5,3,14,31,1,23,11,2,9,7,25,75]),([w16,w2,w7,w27,w8],[1,6,5,4,7,23,31,9,3,63,0]),([w14,w61,w0,w9,w3],[9,6,1,5,3,4,72,27,47,10,17])]
noncomputable def s12_G4x12:=[([w31,w12,w1,w10,w3],[6,17,2,1,4,11,7,44,71]),([w59,w12,w1,w3,w22],[3,9,5,1,4,26,10,2,19,49,71]),([w49,w37,w0,w1,w3],[5,4,9,1,14,17,12,6,2,11,100,0]),([w112,w2,w0,w7,w1],[6,5,3,15,1,29,4,64,26,63]),([w35,w12,w0,w1,w3],[22,4,9,1,12,17,14,6,2,11,21,68,0]),([w2,w0,w130,w9,w24],[5,12,7,22,6,4,1,8,17,109]),([w42,w1,w10,w3,w8],[2,9,16,7,63,3,21,11,76,115,0]),([w16,w19,w7,w1,w3],[5,3,1,7,13,16,10,9,23,25,103,111,0]),([w14,w2,w1,w70,w8],[5,4,2,11,10,28,63,94,65,0]),([w16,w2,w48,w7,w1],[1,4,3,2,7,25,15,21,27,75,74,73]),([w14,w21,w0,w9,w3],[15,6,1,5,3,4,67,27,47,10,17])]
noncomputable def s12_G4x13:=[([w31,w21,w1,w10,w3],[6,17,2,1,4,11,12,47,77]),([w14,w2,w48,w1,w3],[5,4,14,7,3,1,13,15,2,63]),([w197,w2,w9,w51,w3],[2,10,5,11,9,65,1,6,64,93]),([w2,w0,w43,w27,w3],[5,21,17,1,8,4,11,63,100,65,73])]
noncomputable def s12_G4x14:=[([w91,w12,w0,w1,w3],[5,4,18,10,2,11,9,1]),([w37,w0,w1,w3,w75],[1,2,4,10,11,16,6,12,27,9,30,17]),([w2,w0,w1,w83,w75],[5,4,10,8,2,11,1,16,14,12,3,25]),([w2,w0,w1,w83,w22],[5,3,9,1,11,16,14,4,10,7,12,6]),([w12,w0,w1,w3,w24],[1,12,2,11,10,16,6,27,9,3,17,71]),([w63,w31,w2,w0,w3],[5,1,6,7,12,65,4,70,64]),([w192,w2,w0,w1,w24],[5,12,11,2,6,65,64])]
noncomputable def s12_G4x15:=[([w114,w7,w1,w3,w8],[3,15,2,1,34,31,10,68,66,0]),([w19,w7,w1,w3,w22],[3,13,5,7,1,9,28,10,16,23,82,72]),([w31,w61,w1,w10,w3],[6,17,2,1,4,11,12,47,77]),([w11,w31,w2,w7,w3],[3,5,12,1,7,13,65,6,63]),([w14,w12,w0,w9,w3],[9,6,1,5,3,4,27,44,10,17,68,67]),([w198,w31,w2,w0,w3],[9,5,1,6,7,12,65,11])]
noncomputable def s12_G4x16:=[([w12,w0,w1,w3,w75],[1,2,4,10,11,16,6,12,27,9,3,17]),([w12,w0,w1,w3,w57],[1,2,3,11,9,4,18,6,0]),([w37,w0,w1,w3,w24],[1,12,2,11,10,16,6,27,9,30,17,71]),([w14,w21,w0,w10,w3],[6,2,1,11,4,17,21,27,50,47,10,77]),([w90,w2,w0,w1,w57],[5,4,2,11,1,6,7,9,25,73,110]),([w122,w4,w0,w1,w3],[22,16,4,3,18,19,13,77,9,45,31]),([w16,w12,w4,w1,w8],[31,3,22,6,4,24,66,2,64,99]),([w94,w0,w1,w3,w131],[3,15,1,2,4,16,10,18,12,6])]
noncomputable def s12_G4x17:=[([w16,w34,w2,w1,w8],[5,3,14,13,4,25,28,16,21,7,6,2,89]),([w91,w2,w0,w9,w3],[9,5,1,3,4,7,8,67,64]),([w14,w37,w0,w9,w3],[9,6,5,1,30,4,27,44,10,17,68,67]),([w12,w0,w7,w27,w3],[15,21,3,1,5,6,8,117]),([w14,w2,w1,w57,w8],[2,11,5,4,13,3,9,73,0]),([w14,w61,w0,w10,w3],[6,2,1,9,4,17,11,27,30,47,10,77]),([w11,w31,w2,w10,w3],[5,1,12,7,9,6,65,80]),([w63,w12,w0,w1,w3],[22,4,10,2,11,1,9,14,6,3,21,68])]
noncomputable def s12_G4x18:=[([w11,w2,w29,w10,w3],[20,5,4,60,8,14,9,17,1,26,6,79]),([w19,w26,w7,w1,w8],[3,15,5,16,28,2,34,7,51,69,66]),([w14,w19,w7,w1,w3],[5,23,2,10,16,15,19,3,50,105,63,0]),([w14,w19,w1,w3,w8],[5,16,7,3,13,9,34,26,63]),([w2,w7,w1,w51,w3],[5,14,3,10,17,11,16,2,9,69,63,74]),([w33,w19,w0,w9,w3],[9,7,26,16,22,8,12,23,10,63,67,0]),([w11,w79,w0,w9,w3],[12,22,16,7,9,6,23,21,63,68,65,0])]
noncomputable def s12_G4x19:=[([w2,w0,w70,w10,w3],[5,9,27,1,14,13,15,12,4,6,78,0]),([w2,w107,w1,w10,w3],[5,11,6,14,9,7,1,2,3,27,63]),([w2,w0,w168,w10,w3],[5,10,9,1,14,13,11,2,4,12,6,27]),([w19,w7,w1,w10,w3],[5,23,10,2,19,9,15,16,3,76,63,0]),([w2,w7,w1,w83,w8],[5,14,3,15,23,4,16,7,6,69,66,63]),([w2,w1,w10,w3,w98],[2,1,7,12,9,65,13,6,11]),([w213,w26,w7,w1,w3],[3,15,5,1,19,2,10,29,6,16,111]),([w2,w48,w26,w7,w1],[5,4,3,15,1,14,16,18,12,7,75])]
noncomputable def s12_G4x20:=[([w16,w12,w1,w8],[1,14,3,6,4,2,10,9,89,0]),([w2,w48,w1,w10,w3],[5,11,14,7,1,2,27,21,63,3]),([w79,w47,w7,w1,w3],[16,15,7,3,6,2,23,63,66,69]),([w67,w19,w7,w1,w3],[7,3,16,13,1,64,24,69,68]),([w11,w19,w0,w9,w3],[12,22,16,7,9,26,23,21,63,68,65,0]),([w19,w1,w10,w3,w8],[2,7,9,16,63,34,3,21,26,103,0]),([w90,w2,w0,w27,w3],[5,1,4,21,17,7,25,12,84,63,73]),([w217,w2,w0,w9,w3],[4,14,1,5,6,12,65,7,64]),([w94,w43,w1,w3,w8],[3,2,14,13,1,4,9,10,6,68,66,0]),([w15,w0,w9,w3,w178],[1,5,4,7,2,6,65,12]),([w19,w26,w7,w1,w3],[5,3,15,1,16,19,2,7,10,28,23])]
noncomputable def s12_G4x21:=[([w12,w48,w7,w1,w3],[4,15,10,3,5,1,14,16,2,25,66]),([w33,w19,w7,w1,w3],[16,10,2,7,3,63,13,23,55,69,0]),([w2,w107,w7,w1,w3],[5,14,4,3,7,1,6,2,11,9,21,66]),([w159,w48,w7,w1,w3],[5,14,3,15,1,11,10,16,25,69]),([w11,w79,w7,w1,w3],[16,2,7,3,6,63,15,23,21,0]),([w2,w0,w125,w1,w131],[5,3,15,1,10,16,14,7,25,64]),([w14,w12,w1,w3,w8],[2,1,4,10,14,3,13,9,6,68,105,0]),([w2,w0,w26,w1,w57],[5,4,3,1,2,11,7,9,21,10,6,110,73]),([w21,w4,w0,w27,w3],[5,1,19,6,7,4,15,16,17,29,45])]
noncomputable def s12_G4x22:=[([w147,w0,w7,w1,w3],[5,3,10,15,18,14,8,2,12,11,75]),([w12,w1,w10,w3,w8],[2,9,11,10,1,14,16,3,12,76,99,0]),([w14,w31,w2,w7,w3],[2,6,1,44,63,21,27,47,29,65]),([w12,w106,w0,w1,w3],[22,4,3,14,6,1,2,12,9,39,31,21,64,68]),([w2,w125,w43,w1,w8],[1,15,3,14,2,26,16,34,7,18,64])]
noncomputable def s12_G4x23:=[([w12,w47,w7,w1,w3],[4,15,6,3,5,14,16,2,1,26,69,68]),([w12,w0,w128,w1,w3],[3,10,1,2,6,16,12,11,4,9,14,21]),([w37,w1,w10,w3,w8],[2,9,11,10,1,14,30,12,76,99,66,0]),([w2,w1,w83,w10,w8],[5,23,11,9,1,2,16,14,21,3,7,6,63]),([w14,w31,w2,w10,w3],[2,6,1,17,9,63,27,47,44]),([w2,w7,w1,w3,w98],[7,5,13,12,1,2,9,65,6,3]),([w14,w2,w0,w27,w3],[2,1,11,3,6,4,21,25,10,17,63,65]),([w2,w167,w7,w1,w3],[5,14,4,19,1,2,11,7,27,21,63]),([w12,w1,w3,w20,w8],[2,3,9,1,4,68,31,26,64]),([w40,w2,w0,w27,w3],[5,4,41,7,13,73,6,1])]
noncomputable def s12_G4x24:=[([w2,w1,w51,w10,w3],[2,10,17,9,11,65,16,14,3,76]),([w14,w2,w9,w3,w8],[2,9,3,13,1,70,5,34,63,93]),([w2,w0,w170,w9,w3],[5,1,20,4,7,9,6,21,74]),([w2,w1,w51,w175,w3],[2,9,3,10,17,34,16,14,65,0]),([w12,w26,w7,w1,w8],[3,15,5,6,4,16,2,18,69,66,106]),([w16,w42,w7,w1,w8],[3,5,34,6,1,7,16,21,2,23,9,115,0]),([w11,w19,w7,w1,w3],[16,2,7,3,10,63,13,23,21,0]),([w14,w2,w1,w257,w3],[5,4,14,7,3,1,13,15,2,63]),([w150,w48,w7,w1,w3],[1,14,2,3,15,7,11,66]),([w11,w2,w0,w44,w10],[5,15,17,1,4,16,14,21,8,65,63])]
noncomputable def s12_G4x25:=[([w16,w21,w7,w1,w8],[3,4,15,6,2,16,21,66,69,113,106,0]),([w49,w11,w2,w0,w7],[1,5,8,4,3,15,17,27,19,63,65,0]),([w151,w4,w1,w51,w3],[16,3,24,17,22,34,1,10,19,64,71,66]),([w19,w43,w1,w3,w8],[7,3,16,13,2,9,26,63,72]),([w80,w7,w1,w3,w8],[16,15,7,3,5,66,2]),([w11,w61,w0,w10,w3],[5,1,4,16,8,15,9,17,14,7,21,6]),([w2,w0,w26,w27,w3],[5,1,4,6,8,17,12,31,21,73,84,63]),([w11,w19,w4,w38,w3],[16,7,8,12,67,63,23,0]),([w11,w21,w0,w10,w3],[5,1,4,16,8,15,24,17,14,7,21,6]),([w19,w7,w1,w3,w52],[16,7,13,5,2,34,9,21,3,23,63,103]),([w11,w37,w0,w9,w3],[1,12,14,15,10,4,6,9,17,21,68,64,65])]
noncomputable def s12_G4x26:=[([w12,w1,w3,w8,w22],[3,9,5,1,2,34,16,82,106]),([w19,w7,w1,w3,w6],[16,5,7,2,13,10,9,3,103,63]),([w2,w7,w1,w57,w8],[28,5,3,21,4,2,110,63,73,0]),([w2,w7,w27,w3,w8],[7,5,13,1,4,21,63,31,84,0]),([w49,w11,w2,w0,w10],[1,5,4,15,17,27,8,7,63,65,73,0]),([w16,w59,w2,w7,w1],[4,1,3,6,2,8,21,27,49,9,64]),([w121,w4,w1,w3,w8],[16,3,22,31,34,19,2,9,10,21,69,66]),([w112,w2,w4,w0,w1],[29,6,22,4,24,1,64,20,2,39,80])]
noncomputable def s12_G4x27:=[([w31,w21,w7,w1,w3],[4,6,15,10,2,1,7,17,12,47,68]),([w59,w21,w7,w1,w3],[4,3,1,2,19,8,13,12,68]),([w2,w0,w27,w10,w3],[5,21,17,1,4,8,7,9,100,65,73]),([w151,w1,w9,w51,w3],[17,10,2,11,7,1,3,16,65,68]),([w33,w19,w4,w38,w3],[16,7,8,3,21,23,63,70,69,67,0]),([w11,w79,w4,w38,w3],[16,7,8,12,67,63,23,0])]
noncomputable def s12_G4x28:=[([w11,w12,w0,w9,w3],[1,12,14,15,10,4,9,17,6,21,64,68,67]),([w92,w2,w0,w1,w44],[5,6,15,10,1,9,4,2,8]),([w14,w2,w29,w10,w3],[6,2,11,9,3,30,26,5,4,27,1,17,75]),([w31,w61,w7,w1,w3],[4,6,7,2,1,17,72,12,9,47,10]),([w59,w120,w7,w1,w3],[1,4,19,2,8,3,13,12,72]),([w138,w11,w2,w0,w9],[12,22,14,7,1,27,9,16,4,67,65,68])]
noncomputable def s12_D4:=(BN (BN (BN (BN (BN (BL s12_G4x0) (BL s12_G4x1)) (BN (BL s12_G4x2) (BL s12_G4x3))) (BN (BL s12_G4x4) (BL s12_G4x5))) (BN (BN (BL s12_G4x6) (BL s12_G4x7)) (BN (BN (BL s12_G4x8) (BN (BL s12_G4x9) (BL s12_G4x10))) (BN (BL s12_G4x11) (BL s12_G4x12))))) (BN (BN (BN (BN (BL s12_G4x13) (BN (BL s12_G4x14) (BL s12_G4x15))) (BN (BL s12_G4x16) (BL s12_G4x17))) (BN (BN (BL s12_G4x18) (BL s12_G4x19)) (BL s12_G4x20))) (BN (BN (BN (BL s12_G4x21) (BL s12_G4x22)) (BN (BL s12_G4x23) (BL s12_G4x24))) (BN (BL s12_G4x25) (BN (BN (BL s12_G4x26) (BL s12_G4x27)) (BL s12_G4x28))))))
set_option maxHeartbeats 0 in theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x1 : K true s12_T s12_t 3 s12_D3 s12_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x2 : K true s12_T s12_t 3 s12_D3 s12_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x3 : K true s12_T s12_t 3 s12_D3 s12_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x4 : K true s12_T s12_t 3 s12_D3 s12_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x5 : K true s12_T s12_t 3 s12_D3 s12_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x6 : K true s12_T s12_t 3 s12_D3 s12_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x7 : K true s12_T s12_t 3 s12_D3 s12_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x8 : K true s12_T s12_t 3 s12_D3 s12_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x9 : K true s12_T s12_t 3 s12_D3 s12_G4x9 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x10 : K true s12_T s12_t 3 s12_D3 s12_G4x10 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x11 : K true s12_T s12_t 3 s12_D3 s12_G4x11 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x12 : K true s12_T s12_t 3 s12_D3 s12_G4x12 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x13 : K true s12_T s12_t 3 s12_D3 s12_G4x13 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x14 : K true s12_T s12_t 3 s12_D3 s12_G4x14 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x15 : K true s12_T s12_t 3 s12_D3 s12_G4x15 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x16 : K true s12_T s12_t 3 s12_D3 s12_G4x16 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x17 : K true s12_T s12_t 3 s12_D3 s12_G4x17 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x18 : K true s12_T s12_t 3 s12_D3 s12_G4x18 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x19 : K true s12_T s12_t 3 s12_D3 s12_G4x19 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x20 : K true s12_T s12_t 3 s12_D3 s12_G4x20 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x21 : K true s12_T s12_t 3 s12_D3 s12_G4x21 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x22 : K true s12_T s12_t 3 s12_D3 s12_G4x22 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x23 : K true s12_T s12_t 3 s12_D3 s12_G4x23 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x24 : K true s12_T s12_t 3 s12_D3 s12_G4x24 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x25 : K true s12_T s12_t 3 s12_D3 s12_G4x25 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x26 : K true s12_T s12_t 3 s12_D3 s12_G4x26 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x27 : K true s12_T s12_t 3 s12_D3 s12_G4x27 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x28 : K true s12_T s12_t 3 s12_D3 s12_G4x28 = true := rfl
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LN (LN (LN (LN (LN (LL s12_B s12_W s12_I3 s12_C4x0) (LL s12_B s12_W s12_I3 s12_C4x1)) (LN (LL s12_B s12_W s12_I3 s12_C4x2) (LL s12_B s12_W s12_I3 s12_C4x3))) (LN (LL s12_B s12_W s12_I3 s12_C4x4) (LL s12_B s12_W s12_I3 s12_C4x5))) (LN (LN (LL s12_B s12_W s12_I3 s12_C4x6) (LL s12_B s12_W s12_I3 s12_C4x7)) (LN (LN (LL s12_B s12_W s12_I3 s12_C4x8) (LN (LL s12_B s12_W s12_I3 s12_C4x9) (LL s12_B s12_W s12_I3 s12_C4x10))) (LN (LL s12_B s12_W s12_I3 s12_C4x11) (LL s12_B s12_W s12_I3 s12_C4x12))))) (LN (LN (LN (LN (LL s12_B s12_W s12_I3 s12_C4x13) (LN (LL s12_B s12_W s12_I3 s12_C4x14) (LL s12_B s12_W s12_I3 s12_C4x15))) (LN (LL s12_B s12_W s12_I3 s12_C4x16) (LL s12_B s12_W s12_I3 s12_C4x17))) (LN (LN (LL s12_B s12_W s12_I3 s12_C4x18) (LL s12_B s12_W s12_I3 s12_C4x19)) (LL s12_B s12_W s12_I3 s12_C4x20))) (LN (LN (LN (LL s12_B s12_W s12_I3 s12_C4x21) (LL s12_B s12_W s12_I3 s12_C4x22)) (LN (LL s12_B s12_W s12_I3 s12_C4x23) (LL s12_B s12_W s12_I3 s12_C4x24))) (LN (LL s12_B s12_W s12_I3 s12_C4x25) (LN (LN (LL s12_B s12_W s12_I3 s12_C4x26) (LL s12_B s12_W s12_I3 s12_C4x27)) (LL s12_B s12_W s12_I3 s12_C4x28))))))
noncomputable def s12_G5x0:=[([w34,w2,w29,w7,w1,w3],[3,15,5,11,20,10,13,14,18,8,6,1,25,66,69]),([w2,w4,w29,w1,w3,w52],[20,5,19,37,13,8,2,6,63,14,9,3,77,71]),([w33,w2,w4,w29,w1,w3],[8,37,14,3,22,19,2,6,63,13,71,67,0]),([w21,w7,w1,w3,w8],[3,15,2,16,7,10,4,1,66,11,69,72,113,0]),([w21,w0,w1,w10,w3],[10,17,4,5,15,79,1,16,8,78,14,7,3,85,0]),([w12,w0,w7,w1,w10,w3],[10,17,5,15,1,78,2,4,11,9,3,108,0]),([w12,w0,w26,w7,w1,w3],[3,15,1,2,11,6,16,12,10,26,14,106,68,0]),([w12,w0,w7,w1,w3,w22],[3,15,1,2,10,18,8,26,14,6,86,0]),([w2,w7,w1,w3,w8,w6],[5,14,7,13,1,11,63,2,9,10,3,0]),([w21,w0,w7,w1,w9,w3],[10,17,2,4,15,1,78,68,11,66,65,0]),([w14,w2,w4,w0,w10,w3],[2,6,4,5,19,18,63,3,30,1,31,17,65]),([w61,w0,w1,w9,w10,w3],[10,17,2,1,4,11,54,7,33,65,68,66,0])]
noncomputable def s12_G5x1:=[([w19,w7,w1,w3],[69,7,3,15,5,23,10,2,16,103,75,72,0]),([w16,w2,w7,w1,w8],[1,3,6,4,15,10,7,2,23,63,66,92,89,0]),([w61,w0,w1,w10,w3],[10,17,4,5,15,79,1,16,8,78,7,3,76,0]),([w2,w0,w7,w1,w3,w24],[5,8,4,1,13,10,6,2,11,9,27,64,75,70,65,0]),([w11,w2,w0,w47,w9,w3],[1,8,5,20,7,63,64,67,0]),([w34,w12,w4,w0,w1,w3],[3,22,14,4,13,1,18,6,2,12,15,25,39,36,82,86,64,0]),([w2,w0,w7,w1,w108,w3],[5,10,18,14,4,2,11,1,16,6,33,13,8,64,63])]
noncomputable def s12_G5x2:=[([w2,w4,w47,w29,w1,w3],[37,8,3,14,5,6,30,63,77,71,15,13]),([w37,w0,w7,w1,w10,w3],[10,17,5,15,1,76,78,2,19,9,30,0]),([w2,w0,w7,w1,w3,w75],[5,10,13,6,1,8,2,19,4,11,9,27,3,17,66,69,70,0]),([w2,w0,w7,w1,w3,w57],[5,3,8,11,18,2,4,13,1,19,9,6,63,73,0]),([w117,w0,w7,w1,w3,w22],[3,1,2,10,8,13,11,7,4,9,29,14,23,82,66,0]),([w2,w0,w247,w7,w1,w3],[5,3,15,10,6,1,11,4,16,14,12,8]),([w2,w0,w125,w43,w1,w3],[5,3,15,1,6,14,64,16,8,10,63,74,0])]
noncomputable def s12_G5x3:=[([w15,w84,w0,w9,w3],[12,6,4,5,9,59,10,53,2,67,7,65,22,63,0]),([w2,w0,w1,w9,w256,w3],[5,12,6,11,23,2,68,7]),([w31,w2,w7,w1,w3],[65,6,2,4,10,7,12,15,1,69,44,74,79,0]),([w59,w2,w7,w1,w3],[64,1,8,15,4,3,10,12,18,11,19,2,69,0]),([w2,w0,w1,w9,w174,w3],[5,11,10,12,2,6,70,27,9,8,64,65]),([w2,w0,w43,w1,w3,w131],[5,3,15,1,10,8,18,64,6,72,68,0]),([w2,w4,w239,w0,w1,w3],[5,12,13,1,6,4,70,2,9,29,39,36,27,64,65])]
noncomputable def s12_G5x4:=[([w2,w0,w130,w9,w3],[79,109,7,8,5,22,23,4,12,68,120,0]),([w2,w0,w173,w9,w3],[76,6,12,23,11,8,67,7,73,68]),([w2,w7,w1,w3,w8,w52],[5,14,7,13,1,11,63,2,9,21,3,66,69,0]),([w2,w26,w127,w7,w1,w3],[5,3,15,1,14,4,6,16,10,12,29,104,92,0]),([w12,w0,w7,w1,w3,w20],[3,15,2,1,4,10,5,14,82,72,26,0]),([w227,w4,w0,w1,w3,w52],[16,22,19,13,6,8,7,5,2,11,9,34,27,3,17,63,71]),([w42,w4,w0,w1,w3,w52],[16,22,19,13,6,8,7,5,2,11,9,34,27,3,17,63,96]),([w33,w42,w4,w0,w1,w3],[8,7,22,6,19,2,16,3,13,5,11,62,63,67,66,0])]
noncomputable def s12_G5x5:=[([w14,w12,w0,w7,w1,w3],[6,18,11,5,2,4,14,15,3,10,50,63,78,93,0]),([w63,w2,w0,w7,w1,w3],[5,10,4,8,1,11,3,6,64,13,2,21,63,74,0]),([w16,w2,w4,w7,w1,w8],[3,4,5,23,24,48,10,22,21,7,8,66,69,73,63,0]),([w2,w29,w1,w9,w3,w8],[5,7,10,9,20,8,79,1,2,3,68,112,69,0]),([w11,w2,w7,w1,w3,w8],[7,2,14,1,3,11,63,13,10,0]),([w40,w12,w0,w7,w1,w3],[3,41,4,14,2,13,18,82,68,11,36,24,25,72,0]),([w78,w2,w0,w7,w1,w3],[5,14,11,3,10,6,66,8,13,1,16,2,4,9,21,65,69,0]),([w2,w4,w0,w1,w27,w3],[5,19,8,17,1,7,6,2,11,25,3,84,63,0]),([w11,w2,w0,w9,w10,w3],[5,1,15,10,63,33,21,64,90,67,65,0])]
noncomputable def s12_G5x6:=[([w14,w2,w29,w1,w3],[105,6,18,94,20,8,3,13,9,1,76,0]),([w16,w2,w0,w1,w9,w3],[5,11,7,1,9,17,6,63,29,2,65,64,0]),([w49,w2,w0,w1,w9,w3],[5,11,7,1,9,8,17,6,2,13,25,63,65,0]),([w92,w2,w0,w1,w9,w3],[1,10,5,9,8,15,6,4,2,12,13,27,64,63,0]),([w59,w2,w0,w1,w9,w3],[1,10,5,9,8,29,64,19,12,4,2]),([w2,w4,w0,w1,w44,w8],[20,1,3,24,5,17,31,64,23,8,39,6,63,70,0]),([w19,w4,w1,w38,w3],[124,2,108,16,39,8,12,21,96,69,0]),([w33,w2,w4,w0,w3,w52],[2,20,8,7,1,19,63,5,3,30,11,70])]
noncomputable def s12_G5x7:=[([w42,w7,w1,w3,w8],[16,3,15,5,7,10,66,34,11,2,69,72,115,75,0]),([w40,w2,w48,w7,w1,w3],[41,7,13,14,3,2,36,10,18,24,72,75,68]),([w16,w2,w4,w0,w1,w22],[1,3,5,8,18,4,6,23,7,29,21,2,9,25,32,64]),([w16,w2,w4,w0,w27,w3],[1,5,8,4,7,6,17,21,9,25,84,95,80]),([w35,w2,w0,w1,w9,w8],[5,10,17,28,2,9,8,63,1,23,15,21,25,70,0]),([w11,w2,w4,w38,w3,w8],[8,7,5,1,20,70,63,67,0])]
noncomputable def s12_G5x8:=[([w16,w21,w0,w7,w1,w3],[3,15,5,1,11,6,16,10,7,8,45,66,72,78,106,0]),([w2,w0,w1,w83,w10,w3],[5,4,9,1,17,14,2,16,11,12,3,8,6,63,0]),([w91,w2,w0,w7,w1,w3],[18,5,10,8,4,2,11,13,6,1,19,3,64,63,0]),([w2,w4,w0,w126,w1,w3],[22,4,8,6,3,1,7,64,2,9,25,32,18,21,75,84,80]),([w33,w2,w4,w38,w3,w8],[20,7,5,8,3,1,63,19,66,69,0]),([w14,w2,w0,w7,w9,w3],[6,5,3,15,10,1,63,27,4,17,72,65,0]),([w36,w2,w0,w7,w1,w3],[13,5,6,4,14,24,18,1,66,8,16,39,36,69,64,0]),([w2,w4,w0,w1,w250,w3],[22,8,6,12,19,2,18,64,1,11,9,31,70,65]),([w11,w2,w4,w0,w3,w52],[1,8,5,20,7,70,63,30,11,67]),([w66,w19,w4,w1,w3,w8],[16,3,8,13,66,9,73,75]),([w33,w2,w4,w0,w3,w6],[5,8,19,20,1,63,2,7,11,70])]
noncomputable def s12_G5x9:=[([w90,w14,w2,w0,w1,w3],[5,4,1,6,2,11,17,8,18,14,10,63,102,0]),([w19,w0,w1,w9,w3],[76,2,26,23,12,15,8,96,16,63,68,65,0]),([w15,w2,w0,w44,w9,w3],[4,9,12,17,14,23,20,65,28,8,6,68,67,63,0]),([w33,w2,w7,w1,w3,w8],[7,2,14,1,3,10,63,11,13,0]),([w11,w2,w0,w10,w3],[5,1,8,14,4,9,26,63,78,15,12,21,0]),([w35,w2,w0,w1,w110,w3],[4,22,7,9,1,8,20,6,2,11,13,21,65,70,67,68]),([w11,w2,w0,w9,w3,w24],[1,5,7,4,8,12,64,65]),([w11,w2,w4,w47,w38,w3],[1,8,7,5,20,63,70,67,0])]
noncomputable def s12_G5x10:=[([w35,w15,w2,w0,w9,w3],[4,12,9,2,17,8,23,65,20,6,28,25,67,0]),([w16,w34,w2,w0,w7,w1],[1,3,2,15,18,23,6,4,64,21,8,45,25,0]),([w21,w4,w7,w1,w3,w8],[3,24,2,4,36,7,66,10,48,68,28,69,0]),([w12,w0,w1,w9,w3],[76,10,2,17,1,12,11,9,14,68,67,85,0]),([w2,w106,w0,w7,w1,w3],[5,3,6,24,1,8,4,64,39,36,74,63,0]),([w42,w4,w1,w38,w3,w8],[16,22,32,7,8,31,19,66,5,15,112,28,63,69,0])]
noncomputable def s12_G5x11:=[([w2,w29,w1,w9,w10,w3],[26,17,5,4,2,11,76,1,54,32,67,93]),([w2,w7,w1,w10,w3,w8],[5,10,4,2,63,11,1,31,3,90,66,69,65,0]),([w16,w34,w2,w0,w1,w3],[5,3,1,11,13,14,10,8,7,6,2,4,25,64,89,0]),([w21,w4,w0,w1,w10,w3],[6,2,19,33,1,4,18,24,17,16,7,36,3,65,85]),([w21,w4,w0,w1,w3,w22],[3,22,7,8,18,13,1,4,2,15,29,16,39,19,6,64,0]),([w11,w2,w0,w9,w3,w8],[1,8,5,20,7,64,63,67,0]),([w11,w2,w0,w44,w9],[65,1,9,4,5,26,15,14,17,12,10,64,20,21,67,0])]
noncomputable def s12_G5x12:=[([w35,w2,w50,w0,w1,w3],[4,9,22,8,1,17,12,19,13,6,5,23,28,21,72,67]),([w111,w2,w0,w9,w3],[76,6,4,23,12,20,67,7,8,68]),([w16,w12,w4,w0,w1,w3],[3,22,4,1,24,116,18,2,25,32,66,85,0]),([w14,w40,w2,w0,w1,w3],[5,4,18,13,41,3,2,11,8,24,25,1,36,63,73,65,0]),([w61,w4,w0,w1,w10,w3],[6,2,19,33,1,4,18,24,17,16,7,31,3,65,71]),([w120,w4,w0,w1,w3,w22],[3,22,7,8,18,13,1,4,2,9,29,16,32,19,6,64,71]),([w67,w2,w0,w1,w3,w22],[22,3,4,13,7,18,5,1,8,29,2,16,14,32,25,64]),([w78,w2,w0,w1,w10,w3],[5,4,10,14,41,9,33,8,1,2,16,11,6,3,27,25,63,65,0]),([w2,w163,w0,w1,w9,w3],[5,4,29,1,9,12,8,64,2,19,36,68,70])]
noncomputable def s12_G5x13:=[([w14,w2,w0,w26,w1,w3],[5,4,14,3,1,6,2,11,63,8,15,31,10,17,102,0]),([w14,w2,w0,w1,w3,w20],[5,19,8,3,1,4,13,2,10,70,9,29,65]),([w40,w2,w0,w26,w7,w1],[23,5,3,18,11,24,6,1,14,29,16,4,25,74,64,0]),([w67,w2,w7,w1,w3,w8],[7,13,14,2,3,36,5,10,1,34,24,18,66,74,0]),([w2,w4,w1,w51,w3],[64,1,24,3,14,23,19,31,2,20,65,71,17,10,63,0]),([w148,w0,w43,w1,w3],[94,10,15,2,1,6,3,4,16,8,68,78,0]),([w23,w42,w0,w1,w3,w8],[22,16,3,7,8,13,2,10,9,32,28,34,6,63,68,0])]
noncomputable def s12_G5x14:=[([w15,w0,w9,w3,w74],[76,12,23,26,4,20,67,7,8,15,5,2,109,65]),([w14,w2,w7,w1,w3,w8],[5,10,11,4,2,63,15,1,31,102,0]),([w2,w0,w7,w128,w1,w3],[5,3,15,10,6,1,8,64,66,69,0]),([w14,w21,w4,w0,w1,w3],[6,2,19,18,1,4,3,24,52,36,67,66,65,0]),([w12,w4,w1,w3,w8],[86,24,2,3,14,1,4,31,40,66,10,99,0]),([w40,w2,w0,w1,w3,w22],[41,13,7,3,2,11,29,1,25,64,75,72,68]),([w40,w2,w0,w1,w10,w3],[5,4,33,18,41,8,63,9,1,2,11,36,3,38,25,73,65,72,68,0]),([w49,w2,w4,w0,w1,w3],[5,19,13,1,8,7,17,3,6,2,11,9,25,84,63,0]),([w99,w2,w4,w0,w1,w3],[5,19,8,1,4,3,6,18,2,9,25,7,17,84,75]),([w16,w2,w4,w0,w97,w3],[5,7,8,1,30,4,6,27,3,9,25,32,17,65,63,84]),([w14,w2,w0,w9,w10,w3],[2,6,4,5,17,9,63,10,27,65,0]),([w2,w0,w1,w44,w24],[1,4,5,9,26,12,65,20,14,15,10,8,2,25,64,0]),([w63,w2,w0,w9,w3,w24],[22,4,12,5,6,9,8,64,65,1,7]),([w2,w0,w1,w44,w20],[64,1,9,4,2,10,14,19,29,12,3,15,20,6,65,0]),([w92,w2,w4,w0,w1,w3],[5,8,13,1,6,33,35,18,4,12,9,74,70,0]),([w67,w2,w0,w1,w3,w20],[13,8,5,1,4,3,7,64,2,32,25])]
noncomputable def s12_G5x15:=[([w16,w2,w29,w7,w1,w3],[3,5,8,6,111,66,20,10,1,9,25,17,78,0]),([w191,w2,w0,w1,w9,w3],[12,22,6,11,23,68,2,20,7,67]),([w14,w2,w0,w1,w3,w57],[2,1,11,4,18,13,3,9,8,6,73,0]),([w14,w2,w0,w1,w3,w22],[2,1,11,29,4,18,13,3,9,10,19,6,70,78,101]),([w21,w4,w0,w26,w1,w3],[22,16,4,3,24,1,19,6,29,28,18,66,68,64]),([w40,w2,w7,w1,w3,w8],[7,13,14,2,3,1,10,24,18,66,69,92,72,68]),([w11,w2,w4,w0,w10,w3],[5,1,33,6,24,30,4,19,38,21,63,84,67,65,0]),([w35,w2,w4,w0,w1,w8],[8,35,22,21,17,28,5,13,63,1,23,9,25,64,0])]
noncomputable def s12_G5x16:=[([w34,w21,w0,w7,w1,w3],[3,15,10,18,13,34,8,6,5,1,14,19,16,45,0]),([w42,w0,w1,w9,w3,w8],[2,9,16,7,10,8,5,15,28,34,3,112,6,63,68,0]),([w37,w0,w1,w9,w3],[76,10,2,17,1,12,11,9,14,68,67,85,0]),([w33,w2,w0,w9,w3,w8],[2,8,9,1,20,7,10,63,5,70,0]),([w2,w1,w9,w51,w3],[65,2,11,10,17,9,14,70,20,68,64,0]),([w2,w4,w0,w1,w174,w3],[22,4,6,12,13,64,1,2,9,70,29,19,31,77,71,65])]
noncomputable def s12_G5x17:=[([w2,w29,w1,w10,w3],[78,6,76,17,11,20,8,1,5,2,3,9,79,0]),([w11,w2,w0,w7,w9,w3],[5,1,15,10,4,6,63,64,9,21,72,67,0]),([w2,w7,w1,w3,w20,w8],[7,5,3,13,1,4,73,2,68,9,48,18,0]),([w149,w4,w0,w47,w1,w3],[16,3,33,35,22,7,8,15,34,28,63,64,71,67,66,0]),([w2,w26,w7,w1,w3,w8],[5,15,3,14,1,4,16,7,10,28,12,6,87,0]),([w90,w2,w0,w7,w1,w3],[5,3,1,11,14,10,6,8,15,18,16,2,12,4,21,66,74,0]),([w11,w2,w47,w7,w1,w3],[1,7,14,2,11,3,63,15,6,0]),([w2,w0,w1,w10,w3,w20],[5,4,10,9,1,8,19,2,29,3,27,73,65,68,63,0]),([w2,w0,w1,w10,w3,w24],[5,4,10,1,8,9,2,11,6,13,27,70,65,63,0]),([w2,w0,w1,w44,w9,w8],[1,15,5,28,17,10,20,2,23,9,8,6,63,64,0])]
noncomputable def s12_G5x18:=[([w2,w0,w26,w1,w10,w3],[5,4,6,1,17,2,11,9,16,14,12,31,8,10,3,63,90,0]),([w2,w0,w26,w1,w3,w22],[5,3,1,4,13,8,2,16,14,11,28,29,12,9,10,6,81,0]),([w2,w0,w48,w1,w3,w22],[1,3,15,5,10,18,16,14,64,25]),([w67,w42,w4,w0,w1,w3],[7,13,22,18,34,24,1,16,8,3,64,45,32,69,72]),([w16,w12,w0,w1,w3],[89,1,3,2,4,9,14,11,17,6,26,116,82,0]),([w31,w2,w1,w10,w3],[1,6,17,2,4,9,7,12,65,76,11,44,79,0]),([w2,w0,w7,w1,w83,w3],[5,3,15,1,14,11,17,16,12,8,6,63,0]),([w2,w0,w7,w1,w176,w3],[5,10,17,14,4,2,11,1,16,12,9,8,3,63,0]),([w2,w0,w26,w7,w1,w22],[5,3,15,1,4,29,26,6,23,10,18,28,8,64,0])]
noncomputable def s12_G5x19:=[([w14,w2,w0,w10,w3],[2,6,1,9,4,3,10,63,18,30,17,11,13,44,78,0]),([w2,w4,w0,w27,w3],[5,1,8,4,6,13,7,17,84,122,95,63,25,100,0]),([w2,w0,w48,w1,w3,w20],[1,15,3,5,7,8,64,25]),([w11,w12,w0,w7,w1,w3],[1,2,4,14,10,3,6,13,17,12,11,21,69,67,0]),([w2,w127,w7,w1,w3,w8],[5,15,3,14,10,16,1,7,92,4,72,66,69,68,81,0]),([w2,w0,w26,w7,w1,w20],[5,3,15,1,4,29,64,26,18,8,35,74])]
noncomputable def s12_G5x20:=[([w14,w21,w0,w1,w3],[78,10,18,2,1,11,16,8,13,15,94,3,0]),([w12,w0,w7,w1,w3,w6],[5,4,14,1,11,10,13,6,2,12,9,27,3,17,67,0]),([w2,w7,w1,w3,w8,w22],[5,3,13,7,1,4,2,9,28,10,18,81,66,69,73,97,0]),([w63,w2,w4,w0,w38,w3],[8,33,22,6,1,18,19,5,69,11,21,70,64,0]),([w2,w0,w1,w10,w3,w75],[5,10,4,9,1,8,2,11,7,6,13,27,17,78,76,73,0]),([w2,w0,w1,w10,w3,w22],[5,10,9,8,1,4,2,78,11,7,29,19,3,27,6,82,76,73,0]),([w42,w4,w7,w1,w3,w8],[3,24,22,7,36,34,66,10,48,72,28,86,64]),([w35,w11,w2,w0,w9],[22,4,7,1,8,21,17,15,26,65,12,27,10,88,67,73]),([w42,w4,w0,w1,w3,w22],[3,22,34,8,18,13,1,7,2,9,29,16,32,19,6,64,68])]
noncomputable def s12_G5x21:=[([w2,w0,w7,w27,w3],[1,6,15,3,21,5,8,4,17,95,19,100,84,0]),([w2,w4,w0,w7,w27,w3],[5,38,1,17,4,84,63,8,21,64,65,0]),([w146,w4,w0,w1,w3,w52],[16,22,19,13,8,6,7,2,11,9,12,27,30,23,63,77]),([w19,w4,w0,w1,w3,w52],[16,22,7,13,8,35,2,9,32,28,12,3,23,63,67,96,0]),([w11,w2,w29,w7,w1,w3],[20,5,11,8,3,10,14,6,13,17,1,2,4,21,66,69,0]),([w11,w2,w0,w7,w10,w3],[5,15,21,6,1,3,63,9,30,19,95,0]),([w84,w2,w0,w1,w3,w24],[4,6,5,12,9,26,22,20,53,11,7,30,65,70,83,71,67])]
noncomputable def s12_G5x22:=[([w14,w12,w0,w1,w3],[101,18,10,2,1,11,4,14,3,13,9,76,0]),([w2,w0,w7,w1,w27,w3],[5,10,17,8,4,1,2,11,19,3,63,65,73,0]),([w12,w0,w1,w3,w20],[82,15,2,3,1,12,40,10,18,14,68,64,0]),([w2,w4,w0,w1,w3,w75],[5,19,13,1,8,6,4,18,2,9,20,28,12,3,17,77,71]),([w2,w4,w0,w1,w3,w57],[5,19,3,8,1,4,13,2,18,9,20,28,6,110]),([w117,w4,w0,w1,w3,w22],[3,22,7,8,13,1,4,9,29,18,14,32,12,23,64,77]),([w2,w0,w48,w1,w9,w3],[1,10,5,15,20,24,7,2,70,8,27,25,63,64,0]),([w2,w106,w50,w0,w1,w3],[4,3,6,22,19,18,30,1,8,5,9,67,7,71]),([w63,w2,w0,w9,w3],[64,1,7,5,15,3,26,4,12,30,67,6,10,21,63,65,0]),([w67,w19,w4,w0,w1,w3],[7,3,22,51,35,13,16,1,8,12,64,24,32,66,0])]
noncomputable def s12_G5x23:=[([w2,w50,w0,w1,w3,w24],[19,12,6,22,8,9,13,26,5,7,27,3,17,77,71]),([w2,w29,w7,w1,w3,w22],[3,5,8,18,82,13,1,66,9,29,20,6]),([w21,w0,w7,w1,w3,w6],[5,4,16,1,11,8,15,10,13,14,19,6,27,3,17]),([w12,w0,w1,w3,w22],[3,82,9,1,2,11,10,4,18,14,16,12,6,106,0]),([w34,w2,w0,w1,w3,w22],[13,5,3,1,11,8,7,29,2,16,14,4,10,18,25,82,64]),([w2,w0,w1,w44,w10,w3],[5,11,17,9,1,14,2,16,33,3,8,6,65,63,0]),([w2,w4,w0,w1,w3,w98],[22,8,13,7,1,12,65,2,9,18,32,6,70,64,0])]
noncomputable def s12_G5x24:=[([w15,w2,w0,w9,w3,w24],[4,12,9,2,6,8,53,26,7,20,65,67,68,83,0]),([w34,w21,w4,w0,w1,w3],[13,22,16,4,3,1,19,18,8,7,6,2,15,45,36,64,0]),([w14,w2,w0,w9,w3],[2,4,6,9,3,1,63,5,18,10,13,65,93,44,67,64,0]),([w2,w0,w107,w1,w9,w3],[1,6,5,15,20,9,7,2,70,8,27,25,63,64,0]),([w11,w2,w4,w29,w38,w3],[20,12,22,19,8,21,63,14,6,13,69,66,0]),([w59,w2,w7,w1,w3,w22],[1,3,13,2,8,11,18,64,10,9,74,0]),([w12,w4,w0,w1,w3,w22],[24,22,4,3,18,86,2,14,32,12,6,64,0]),([w2,w0,w7,w1,w44,w3],[5,3,15,1,14,11,17,16,8,6,63,64,0]),([w11,w2,w0,w248,w9,w3],[7,5,4,1,8,64,22,9,6,65]),([w2,w0,w1,w9,w51,w3],[1,10,17,15,20,5,9,65,2,67,68,64,102,63,0]),([w19,w4,w0,w1,w3,w6],[22,16,12,8,7,2,13,37,9,32,3,96,63,0]),([w146,w4,w0,w1,w3,w6],[22,16,12,8,19,2,6,13,11,9,7,27,30,23,63])]
noncomputable def s12_G5x25:=[([w14,w2,w0,w1,w70,w3],[5,4,13,18,14,3,1,2,11,8,25,6,101,78,0]),([w12,w4,w0,w26,w1,w3],[22,14,4,3,1,24,6,2,12,26,39,31,18,66,68,64]),([w11,w2,w0,w82,w3],[64,7,1,5,14,9,26,11,63,72,12,6,21,67,65]),([w140,w2,w0,w1,w9,w3],[5,4,6,1,7,9,8,2,11,20,3,27,25,63,70,0]),([w35,w11,w2,w0,w9,w3],[22,4,7,1,8,64,88,65]),([w2,w4,w0,w107,w1,w3],[20,1,2,6,33,3,64,8,9,29,28,75,0]),([w11,w2,w50,w0,w9,w3],[7,14,12,1,22,9,6,26,67,72,5,4,21]),([w16,w12,w0,w7,w1,w3],[3,1,2,15,11,6,14,10,8,25,116,69,85,0]),([w35,w2,w0,w7,w1,w3],[5,13,4,8,17,2,1,65,20,6,11,9,21,63,74,70,0])]
noncomputable def s12_G5x26:=[([w2,w29,w26,w7,w1,w3],[3,15,5,11,20,23,14,6,1,8,10,29,66,69]),([w37,w0,w1,w10,w3],[10,76,17,5,1,11,2,4,9,14,12,30,78,85,0]),([w139,w2,w0,w1,w10,w3],[5,10,4,9,1,14,8,17,2,16,11,12,6,3,27,25,76,78,0]),([w37,w4,w0,w1,w10,w3],[6,2,19,33,17,4,1,24,18,14,12,31,30,65,77]),([w2,w43,w1,w3,w8],[5,15,3,7,10,4,63,1,68,73,69,94,0]),([w34,w2,w0,w26,w7,w1],[5,15,3,1,23,6,4,29,16,14,10,18,12,25,74,0]),([w23,w19,w0,w1,w3,w8],[22,16,3,8,13,7,10,9,32,28,12,26,63,67,0]),([w2,w4,w0,w1,w170,w3],[20,5,4,6,1,19,18,2,13,8,28,3,74,0])]
noncomputable def s12_G5x27:=[([w2,w29,w7,w1,w10,w3],[6,5,11,10,17,78,2,76,1,3,0]),([w11,w2,w0,w29,w9,w3],[20,15,26,12,22,14,6,67,9,1,10,21,79,68,0]),([w12,w0,w1,w10,w3],[10,76,17,5,1,11,2,4,9,14,12,3,78,85,0]),([w34,w2,w0,w1,w10,w3],[5,10,18,14,4,9,2,11,78,8,6,1,16,12,3,25,76,0]),([w40,w21,w0,w7,w1,w3],[3,41,4,16,2,13,18,68,8,11,36,24,45,66,0]),([w101,w2,w0,w43,w1,w3],[3,5,15,1,4,8,6,10,64,25,63,0])]
noncomputable def s12_G5x28:=[([w14,w21,w0,w7,w1,w3],[6,5,18,11,2,4,1,15,19,3,10,52,67,85,0]),([w12,w7,w1,w3,w8],[3,15,2,14,10,4,1,69,11,68,66,99,86,0]),([w34,w2,w7,w1,w3,w8],[13,5,3,14,1,15,4,7,16,10,12,18,92,66,69,0]),([w49,w2,w0,w7,w1,w3],[5,13,4,8,1,17,63,6,2,19,11,9,25,65,73,95,0]),([w99,w2,w0,w7,w1,w3],[5,3,1,11,8,4,10,17,18,2,19,9,70,95,0]),([w16,w2,w0,w7,w97,w3],[1,4,15,3,5,8,6,27,7,25,63,65,70,95,0]),([w14,w2,w4,w1,w3,w8],[5,7,3,31,4,2,19,36,63,24,1,73,93,0])]
noncomputable def s12_G5x29:=[([w12,w4,w7,w1,w3,w8],[3,24,2,4,36,1,68,66,10,48,31,69,0]),([w11,w84,w2,w0,w9,w3],[12,9,6,4,26,14,67,7,22,65,64,0]),([w78,w31,w2,w0,w1,w3],[5,7,6,15,12,41,20,9,8,33,65,16,4,2]),([w35,w66,w2,w0,w1,w9],[5,4,9,12,2,15,1,8,70,6,10,28,64]),([w11,w31,w2,w4,w0,w3],[5,1,24,6,7,65,12,38,63,4,0]),([w196,w2,w4,w0,w1,w3],[20,5,19,6,1,3,18,70,8,13,2,11,9,28,75]),([w2,w4,w0,w167,w1,w3],[20,5,13,1,6,19,70,2,8,15,10,28,3,27,63,0])]
noncomputable def s12_G5x30:=[([w31,w2,w7,w1,w10,w3],[1,6,17,2,63,11,10,0]),([w11,w12,w4,w0,w1,w3],[1,14,12,2,3,6,40,13,17,26,31,21,68,66,67,0]),([w12,w4,w0,w1,w10,w3],[18,2,4,24,17,1,108,14,12,31,3,6,65,67]),([w2,w0,w1,w82,w3,w264],[1,11,5,7,9,12,6,65,2,64]),([w195,w2,w0,w1,w82,w3],[7,5,11,1,9,6,65,2,83,72,68,64]),([w67,w2,w0,w1,w9,w3],[5,4,38,1,24,7,20,70,8,2,39,27,25,63,64,0]),([w33,w2,w4,w0,w9,w3],[24,5,1,19,6,7,38,3,64,11,63,67,0])]
noncomputable def s12_G5x31:=[([w34,w12,w0,w7,w1,w3],[3,10,18,15,1,2,13,6,16,12,14,25,82,0]),([w139,w2,w0,w7,w1,w3],[5,3,10,6,1,14,8,13,17,16,2,12,11,4,9,21,66,69,0]),([w99,w14,w2,w0,w1,w3],[1,4,2,11,6,5,17,18,9,8,25,10,73,0]),([w16,w14,w2,w0,w1,w3],[1,2,4,8,3,6,11,63,29,9,25,17,73,65,0]),([w34,w159,w0,w7,w1,w3],[13,5,15,10,18,1,14,23,16,3,25,66,82,64,0]),([w34,w2,w48,w7,w1,w3],[13,5,3,1,14,10,18,15,7,16,25,64,74,0]),([w2,w47,w7,w1,w3],[5,20,15,3,6,4,10,7,63,14,1,69,74,0]),([w16,w34,w2,w4,w0,w1],[1,3,5,18,4,24,23,6,64,21,8,7,39,0]),([w2,w4,w47,w7,w1,w3],[22,4,6,3,33,38,64,7,1,63,15,69,0]),([w2,w4,w0,w128,w1,w3],[22,6,3,4,18,8,1,64,2,20,15,39,28,13,77,71,80]),([w31,w2,w0,w1,w3,w24],[1,5,9,6,15,7,12,65,4,20,2,0]),([w2,w0,w108,w9,w3],[70,33,7,1,5,15,20,26,4,12,67,6,10,68,63,65]),([w31,w2,w0,w1,w3,w20],[1,15,5,29,9,7,12,65,4,2,70,64,0]),([w207,w2,w4,w0,w1,w3],[13,5,1,4,18,19,24,6,8,28])]
noncomputable def s12_G5x32:=[([w63,w2,w50,w0,w1,w3],[4,6,22,19,2,3,26,30,67,12,9,5,7,21,71,74]),([w111,w2,w4,w0,w3,w6],[20,12,1,8,2,7,67,4,14,71]),([w11,w2,w0,w7,w3,w6],[1,5,14,8,11,63,15,10,4,64]),([w14,w12,w4,w0,w1,w3],[6,2,4,18,93,65,24,50,40,31,66,0]),([w16,w40,w2,w0,w1,w3],[3,41,7,2,11,13,6,1,81,70,0]),([w2,w4,w0,w26,w1,w22],[22,24,4,29,1,64,6,23,2,10,8,20,36,7,39,0]),([w2,w1,w9,w10,w3,w8],[2,10,11,5,7,63,1,32,65,70,0]),([w31,w2,w0,w1,w3,w98],[1,2,9,7,12,15,6,65,73,0]),([w31,w40,w2,w0,w1,w3],[5,33,18,24,7,12,41,8,65,4,2,38,73,72,68]),([w2,w4,w0,w165,w1,w3],[22,13,8,35,17,33,1,65,4,9,25,63]),([w2,w4,w0,w244,w1,w3],[22,8,6,33,3,1,18,4,64,20,15,28,77,71])]
noncomputable def s12_G5x33:=[([w78,w15,w2,w0,w9,w3],[7,12,20,6,14,9,26,67,68,8,4,25,65,109]),([w14,w34,w2,w0,w1,w3],[5,4,18,10,13,2,11,3,8,15,6,1,101,78,0]),([w16,w2,w0,w7,w1,w22],[1,3,2,18,10,8,6,23,4,29,7,11,9,25,74,0]),([w31,w2,w0,w243,w1,w3],[1,15,2,9,6,7,12,41,65,4,8]),([w19,w0,w1,w9,w3,w8],[2,9,16,8,7,10,63,15,28,12,3,26,96,67,0]),([w2,w4,w236,w0,w1,w3],[5,19,3,24,6,4,1,18,20,28,77,71])]
noncomputable def s12_G5x34:=[([w2,w26,w7,w1,w8],[5,3,15,20,31,4,23,10,1,2,11,7,18,66,63,97,87,0]),([w2,w0,w7,w1,w70,w3],[5,3,14,11,18,13,1,16,2,12,4,25,6,69,81,66,63,0]),([w16,w2,w0,w26,w1,w3],[5,4,3,1,14,6,8,12,29,2,11,9,25,17,104,0]),([w2,w0,w7,w1,w168,w3],[5,10,18,14,4,2,11,1,16,6,13,8,64,63,0]),([w2,w7,w1,w9,w3,w8],[7,5,15,10,11,2,63,1,65,68,70,64,0]),([w2,w4,w26,w7,w1,w8],[22,24,3,23,4,10,48,28,31,20,7,18,64,69,66]),([w2,w0,w1,w9,w3,w178],[1,11,5,7,9,6,65,12,64,68,70,0]),([w37,w0,w1,w9,w10,w3],[10,17,2,1,4,11,54,12,33,65,67,69,0]),([w2,w0,w165,w1,w9,w3],[5,10,17,1,15,9,11,65,2,13,63])]
noncomputable def s12_G5x35:=[([w2,w1,w10,w3,w8],[2,9,7,10,11,1,63,73,76,79,3,69,65,0]),([w61,w0,w7,w1,w10,w3],[10,17,5,11,78,2,1,19,3,76,0]),([w2,w48,w7,w1,w3],[1,20,3,15,18,4,2,10,7,14,69,11,0]),([w200,w2,w0,w7,w1,w3],[13,10,6,15,5,1,8,16,14,12,27,66,69,0]),([w16,w2,w0,w7,w1,w20],[5,3,6,15,18,10,1,8,11,25,64,72,0]),([w2,w4,w1,w10,w3,w8],[5,32,31,4,2,19,7,36,63,1,9,3,73,69,108]),([w11,w31,w2,w0,w3],[5,1,9,6,8,7,12,14,63,26,65,4,79,0]),([w94,w0,w43,w1,w3],[101,10,15,2,1,6,3,4,14,72,85,0]),([w203,w2,w0,w43,w1,w3],[13,5,15,10,18,1,14,6,16,25,81,72,68,64]),([w35,w66,w2,w4,w0,w1],[1,8,13,2,4,12,64,6,70,28,9,19])]
noncomputable def s12_G5x36:=[([w34,w150,w0,w7,w1,w3],[13,15,5,10,18,1,14,8,6,16,25,69,64,0]),([w16,w21,w4,w0,w1,w3],[3,22,7,8,1,4,6,18,2,15,45,39,17,69,68,67,64,0]),([w19,w4,w7,w1,w3,w8],[3,24,22,7,36,69,2,10,48,68,28,12,64,75,66,0]),([w91,w2,w4,w0,w1,w3],[8,18,22,4,6,19,2,1,20,13,5,3,28,74,0]),([w21,w0,w7,w1,w10,w3],[10,17,5,4,2,11,1,19,78,3,85,0]),([w14,w2,w1,w3,w8],[2,1,11,10,7,30,13,4,63,70,9,69,94,105,0]),([w12,w0,w7,w1,w9,w3],[10,17,2,1,4,15,76,9,14,68,67,65,0]),([w11,w31,w2,w0,w9,w3],[5,1,9,6,65,7,12,4,63,0]),([w140,w2,w4,w0,w1,w3],[5,4,6,1,3,20,19,18,8,13,2,9,28,75,73]),([w19,w4,w1,w38,w3,w8],[16,22,32,7,8,31,69,2,15,96,28,12,63,67,0]),([w206,w2,w4,w0,w1,w3],[3,5,1,4,6,20,64,8,13,2,9,29,39,28,21,75])]
noncomputable def s12_G5x37:=[([w14,w2,w0,w7,w10,w3],[2,6,1,10,4,11,3,63,21,27,30,19,17,0]),([w120,w0,w7,w1,w3,w22],[3,1,2,10,8,18,13,7,11,4,9,29,16,6,82,0]),([w2,w0,w126,w7,w1,w3],[5,3,10,6,1,11,8,2,64,4,9,21,95,63,0]),([w12,w4,w0,w1,w3,w6],[2,14,4,1,40,6,13,12,9,26,31,27,3,17,70,67,68,0]),([w16,w40,w2,w0,w7,w1],[5,24,23,4,18,25,6,1,3,10,38,8,45,64,11,0]),([w11,w19,w4,w0,w1,w3],[8,7,2,16,12,3,37,63,13,23,21,0]),([w19,w4,w0,w1,w3,w22],[3,22,7,8,13,1,51,35,9,16,32,12,23,64,72,0]),([w79,w4,w0,w47,w1,w3],[16,3,35,22,33,8,6,7,2,15,12,63,77,0])]
noncomputable def s12_G5x38:=[([w21,w0,w26,w7,w1,w3],[3,15,5,1,11,6,14,19,8,10,29,16,66,72,0]),([w2,w0,w1,w110,w3,w24],[12,7,22,6,9,8,1,2,11,13,27,30,70,65,67,71]),([w35,w2,w0,w1,w10,w3],[22,4,17,9,1,8,65,20,6,2,11,13,21,63,90,70,0]),([w2,w4,w0,w1,w51,w3],[20,1,3,17,24,5,64,10,32,31,63,77,71,65,0]),([w2,w4,w0,w1,w258,w3],[20,5,6,1,13,18,19,2,11,15,8,28,3,70,74])]
noncomputable def s12_G5x39:=[([w11,w21,w0,w7,w1,w3],[1,2,4,16,8,3,10,13,17,14,19,11,6,21,66,0]),([w16,w2,w0,w7,w27,w3],[1,5,4,15,3,8,6,21,25,84,95,63,0]),([w2,w0,w1,w9,w3,w98],[1,12,5,15,8,7,6,65,2,9,13,64,0]),([w2,w29,w7,w1,w3,w6],[14,8,5,4,2,11,10,6,13,1,9,27,3,17]),([w21,w0,w7,w1,w3,w22],[3,15,10,18,34,5,1,7,29,8,16,6,82,0]),([w19,w7,w1,w3,w8],[7,3,16,15,5,10,69,2,103,75,66,68,0])]
noncomputable def s12_G5x40:=[([w11,w2,w0,w9,w3,w74],[12,14,7,20,9,4,67,26,5,21,68]),([w14,w2,w29,w7,w1,w3],[6,5,18,78,105,3,15,1,0]),([w21,w0,w7,w1,w3,w20],[3,15,2,4,10,8,5,1,68,18,29,16,66,0]),([w2,w0,w1,w9,w3,w22],[5,4,9,8,1,7,29,2,67,11,27,20,6,64,68,0]),([w2,w0,w1,w9,w3,w75],[5,4,6,1,7,9,2,11,12,13,27,8,20,17,67,68,0]),([w66,w42,w4,w1,w3,w8],[16,3,8,13,22,69,2,9,75,64])]
noncomputable def s12_G5x41:=[([w215,w4,w0,w1,w3],[14,5,12,13,66,3,2,8,68,19,7,67,20,4,9]),([w49,w2,w0,w1,w10,w3],[1,2,4,9,17,8,6,11,7,13,25,63,65,73,0]),([w16,w2,w0,w1,w10,w3],[1,2,4,9,6,17,29,8,11,7,3,63,65,70,89,0]),([w2,w4,w48,w1,w38,w3],[20,5,19,18,1,32,67,2,11,15,25,3,21,28,64,69,0]),([w33,w19,w4,w0,w1,w3],[8,7,37,2,16,3,63,12,13,23,35,55,66,0]),([w11,w79,w4,w0,w1,w3],[8,7,2,16,12,3,6,63,42,23,21,0]),([w16,w2,w7,w1,w3,w8],[3,5,4,7,1,13,104,10,2,9,73,63,0]),([w11,w2,w0,w9,w110,w3],[12,7,9,6,14,1,22,67,72,4,21,65,64,0]),([w138,w2,w0,w1,w9,w3],[12,22,17,11,9,8,14,7,1,2,68,67,72,0]),([w33,w2,w0,w9,w3],[2,7,20,9,6,1,11,8,63,5,14,26,67,68,0]),([w11,w2,w158,w0,w9,w3],[7,14,4,1,6,20,9,67,12,21,64,68])]
noncomputable def s12_D5:=(BN (BN (BN (BN (BN (BL s12_G5x0) (BL s12_G5x1)) (BN (BN (BL s12_G5x2) (BL s12_G5x3)) (BL s12_G5x4))) (BN (BN (BL s12_G5x5) (BN (BL s12_G5x6) (BL s12_G5x7))) (BN (BL s12_G5x8) (BL s12_G5x9)))) (BN (BN (BN (BN (BL s12_G5x10) (BL s12_G5x11)) (BN (BL s12_G5x12) (BL s12_G5x13))) (BN (BN (BL s12_G5x14) (BL s12_G5x15)) (BL s12_G5x16))) (BN (BN (BL s12_G5x17) (BL s12_G5x18)) (BN (BL s12_G5x19) (BL s12_G5x20))))) (BN (BN (BN (BN (BL s12_G5x21) (BL s12_G5x22)) (BN (BL s12_G5x23) (BL s12_G5x24))) (BN (BN (BL s12_G5x25) (BL s12_G5x26)) (BN (BN (BL s12_G5x27) (BL s12_G5x28)) (BN (BL s12_G5x29) (BL s12_G5x30))))) (BN (BN (BN (BN (BL s12_G5x31) (BL s12_G5x32)) (BN (BL s12_G5x33) (BL s12_G5x34))) (BN (BL s12_G5x35) (BL s12_G5x36))) (BN (BN (BN (BL s12_G5x37) (BL s12_G5x38)) (BL s12_G5x39)) (BN (BL s12_G5x40) (BL s12_G5x41))))))
set_option maxHeartbeats 0 in theorem s12_C5x0 : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x1 : K true s12_T s12_t 4 s12_D4 s12_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x2 : K true s12_T s12_t 4 s12_D4 s12_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x3 : K true s12_T s12_t 4 s12_D4 s12_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x4 : K true s12_T s12_t 4 s12_D4 s12_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x5 : K true s12_T s12_t 4 s12_D4 s12_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x6 : K true s12_T s12_t 4 s12_D4 s12_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x7 : K true s12_T s12_t 4 s12_D4 s12_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x8 : K true s12_T s12_t 4 s12_D4 s12_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x9 : K true s12_T s12_t 4 s12_D4 s12_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x10 : K true s12_T s12_t 4 s12_D4 s12_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x11 : K true s12_T s12_t 4 s12_D4 s12_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x12 : K true s12_T s12_t 4 s12_D4 s12_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x13 : K true s12_T s12_t 4 s12_D4 s12_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x14 : K true s12_T s12_t 4 s12_D4 s12_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x15 : K true s12_T s12_t 4 s12_D4 s12_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x16 : K true s12_T s12_t 4 s12_D4 s12_G5x16 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x17 : K true s12_T s12_t 4 s12_D4 s12_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x18 : K true s12_T s12_t 4 s12_D4 s12_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x19 : K true s12_T s12_t 4 s12_D4 s12_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x20 : K true s12_T s12_t 4 s12_D4 s12_G5x20 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x21 : K true s12_T s12_t 4 s12_D4 s12_G5x21 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x22 : K true s12_T s12_t 4 s12_D4 s12_G5x22 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x23 : K true s12_T s12_t 4 s12_D4 s12_G5x23 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x24 : K true s12_T s12_t 4 s12_D4 s12_G5x24 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x25 : K true s12_T s12_t 4 s12_D4 s12_G5x25 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x26 : K true s12_T s12_t 4 s12_D4 s12_G5x26 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x27 : K true s12_T s12_t 4 s12_D4 s12_G5x27 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x28 : K true s12_T s12_t 4 s12_D4 s12_G5x28 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x29 : K true s12_T s12_t 4 s12_D4 s12_G5x29 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x30 : K true s12_T s12_t 4 s12_D4 s12_G5x30 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x31 : K true s12_T s12_t 4 s12_D4 s12_G5x31 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x32 : K true s12_T s12_t 4 s12_D4 s12_G5x32 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x33 : K true s12_T s12_t 4 s12_D4 s12_G5x33 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x34 : K true s12_T s12_t 4 s12_D4 s12_G5x34 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x35 : K true s12_T s12_t 4 s12_D4 s12_G5x35 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x36 : K true s12_T s12_t 4 s12_D4 s12_G5x36 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x37 : K true s12_T s12_t 4 s12_D4 s12_G5x37 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x38 : K true s12_T s12_t 4 s12_D4 s12_G5x38 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x39 : K true s12_T s12_t 4 s12_D4 s12_G5x39 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x40 : K true s12_T s12_t 4 s12_D4 s12_G5x40 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x41 : K true s12_T s12_t 4 s12_D4 s12_G5x41 = true := rfl
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LN (LN (LN (LN (LN (LL s12_B s12_W s12_I4 s12_C5x0) (LL s12_B s12_W s12_I4 s12_C5x1)) (LN (LN (LL s12_B s12_W s12_I4 s12_C5x2) (LL s12_B s12_W s12_I4 s12_C5x3)) (LL s12_B s12_W s12_I4 s12_C5x4))) (LN (LN (LL s12_B s12_W s12_I4 s12_C5x5) (LN (LL s12_B s12_W s12_I4 s12_C5x6) (LL s12_B s12_W s12_I4 s12_C5x7))) (LN (LL s12_B s12_W s12_I4 s12_C5x8) (LL s12_B s12_W s12_I4 s12_C5x9)))) (LN (LN (LN (LN (LL s12_B s12_W s12_I4 s12_C5x10) (LL s12_B s12_W s12_I4 s12_C5x11)) (LN (LL s12_B s12_W s12_I4 s12_C5x12) (LL s12_B s12_W s12_I4 s12_C5x13))) (LN (LN (LL s12_B s12_W s12_I4 s12_C5x14) (LL s12_B s12_W s12_I4 s12_C5x15)) (LL s12_B s12_W s12_I4 s12_C5x16))) (LN (LN (LL s12_B s12_W s12_I4 s12_C5x17) (LL s12_B s12_W s12_I4 s12_C5x18)) (LN (LL s12_B s12_W s12_I4 s12_C5x19) (LL s12_B s12_W s12_I4 s12_C5x20))))) (LN (LN (LN (LN (LL s12_B s12_W s12_I4 s12_C5x21) (LL s12_B s12_W s12_I4 s12_C5x22)) (LN (LL s12_B s12_W s12_I4 s12_C5x23) (LL s12_B s12_W s12_I4 s12_C5x24))) (LN (LN (LL s12_B s12_W s12_I4 s12_C5x25) (LL s12_B s12_W s12_I4 s12_C5x26)) (LN (LN (LL s12_B s12_W s12_I4 s12_C5x27) (LL s12_B s12_W s12_I4 s12_C5x28)) (LN (LL s12_B s12_W s12_I4 s12_C5x29) (LL s12_B s12_W s12_I4 s12_C5x30))))) (LN (LN (LN (LN (LL s12_B s12_W s12_I4 s12_C5x31) (LL s12_B s12_W s12_I4 s12_C5x32)) (LN (LL s12_B s12_W s12_I4 s12_C5x33) (LL s12_B s12_W s12_I4 s12_C5x34))) (LN (LL s12_B s12_W s12_I4 s12_C5x35) (LL s12_B s12_W s12_I4 s12_C5x36))) (LN (LN (LN (LL s12_B s12_W s12_I4 s12_C5x37) (LL s12_B s12_W s12_I4 s12_C5x38)) (LL s12_B s12_W s12_I4 s12_C5x39)) (LN (LL s12_B s12_W s12_I4 s12_C5x40) (LL s12_B s12_W s12_I4 s12_C5x41))))))
noncomputable def s12_G6x0:=[([w2,w4,w29,w1,w38,w3],[108,63,6,20,66,39,8,69,12,0]),([w2,w4,w29,w1,w3,w8],[86,3,20,24,66,8,31,63,69,0]),([w15,w2,w0,w9,w3],[79,12,23,4,6,15,2,7,20,8,74,80,71,0]),([w2,w0,w7,w1,w3,w20],[1,3,15,8,4,5,18,10,91,68,2,64,40,29,72,87,63,0]),([w11,w2,w4,w0,w7,w1,w3],[22,6,3,40,1,38,64,63,13,2,4,36,74,67,0]),([w33,w2,w4,w0,w1,w3,w8],[20,5,7,35,8,2,3,63,13,1,70,0]),([w2,w4,w0,w1,w130,w3],[72,73,8,7,13,5,66,2,23,19,67,12,4,71,0]),([w2,w4,w246,w1,w3],[72,66,31,67,5,2,4,8,20,58,9,19,13,75,73]),([w2,w4,w0,w1,w173,w3],[67,69,68,4,8,20,7,13,19,6,73,0]),([w189,w2,w4,w0,w1,w3],[64,1,63,8,14,4,2,30,37,7,13,12,3,6,15,19,31,77,71])]
noncomputable def s12_G6x1:=[([w116,w2,w0,w1,w9,w3],[76,7,67,11,8,26,23,5,1,68,2,9,109,65,0]),([w2,w0,w7,w1,w10,w3],[5,10,17,63,15,4,1,79,76,2,19,11,3,66,69,90,0]),([w2,w0,w26,w7,w1,w3],[1,3,15,2,4,6,20,92,23,14,12,11,8,10,29,66,69,63,74,121,97,87,0]),([w2,w0,w7,w1,w3,w22],[1,3,15,18,2,10,8,4,11,91,82,66,7,29,6,87,63,69,81,97,0]),([w2,w4,w0,w7,w1,w10,w3],[5,18,24,17,1,4,63,90,2,36,6,3,66,69,65,0]),([w2,w4,w0,w26,w7,w1,w3],[22,24,3,4,1,6,64,97,20,39,18,74,0]),([w2,w4,w0,w7,w1,w3,w22],[5,24,3,1,18,4,81,8,39,6,87,66,69,64,0]),([w11,w2,w4,w0,w1,w3,w8],[8,5,7,1,20,3,63,35,13,2,73,67,0]),([w204,w2,w4,w0,w1,w3],[70,8,1,13,5,37,33,12,4,35,14,24,38,63,19,77,71,74,0]),([w12,w4,w0,w1,w3],[69,68,4,2,1,14,3,13,40,17,6,9,26,31,85,74,0]),([w34,w2,w4,w0,w1,w3],[64,13,1,4,14,2,51,19,87,30,18,8,7,70,6,20,12,15,25,36,77,71]),([w2,w4,w163,w0,w1,w3],[64,1,4,13,18,2,8,91,19,82,12,9,29,36,38,77,73,80,74,0])]
noncomputable def s12_G6x2:=[([w2,w29,w7,w1,w3],[66,15,10,3,69,20,6,78,8,75,0]),([w2,w0,w1,w9,w110,w3],[76,17,11,7,6,22,67,14,68,2,15,65,72,70,0]),([w23,w66,w2,w0,w1,w3],[64,1,13,63,8,4,10,12,30,73,9,7,11,94,69,68]),([w42,w4,w0,w1,w3,w8],[66,24,3,16,35,8,22,7,5,43,112,2,32,34,75,69,72,0])]
noncomputable def s12_G6x3:=[([w2,w0,w1,w9,w3,w74],[76,11,67,12,26,20,23,7,8,1,5,15,68,65,0]),([w2,w4,w0,w1,w3,w8,w22],[5,3,8,13,1,7,43,2,9,10,20,32,28,64,18,66,69,81,97,0]),([w21,w4,w0,w7,w1,w3],[66,24,3,18,6,2,1,40,72,4,69,78,36,0]),([w31,w2,w0,w1,w9,w3],[65,6,1,2,9,12,7,15,63,76,4,79,33,70,0]),([w2,w4,w0,w1,w3,w6,w24],[5,12,1,8,19,13,6,70,2,4,9,7,27,64,65]),([w11,w2,w4,w0,w3,w6],[70,1,8,7,5,64,42,67,12,37,30,33,14,4,35,0]),([w2,w4,w0,w1,w3,w20,w6],[22,4,19,8,1,13,64,7,70,2,9,65,83])]
noncomputable def s12_G6x4:=[([w14,w2,w0,w7,w1,w3],[2,6,63,10,4,1,11,18,3,101,78,15,19,13,102,0]),([w35,w2,w0,w1,w9,w3],[65,2,11,1,9,17,8,7,12,23,6,15,13,25,67,70,68,63,74,88,0]),([w2,w4,w0,w1,w3,w20,w8],[22,3,8,7,13,64,1,2,9,10,43,32,35,18,72,68,73,81,75,0]),([w40,w2,w4,w0,w48,w1,w3],[41,13,1,24,18,43,20,7,73,35,25,32,75,74,0]),([w40,w2,w0,w7,w1,w3],[41,13,4,14,18,2,24,87,68,3,11,38,72,8,16,36,25,63,91,0]),([w2,w0,w1,w82,w3],[63,2,6,12,20,11,68,5,1,8,7,72,65,9,0]),([w2,w4,w0,w1,w44,w3],[64,1,46,14,4,2,3,23,12,65,20,17,28,6,75,71,77,80,74,0]),([w2,w4,w0,w1,w38,w3,w20],[5,1,33,19,8,18,40,38,2,15,29,32,36,3,63,70,64,65,0]),([w11,w2,w4,w0,w38,w3],[63,5,1,20,33,21,8,30,40,38,46,14,19,67,0])]
noncomputable def s12_G6x5:=[([w14,w2,w4,w0,w7,w1,w3],[6,5,18,40,2,63,4,24,1,102,36,0]),([w2,w4,w0,w1,w3,w20,w24],[22,4,12,13,18,8,64,1,2,9,29,70,19,7,65,72,68]),([w19,w4,w0,w1,w3],[69,68,22,8,7,13,3,16,12,23,37,2,9,32,75,96,0]),([w2,w4,w0,w1,w3,w8,w52],[20,5,13,8,1,7,63,35,2,9,32,3,70,66,69,0]),([w21,w0,w7,w1,w3],[66,10,15,3,16,2,1,6,78,11,8,69,72,0]),([w84,w2,w0,w1,w9,w3],[76,6,65,11,7,67,22,68,9,14,74,70,0]),([w35,w2,w4,w0,w1,w3],[65,2,4,42,8,1,17,7,12,23,33,83,13,9,25,21,80,77,71,75,70,64,0]),([w40,w2,w0,w1,w3,w20],[64,41,7,13,33,70,1,68,8,18,20,43,0]),([w66,w2,w0,w1,w9,w3],[70,1,8,9,5,12,4,10,15,63,7,2,79,64,69,68,65,0]),([w2,w0,w29,w1,w9,w3],[76,17,10,67,12,20,79,15,8,1,68,0]),([w66,w2,w4,w0,w1,w9,w3],[22,24,4,35,12,64,1,70,7,2,10,19,65,63,66,69,0])]
noncomputable def s12_G6x6:=[([w15,w4,w0,w1,w3,w74],[67,68,4,14,23,3,66,12,8,20,7,13,1,5,19,73,0]),([w16,w2,w4,w0,w1,w3],[1,8,3,4,5,6,7,97,104,2,17,89,40,13,80,18,9,25,77,81,123,0]),([w31,w2,w4,w0,w1,w3],[65,6,2,1,33,24,12,7,63,18,76,4,79,73,0]),([w59,w2,w4,w0,w1,w3],[64,1,13,8,2,18,35,19,12,91,82,4,9,77,73,80,0]),([w2,w4,w0,w1,w3,w6,w52],[20,5,1,19,8,13,7,63,2,11,9,6,70,67,0]),([w2,w4,w0,w1,w3,w20,w22],[22,3,4,13,8,1,7,64,2,9,29,18,32,35,104,72,68,0]),([w2,w4,w0,w1,w249,w3],[70,2,8,19,37,63,14,42,38,4,24,64,12,13,31,77,71,0]),([w66,w2,w4,w1,w3,w8],[64,1,13,8,70,69,20,3,66,2,34,12,9,0]),([w2,w50,w0,w1,w9,w3],[76,6,4,72,17,12,9,19,7,14,74,67,0]),([w2,w4,w0,w1,w3,w259],[72,12,13,14,2,3,1,19,66,67,8,20,7,4,9]),([w2,w4,w0,w1,w3,w8,w6],[20,5,1,13,8,7,63,35,2,9,32,70,67,73,0])]
noncomputable def s12_G6x7:=[([w11,w2,w4,w0,w47,w1,w3],[1,8,2,20,3,7,6,63,64,33,67,0]),([w67,w2,w4,w0,w1,w3,w8],[13,5,1,7,3,43,35,20,24,8,81,32,28,18,64,0]),([w31,w2,w0,w1,w3],[63,2,6,1,9,20,15,8,12,7,76,65,79,4,0]),([w2,w0,w1,w44,w9,w3],[65,1,11,2,9,23,14,70,12,20,17,15,63,28,8,6,68,67,64,0]),([w111,w2,w4,w0,w1,w3],[67,68,4,7,14,3,69,20,8,19,6,0]),([w11,w2,w0,w7,w1,w3],[1,63,2,8,14,4,10,30,6,13,3,11,66,64,69,0]),([w2,w0,w7,w1,w3,w6],[63,2,14,8,10,4,6,5,15,13,1,11,12,3,66,69,83,0]),([w2,w4,w0,w7,w1,w3,w6],[5,1,13,38,4,24,6,40,83,63,36,70,67,64,0]),([w40,w2,w4,w0,w1,w38,w3],[5,33,1,19,20,18,46,38,70,8,2,11,25,36,3,69,67,63,65,74,0]),([w40,w2,w4,w0,w1,w3,w8],[13,5,7,20,3,1,64,24,8,35,43,61,32,18,69,66,92,72,68,0])]
noncomputable def s12_G6x8:=[([w16,w2,w4,w0,w7,w1,w3],[3,5,1,24,4,6,104,63,18,8,39,73,0]),([w19,w4,w0,w1,w3,w8],[69,8,3,24,16,22,7,35,2,43,96,5,75,32,12,66,68,0]),([w2,w50,w0,w1,w3,w20],[82,3,12,72,15,7,26,18,19,67,74,0]),([w2,w4,w0,w1,w3,w24],[5,4,1,13,8,6,12,18,33,35,88,7,83,9,70,64,65,77,71,75,0]),([w2,w4,w0,w1,w3,w74,w6],[14,12,19,1,42,8,67,37,20,13,4,9,7,73,71,0]),([w2,w4,w0,w1,w3,w22],[5,3,24,4,8,18,1,7,91,86,2,40,38,81,77,20,6,64,80,82,71,97,0]),([w2,w4,w1,w38,w3,w8],[63,2,20,31,40,8,39,7,5,1,69,32,36,66,65,73,0]),([w21,w4,w0,w1,w3],[66,72,67,2,1,4,8,16,7,6,15,19,13,3,74]),([w2,w0,w1,w9,w3,w8],[63,2,20,10,8,9,7,5,1,79,15,70,3,69,68,65,67,81,0]),([w2,w4,w0,w1,w9,w3,w8],[5,1,24,7,43,63,81,2,39,65,67,68,64,0]),([w14,w2,w0,w1,w3],[63,2,10,18,4,1,11,20,101,8,3,78,9,13,0])]
noncomputable def s12_G6x9:=[([w77,w116,w4,w0,w1,w3],[68,67,69,13,7,8,2,4,73,5,9,19,0]),([w40,w2,w0,w1,w9,w3],[70,41,7,46,1,11,43,20,18,68,88,2,24,25,72,63,65,0]),([w2,w4,w0,w47,w1,w3],[63,2,20,35,30,8,46,38,7,14,64,1,77,71,3,0]),([w2,w0,w1,w10,w3],[63,2,10,17,20,4,9,76,1,8,79,11,12,3,71,0]),([w2,w4,w0,w1,w10,w3],[63,2,6,4,90,24,17,1,18,76,79,31,3,65,73,108,77,71,0]),([w42,w4,w0,w1,w3],[66,72,67,22,34,8,16,7,6,75,2,9,19,13,3,74]),([w153,w4,w0,w1,w3,w74],[68,4,3,67,8,1,20,7,66,42,58,9,19,0]),([w11,w2,w4,w0,w1,w3,w74],[8,7,19,1,20,30,3,67,37,13,14,12,4,73,0]),([w11,w2,w4,w0,w9,w3],[64,1,7,5,24,37,4,30,38,67,12,72,46,35,21,63,65,0]),([w2,w7,w1,w3,w8],[5,14,3,15,7,10,4,66,69,1,63,2,11,74,81,0]),([w2,w4,w7,w1,w3,w8],[5,3,24,7,36,4,81,1,69,2,40,66,63,28,73,68,0])]
noncomputable def s12_G6x10:=[([w2,w4,w0,w26,w1,w3],[64,1,24,14,4,2,23,92,70,20,12,3,6,29,19,28,18,74,71,77]),([w53,w2,w0,w1,w3,w6],[1,63,5,14,8,12,10,19,15,83,13,6,64,4,9,7,66,69]),([w2,w4,w0,w48,w1,w3],[20,22,3,18,35,7,1,81,13,2,87,86,64,14,8,15,32,77,80,0]),([w2,w4,w0,w1,w108,w3],[70,2,19,37,18,20,83,1,12,42,35,14,4,13,8,33,64,71,77,75,0]),([w33,w2,w4,w0,w1,w3],[63,2,20,7,8,1,40,6,30,5,14,37,38,13,3,77,71,74,0]),([w11,w2,w158,w4,w0,w1,w3],[8,7,19,1,20,30,6,3,67,64,42,12,4,0]),([w16,w2,w0,w7,w1,w3],[1,3,2,15,4,6,8,97,89,17,104,63,10,11,25,66,92,91,0]),([w78,w2,w0,w1,w9,w3],[70,41,7,1,9,20,26,11,12,14,8,2,6,15,10,27,25,64,65,67,68,63,88,0])]
noncomputable def s12_G6x11:=[([w78,w2,w4,w0,w1,w3],[64,7,1,46,14,2,3,37,12,19,8,13,70,20,6,4,29,35,77,71,75,65,0]),([w67,w2,w4,w0,w1,w3],[22,3,18,4,81,24,1,5,13,14,87,2,40,38,86,8,20,77,80,0]),([w2,w0,w7,w1,w9,w3],[63,2,10,17,4,15,5,68,1,72,11,70,67,65,0]),([w11,w53,w2,w0,w1,w3],[64,1,7,63,8,14,2,30,10,13,4,12,3,6,19,69,66,0]),([w78,w2,w4,w0,w1,w9,w3],[7,22,4,6,65,1,2,19,70,29,88,64,67,68,83]),([w2,w0,w43,w1,w3],[63,2,10,6,3,15,20,68,1,4,8,72,71,0]),([w63,w2,w4,w0,w1,w3],[64,1,4,37,8,2,18,3,19,12,30,35,88,13,77,71,73,75,0]),([w2,w0,w1,w9,w10,w3],[5,10,17,63,2,4,9,1,79,76,11,65,33,70,67,90,0]),([w2,w4,w0,w1,w9,w10,w3],[22,18,4,17,19,65,63,2,6,1,31,90,67,68,102])]
noncomputable def s12_G6x12:=[([w11,w2,w4,w0,w29,w1,w3],[8,12,22,14,3,37,30,6,67,71,66,13,31,63,0]),([w12,w0,w7,w1,w3],[69,10,15,3,2,1,14,6,85,11,66,68,0]),([w34,w2,w0,w7,w1,w3],[13,5,15,18,10,4,20,1,14,3,2,11,87,66,69,8,6,25,64,63,91,92,0]),([w12,w4,w0,w7,w1,w3],[69,18,6,24,3,2,1,40,68,4,66,85,36,0]),([w14,w2,w4,w0,w1,w3],[63,2,6,4,5,18,19,3,1,101,78,24,102,31,13,73,93,0]),([w34,w2,w4,w0,w7,w1,w3],[13,22,24,35,18,4,64,6,1,20,39,91,66,69,81,0]),([w2,w4,w106,w0,w1,w3],[64,1,24,4,37,2,18,8,19,12,3,46,35,88,71,77,73,75,0]),([w2,w241,w0,w1,w3],[72,9,4,66,5,67,1,7,3,19,74,71]),([w36,w2,w4,w0,w1,w3],[70,19,37,2,18,14,42,24,20,1,4,5,12,35,8,13,33,77,71,83,75,0])]
noncomputable def s12_G6x13:=[([w2,w4,w0,w1,w3,w52],[63,2,20,6,19,8,42,5,1,7,14,37,40,24,38,13,77,71,3,74,70,0]),([w11,w2,w4,w50,w0,w1,w3],[7,14,12,22,3,6,1,30,37,67,72,13,5,4,26,19,71,0]),([w2,w4,w0,w29,w1,w3,w6],[20,22,12,37,13,2,14,8,6,63,9,32,31,42,3,66,71,67,0]),([w2,w4,w0,w1,w3,w6,w265],[14,12,2,1,8,19,4,67,6,20,9,13,7,30,70,0]),([w2,w4,w50,w0,w1,w3,w6],[4,14,22,19,6,13,1,42,37,67,5,9,26,72,7,3,71,0]),([w11,w2,w0,w9,w3],[5,1,12,8,7,14,15,26,67,64,4,63,10,74,0]),([w2,w0,w1,w9,w3,w24],[1,4,5,6,12,9,8,10,88,15,7,70,65,2,13,67,68,63,83,0]),([w2,w0,w1,w9,w3,w20],[1,12,5,9,8,29,7,88,19,10,68,64,72,2,15,63,65,70,0]),([w2,w4,w0,w1,w9,w3,w24],[22,4,18,12,24,65,1,2,9,70,19,7,6,83,67,68,64]),([w23,w2,w0,w1,w3,w8],[22,63,8,10,20,3,81,1,13,7,86,94,64,9,2,32,69,67,68,0])]
noncomputable def s12_D6:=(BN (BN (BN (BN (BL s12_G6x0) (BN (BL s12_G6x1) (BL s12_G6x2))) (BN (BL s12_G6x3) (BL s12_G6x4))) (BN (BN (BL s12_G6x5) (BL s12_G6x6)) (BL s12_G6x7))) (BN (BN (BL s12_G6x8) (BN (BL s12_G6x9) (BL s12_G6x10))) (BN (BN (BL s12_G6x11) (BL s12_G6x12)) (BL s12_G6x13))))
set_option maxHeartbeats 0 in theorem s12_C6x0 : K true s12_T s12_t 5 s12_D5 s12_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x1 : K true s12_T s12_t 5 s12_D5 s12_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x2 : K true s12_T s12_t 5 s12_D5 s12_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x3 : K true s12_T s12_t 5 s12_D5 s12_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x4 : K true s12_T s12_t 5 s12_D5 s12_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x5 : K true s12_T s12_t 5 s12_D5 s12_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x6 : K true s12_T s12_t 5 s12_D5 s12_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x7 : K true s12_T s12_t 5 s12_D5 s12_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x8 : K true s12_T s12_t 5 s12_D5 s12_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x9 : K true s12_T s12_t 5 s12_D5 s12_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x10 : K true s12_T s12_t 5 s12_D5 s12_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x11 : K true s12_T s12_t 5 s12_D5 s12_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x12 : K true s12_T s12_t 5 s12_D5 s12_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x13 : K true s12_T s12_t 5 s12_D5 s12_G6x13 = true := rfl
theorem s12_I6 : LevelNT true s12_T 6 s12_D6 := (LN (LN (LN (LN (LL s12_B s12_W s12_I5 s12_C6x0) (LN (LL s12_B s12_W s12_I5 s12_C6x1) (LL s12_B s12_W s12_I5 s12_C6x2))) (LN (LL s12_B s12_W s12_I5 s12_C6x3) (LL s12_B s12_W s12_I5 s12_C6x4))) (LN (LN (LL s12_B s12_W s12_I5 s12_C6x5) (LL s12_B s12_W s12_I5 s12_C6x6)) (LL s12_B s12_W s12_I5 s12_C6x7))) (LN (LN (LL s12_B s12_W s12_I5 s12_C6x8) (LN (LL s12_B s12_W s12_I5 s12_C6x9) (LL s12_B s12_W s12_I5 s12_C6x10))) (LN (LN (LL s12_B s12_W s12_I5 s12_C6x11) (LL s12_B s12_W s12_I5 s12_C6x12)) (LL s12_B s12_W s12_I5 s12_C6x13))))
noncomputable def s12_G7x0:=[([w15,w2,w4,w0,w1,w3],[72,12,23,14,66,80,2,8,7,6,4,19,13,3,71,0]),([w2,w4,w0,w29,w1,w3],[66,68,20,12,3,13,5,8,6,67,71,9,32,31,75,0]),([w66,w2,w4,w0,w1,w3],[5,8,13,1,75,35,64,20,24,4,69,66,3,19,63,2,43,7,12,74,70,0]),([w2,w4,w0,w1,w254,w3],[67,69,68,4,8,20,7,6,2,9,19,42,30,80,77]),([w23,w2,w0,w1,w3],[4,5,10,1,80,74,33,3,20,7,8,63,68,67,9,71,0]),([w116,w2,w4,w0,w1,w3],[68,7,13,8,69,19,3,5,67,20,37,1,2,56,4,9,70,0]),([w2,w4,w50,w0,w1,w3],[72,69,12,3,14,13,19,7,6,67,22,4,9,26,74,0]),([w60,w2,w4,w0,w1,w3],[68,66,4,24,67,30,8,20,7,22,19,74,71]),([w53,w2,w0,w1,w3],[5,3,6,1,74,19,75,20,7,68,2,13,8,63,4,9,72,71,0]),([w2,w4,w0,w1,w3,w74],[68,4,3,20,69,13,1,67,8,19,7,37,57,5,9,0]),([w2,w0,w1,w9,w3],[5,12,26,11,17,2,80,20,1,9,7,63,10,8,67,15,71,74,0]),([w2,w4,w0,w1,w9,w3],[22,4,18,74,46,35,63,12,5,17,80,67,68,1,24,7,2,65,72,0])]
noncomputable def s12_G7x1:=[([w2,w0,w7,w1,w3],[5,10,3,15,6,75,14,8,4,63,2,1,66,69,11,74,0]),([w2,w4,w0,w7,w1,w3],[22,24,18,74,75,3,6,40,69,66,1,63,2,4,36,68,0]),([w11,w2,w4,w0,w1,w3],[5,8,7,1,80,4,14,64,37,30,38,67,12,63,3,35,13,19,71,74,0]),([w2,w4,w0,w1,w3,w20],[22,4,3,74,33,18,43,19,1,64,8,68,72,2,5,91,7,88,9,20,0]),([w2,w4,w0,w1,w3,w8],[5,20,3,75,24,43,8,1,7,66,69,63,81,2,32,12,0]),([w103,w2,w4,w0,w1,w3],[69,72,8,67,4,20,7,6,5,9,19,13,3,75,71]),([w153,w2,w4,w0,w1,w3],[72,42,66,67,5,12,8,20,7,3,1,16,57,4,9,19,71,74,75,0]),([w77,w2,w4,w0,w1,w3],[72,12,30,14,66,67,1,8,7,13,5,56,4,9,19,71,0]),([w2,w4,w0,w1,w38,w3],[63,2,6,40,20,46,69,5,1,8,67,19,33,18,90,31,75,66,74,0]),([w2,w4,w0,w1,w3,w6],[5,14,12,1,80,8,7,37,42,67,70,4,83,63,13,24,38,33,35,3,71,0]),([w40,w2,w4,w0,w1,w3],[5,7,13,74,12,24,18,43,70,41,14,87,2,19,68,72,3,33,8,20,4,80,0])]
noncomputable def s12_D7:=(BN (BL s12_G7x0) (BL s12_G7x1))
set_option maxHeartbeats 0 in theorem s12_C7x0 : K true s12_T s12_t 6 s12_D6 s12_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x1 : K true s12_T s12_t 6 s12_D6 s12_G7x1 = true := rfl
theorem s12_I7 : LevelNT true s12_T 7 s12_D7 := (LN (LL s12_B s12_W s12_I6 s12_C7x0) (LL s12_B s12_W s12_I6 s12_C7x1))
noncomputable def s12_G8x0:=[([w2,w4,w0,w1,w3],[5,20,4,3,6,1,24,19,18,35,74,75,14,12,80,2,8,33,7,0])]
noncomputable def s12_D8:=(BL s12_G8x0)
theorem s12_C8x0 : K true s12_T s12_t 7 s12_D7 s12_G8x0 = true := rfl
theorem s12_I8 : LevelNT true s12_T 8 s12_D8 := (LL s12_B s12_W s12_I7 s12_C8x0)
theorem s12_L : LowN true s12_R s12_T 9 := lowSearchT s12_B s12_I8 48 (rfl)
def s13_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := []
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  intro s hs; cases hs
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s13_t : Tabs := (0,8,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (3,5)) (RL (1,2)))) (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (4,0)) (RL (3,2))))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D0 : BTree StP := BL []
theorem s13_I0 : LevelNT true s13_T 0 s13_D0 := levelEmpty
noncomputable def s13_G1x0:=[([w240,w0],[1,2]),([w2,w232],[1,3,2])]
noncomputable def s13_D1:=(BL s13_G1x0)
theorem s13_C1x0 : K true s13_T s13_t 0 s13_D0 s13_G1x0 = true := rfl
theorem s13_I1 : LevelNT true s13_T 1 s13_D1 := (LL s13_B s13_W s13_I0 s13_C1x0)
noncomputable def s13_G2x0:=[([w2,w96,w0],[1,2,3,4,6,0]),([w113,w2,w0],[1,5,3]),([w2,w50,w0],[3,4,1]),([w93,w2,w0],[3,4,7,2,0])]
noncomputable def s13_D2:=(BL s13_G2x0)
set_option maxHeartbeats 0 in theorem s13_C2x0 : K true s13_T s13_t 1 s13_D1 s13_G2x0 = true := rfl
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := (LL s13_B s13_W s13_I1 s13_C2x0)
noncomputable def s13_G3x0:=[([w2,w4,w0],[1,2,4,6,8,5,0])]
noncomputable def s13_D3:=(BL s13_G3x0)
theorem s13_C3x0 : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_C3x0)
theorem s13_L : LowN true s13_R s13_T 4 := lowSearchT s13_B s13_I3 63 (rfl)
def s14_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := []
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  intro s hs; cases hs
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s14_t : Tabs := (0,4,s14_C.map (mkCut true s14_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D1 : BTree StP := BL []
theorem s14_I1 : LevelNT true s14_T 1 s14_D1 := levelEmpty
noncomputable def s14_G2x0:=[([w2,w4,w0],[1,2,4,3])]
noncomputable def s14_D2:=(BL s14_G2x0)
theorem s14_C2x0 : K true s14_T s14_t 1 s14_D1 s14_G2x0 = true := rfl
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := (LL s14_B s14_W s14_I1 s14_C2x0)
theorem s14_L : LowN true s14_R s14_T 3 := lowSearchT s14_B s14_I2 63 (rfl)
def s15_T : Nat := 0xbf80bf80bf80bf80bf80bf80bf80bf8
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0x55555555555555555555555555555555,4,[2,1,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,3,1]),(0xcccccccccccccccccccccccccccccccc,3,[0,2,3])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s15_B s13_B s13_L rfl,mkSlice (w:=1) s15_B s1_B s1_L rfl,mkSlice (w:=0) s15_B s3_B s3_L rfl,mkSlice (w:=2) s15_B s14_B s14_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (3,[])) (RL (0,[(1,0,1)]))) (RL (0,[(3,0,1)]))) (RN (RN (RL (0,[])) (RL (0,[(0,1,2)]))) (RL (1,[(2,0,1),(1,3,2)])))) (RN (RN (RN (RL (2,[])) (RL (1,[(1,0,1)]))) (RL (1,[(2,0,1)]))) (RN (RN (RL (1,[])) (RL (1,[(2,0,2)]))) (RL (0,[(3,0,1),(3,3,2)])))))
def s15_t : Tabs := (12,15,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RL (3,2)) (RL (4,1))) (RN (RL (8,0)) (RL (11,15)))) (RN (RN (RL (4,0)) (RL (9,10))) (RN (RL (4,2)) (RL (6,2))))) (RN (RN (RN (RL (3,1)) (RL (4,12))) (RN (RL (8,12)) (RL (11,10)))) (RN (RN (RL (8,10)) (RL (8,1))) (RL (11,13))))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D2 : BTree StP := BL []
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := levelEmpty
noncomputable def s15_G3x0:=[([w2,w4,w0,w82],[1,3,4,22,8,17,16,18]),([w53,w2,w0,w82],[1,3,5,11,22,8,2,16]),([w53,w2,w0,w166],[1,23,2,7,4,9,12,17,16]),([w2,w4,w0,w166],[1,2,23,9,7,16,17,19])]
noncomputable def s15_D3:=(BL s15_G3x0)
set_option maxHeartbeats 0 in theorem s15_C3x0 : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := rfl
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LL s15_B s15_W s15_I2 s15_C3x0)
noncomputable def s15_G4x0:=[([w53,w2,w0,w1],[1,5,2,4,6,21,3,17,20,16,0]),([w2,w4,w0,w1,w38],[1,2,4,14,13,6,10,3,17]),([w53,w2,w4,w0,w1],[5,6,21,16,20,3,17,0]),([w2,w0,w7,w1],[1,5,8,7,2,4,25,17,16,3,24]),([w2,w160,w4,w0,w1],[1,13,3,2,5,12,4,26,16,19]),([w23,w2,w4,w0,w1],[15,1,6,5,27,2,16,11,18]),([w202,w2,w4,w0,w1],[2,1,4,14,3,6,9,7,10,17])]
noncomputable def s15_D4:=(BL s15_G4x0)
set_option maxHeartbeats 0 in theorem s15_C4x0 : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := rfl
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LL s15_B s15_W s15_I3 s15_C4x0)
noncomputable def s15_G5x0:=[([w2,w4,w0,w1],[18,2,3,5,1,4,6,16,10,19,17,7,0])]
noncomputable def s15_D5:=(BL s15_G5x0)
theorem s15_C5x0 : K true s15_T s15_t 4 s15_D4 s15_G5x0 = true := rfl
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := (LL s15_B s15_W s15_I4 s15_C5x0)
theorem s15_L : LowN true s15_R s15_T 6 := lowSearchT s15_B s15_I5 5 (rfl)
def s16_T : Nat := 0xabecabecabecabecabecabecabecabec
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3]),(0x33333333333333333333333333333333,3,[0,3,2])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s16_B s13_B s13_L rfl,mkSlice (w:=0) s16_B s5_B s5_L rfl,mkSlice (w:=0) s16_B s3_B s3_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (2,[])) (RL (1,[]))) (RN (RL (0,[])) (RL (0,[(1,0,1)]))))
def s16_t : Tabs := (4,14,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RL (5,4)) (RL (6,10))) (RN (RL (8,12)) (RL (8,1)))) (RN (RN (RL (5,1)) (RL (2,1))) (RL (2,4)))) (RN (RN (RN (RL (11,10)) (RL (8,0))) (RN (RL (2,0)) (RL (13,12)))) (RN (RN (RL (8,10)) (RL (3,1))) (RL (2,10))))),RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D2 : BTree StP := BL []
theorem s16_I2 : LevelNT true s16_T 2 s16_D2 := levelEmpty
noncomputable def s16_G3x0:=[([w2,w7,w1,w9],[1,3,4,2,10]),([w12,w4,w7,w1],[9,13,1,2,12,16])]
noncomputable def s16_D3:=(BL s16_G3x0)
theorem s16_C3x0 : K true s16_T s16_t 2 s16_D2 s16_G3x0 = true := rfl
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := (LL s16_B s16_W s16_I2 s16_C3x0)
noncomputable def s16_G4x0:=[([w2,w4,w0,w1,w9],[2,1,3,5,4,8,6,15,0]),([w144,w2,w4,w0,w1],[14,5,3,1,6,4,11,7,8,15]),([w2,w4,w7,w1],[1,10,9,2,3,5,7,18,17,15,0])]
noncomputable def s16_D4:=(BL s16_G4x0)
set_option maxHeartbeats 0 in theorem s16_C4x0 : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := rfl
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (LL s16_B s16_W s16_I3 s16_C4x0)
noncomputable def s16_G5x0:=[([w2,w4,w0,w1],[1,2,6,3,8,17,16,4,5,15,7,0])]
noncomputable def s16_D5:=(BL s16_G5x0)
theorem s16_C5x0 : K true s16_T s16_t 4 s16_D4 s16_G5x0 = true := rfl
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := (LL s16_B s16_W s16_I4 s16_C5x0)
theorem s16_L : LowN true s16_R s16_T 6 := lowSearchT s16_B s16_I5 5 (rfl)
def s17_T : Nat := 0x1ee01ee01ee01ee01ee01ee01ee01ee
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s17_B s13_B s13_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s17_t : Tabs := (1,0,s17_C.map (mkCut true s17_Z),RE,RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D3 : BTree StP := BL []
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := levelEmpty
noncomputable def s17_G4x0:=[([w2,w4,w0,w1],[1])]
noncomputable def s17_D4:=(BL s17_G4x0)
theorem s17_C4x0 : K true s17_T s17_t 3 s17_D3 s17_G4x0 = true := rfl
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := (LL s17_B s17_W s17_I3 s17_C4x0)
theorem s17_L : LowN true s17_R s17_T 5 := lowSearchT s17_B s17_I4 5 (rfl)
def s18_T : Nat := 0xabffec00abffec00abffec00abffec
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,1,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[0,1,2,4]),(0x55555555555555555555555555555555,5,[1,3,2,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1,2,3,4])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s18_B s15_B s15_L rfl,mkSlice (w:=0) s18_B s8_B s8_L rfl,mkSlice (w:=0) s18_B s16_B s16_L rfl,mkSlice (w:=0) s18_B s17_B s17_L rfl,mkSlice (w:=1) s18_B s9_B s9_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s18_t : Tabs := (5,15,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RL (5,4)) (RL (16,0))) (RN (RL (16,20)) (RL (16,18)))) (RN (RN (RL (3,1)) (RL (2,4))) (RN (RL (8,0)) (RL (16,24))))) (RN (RN (RN (RL (2,0)) (RL (17,1))) (RN (RL (5,1)) (RL (8,4)))) (RN (RN (RL (19,18)) (RL (19,25))) (RL (9,1))))),RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D6 : BTree StP := BL []
theorem s18_I6 : LevelNT true s18_T 6 s18_D6 := levelEmpty
noncomputable def s18_G7x0:=[([w2,w4,w0,w1,w3],[1,17,16,18,4,7,2,5,6,8,9,10,13,15,3,11,12,14,19,20])]
noncomputable def s18_D7:=(BL s18_G7x0)
theorem s18_C7x0 : K true s18_T s18_t 6 s18_D6 s18_G7x0 = true := rfl
theorem s18_I7 : LevelNT true s18_T 7 s18_D7 := (LL s18_B s18_W s18_I6 s18_C7x0)
theorem s18_L : LowN true s18_R s18_T 8 := lowSearchT s18_B s18_I7 48 (rfl)
def s19_T : Nat := 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := []
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  intro s hs; cases hs
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s19_t : Tabs := (0,8,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (5,7)) (RL (3,7)))) (RN (RN (RL (6,4)) (RL (5,4))) (RN (RL (3,2)) (RL (6,7))))),RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D0 : BTree StP := BL []
theorem s19_I0 : LevelNT true s19_T 0 s19_D0 := levelEmpty
noncomputable def s19_G1x0:=[([w2,w96],[1,3,2])]
noncomputable def s19_D1:=(BL s19_G1x0)
theorem s19_C1x0 : K true s19_T s19_t 0 s19_D0 s19_G1x0 = true := rfl
theorem s19_I1 : LevelNT true s19_T 1 s19_D1 := (LL s19_B s19_W s19_I0 s19_C1x0)
noncomputable def s19_G2x0:=[([w2,w96,w0],[1,6,3,2,5]),([w53,w2,w4],[1,4,0]),([w113,w2,w0],[1,6,0]),([w2,w96],[1,8,2,3]),([w2,w96,w4],[1,4,7,5,2])]
noncomputable def s19_D2:=(BL s19_G2x0)
set_option maxHeartbeats 0 in theorem s19_C2x0 : K true s19_T s19_t 1 s19_D1 s19_G2x0 = true := rfl
theorem s19_I2 : LevelNT true s19_T 2 s19_D2 := (LL s19_B s19_W s19_I1 s19_C2x0)
noncomputable def s19_G3x0:=[([w2,w4,w0],[1,2,5,4,6,3,7,0])]
noncomputable def s19_D3:=(BL s19_G3x0)
theorem s19_C3x0 : K true s19_T s19_t 2 s19_D2 s19_G3x0 = true := rfl
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := (LL s19_B s19_W s19_I2 s19_C3x0)
theorem s19_L : LowN true s19_R s19_T 4 := lowSearchT s19_B s19_I3 63 (rfl)
def s20_T : Nat := 0x6aa06aa06aa06aa06aa06aa06aa06aa
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,9,13),(3,2,10)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s20_B s13_B s13_L rfl,mkSlice (w:=0) s20_B s19_B s19_L rfl,mkSlice (w:=8) s20_B s2_B s2_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s20_t : Tabs := (3,7,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RL (1,0)) (RL (9,13))) (RN (RL (9,11)) (RL (5,13)))) (RN (RN (RL (10,8)) (RL (10,2))) (RL (10,14)))),RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D4 : BTree StP := BL []
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := levelEmpty
noncomputable def s20_G5x0:=[([w2,w4,w0,w1],[1,8,5,7,6,9,10,4,2,3])]
noncomputable def s20_D5:=(BL s20_G5x0)
theorem s20_C5x0 : K true s20_T s20_t 4 s20_D4 s20_G5x0 = true := rfl
theorem s20_I5 : LevelNT true s20_T 5 s20_D5 := (LL s20_B s20_W s20_I4 s20_C5x0)
theorem s20_L : LowN true s20_R s20_T 6 := lowSearchT s20_B s20_I5 5 (rfl)
def s21_T : Nat := 0x2aee2aee2aee2aee2aee2aee2aee2aee
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := []
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  intro s hs; cases hs
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s21_t : Tabs := (0,7,s21_C.map (mkCut true s21_Z),(RN (RN (RN (RL (1,0)) (RL (13,15))) (RN (RL (5,4)) (RL (6,14)))) (RN (RN (RL (2,0)) (RL (2,10))) (RL (1,8)))),RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D2 : BTree StP := BL []
theorem s21_I2 : LevelNT true s21_T 2 s21_D2 := levelEmpty
noncomputable def s21_G3x0:=[([w2,w4,w0,w1],[1,2,5,6,3,7,4])]
noncomputable def s21_D3:=(BL s21_G3x0)
theorem s21_C3x0 : K true s21_T s21_t 2 s21_D2 s21_G3x0 = true := rfl
theorem s21_I3 : LevelNT true s21_T 3 s21_D3 := (LL s21_B s21_W s21_I2 s21_C3x0)
theorem s21_L : LowN true s21_R s21_T 4 := lowSearchT s21_B s21_I3 5 (rfl)
def s22_T : Nat := 0xbb8f8f80bb8f8f80bb8f8f80bb8f8f8
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,16,24),(4,6,22)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0,1,2,4]),(0x55555555555555555555555555555555,6,[2,3,1,4]),(0x22222222222222222222222222222222,4,[2,3,4]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3,4])]
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s22_B s4_B s4_L rfl,mkSlice (w:=8) s22_B s15_B s15_L rfl,mkSlice (w:=0) s22_B s20_B s20_L rfl,mkSlice (w:=1) s22_B s19_B s19_L rfl,mkSlice (w:=2) s22_B s21_B s21_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (3,[])) (RL (0,[(1,1,2)]))) (RL (1,[(3,0,1)]))) (RN (RN (RL (4,[])) (RL (0,[]))) (RL (1,[])))) (RN (RN (RN (RL (2,[])) (RL (1,[(3,1,2)]))) (RL (0,[(3,0,1)]))) (RN (RN (RL (0,[(3,0,1),(1,1,2)])) (RL (0,[(3,1,2)]))) (RL (1,[(1,1,2)])))))
def s22_t : Tabs := (12,22,s22_C.map (mkCut true s22_Z),(RN (RN (RN (RN (RN (RL (6,22)) (RL (27,31))) (RL (24,17))) (RN (RN (RL (23,22)) (RL (23,28))) (RL (20,22)))) (RN (RN (RN (RL (6,2)) (RL (11,9))) (RL (21,22))) (RN (RL (24,16)) (RL (23,31))))) (RN (RN (RN (RN (RL (3,1)) (RL (21,28))) (RL (24,9))) (RN (RN (RL (24,8)) (RL (11,10))) (RL (19,17)))) (RN (RN (RN (RL (3,2)) (RL (27,28))) (RL (20,28))) (RN (RL (25,26)) (RL (12,28)))))),RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D4 : BTree StP := BL []
theorem s22_I4 : LevelNT true s22_T 4 s22_D4 := levelEmpty
noncomputable def s22_G5x0:=[([w93,w0,w7,w1,w3],[9,10,1,11,22,21,3,20,2,23,19,14,8,26,25])]
noncomputable def s22_D5:=(BL s22_G5x0)
theorem s22_C5x0 : K true s22_T s22_t 4 s22_D4 s22_G5x0 = true := rfl
theorem s22_I5 : LevelNT true s22_T 5 s22_D5 := (LL s22_B s22_W s22_I4 s22_C5x0)
noncomputable def s22_G6x0:=[([w2,w4,w0,w7,w1,w3],[23,1,7,6,4,12,3,25,17,5,30,11,2,31,24,0]),([w93,w4,w0,w1,w3],[23,3,1,27,28,4,2,5,9,18,10,24,0]),([w113,w2,w4,w0,w1,w3],[23,1,12,3,25,6,32,34,13,16,8,2,4,5,7,24])]
noncomputable def s22_D6:=(BL s22_G6x0)
set_option maxHeartbeats 0 in theorem s22_C6x0 : K true s22_T s22_t 5 s22_D5 s22_G6x0 = true := rfl
theorem s22_I6 : LevelNT true s22_T 6 s22_D6 := (LL s22_B s22_W s22_I5 s22_C6x0)
noncomputable def s22_G7x0:=[([w2,w4,w0,w1,w3],[24,2,15,33,3,29,4,13,1,5,23,7,6,0])]
noncomputable def s22_D7:=(BL s22_G7x0)
theorem s22_C7x0 : K true s22_T s22_t 6 s22_D6 s22_G7x0 = true := rfl
theorem s22_I7 : LevelNT true s22_T 7 s22_D7 := (LL s22_B s22_W s22_I6 s22_C7x0)
theorem s22_L : LowN true s22_R s22_T 8 := lowSearchT s22_B s22_I7 48 (rfl)
def s23_T : Nat := 0xbcccbcccbcccbcccbcccbcccbcccbccc
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,8,12),(3,4,12)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s23_Y : ∀ s ∈ s23_Z, SliceN true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s23_B s19_B s19_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s23_t : Tabs := (1,0,s23_C.map (mkCut true s23_Z),RE,RE)
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s23_D3 : BTree StP := BL []
theorem s23_I3 : LevelNT true s23_T 3 s23_D3 := levelEmpty
noncomputable def s23_G4x0:=[([w2,w4,w0,w1],[1])]
noncomputable def s23_D4:=(BL s23_G4x0)
theorem s23_C4x0 : K true s23_T s23_t 3 s23_D3 s23_G4x0 = true := rfl
theorem s23_I4 : LevelNT true s23_T 4 s23_D4 := (LL s23_B s23_W s23_I3 s23_C4x0)
theorem s23_L : LowN true s23_R s23_T 5 := lowSearchT s23_B s23_I4 5 (rfl)
def s24_T : Nat := 0xaac0aac0aac0aac0aac0aac0aac0aac0
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,3,[0,2,3])]
theorem s24_Y : ∀ s ∈ s24_Z, SliceN true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s24_B s3_B s3_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s24_t : Tabs := (1,0,s24_C.map (mkCut true s24_Z),RE,RE)
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s24_D2 : BTree StP := BL []
theorem s24_I2 : LevelNT true s24_T 2 s24_D2 := levelEmpty
noncomputable def s24_G3x0:=[([w2,w4,w0,w1],[1])]
noncomputable def s24_D3:=(BL s24_G3x0)
theorem s24_C3x0 : K true s24_T s24_t 2 s24_D2 s24_G3x0 = true := rfl
theorem s24_I3 : LevelNT true s24_T 3 s24_D3 := (LL s24_B s24_W s24_I2 s24_C3x0)
theorem s24_L : LowN true s24_R s24_T 4 := lowSearchT s24_B s24_I3 5 (rfl)
def s25_T : Nat := 0xaabceeccaabceeccaabceeccaabceecc
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,16,20),(3,1,9),(4,4,20)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3]),(0x55555555555555555555555555555555,6,[1,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[0,1,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,1,2,4]),(0x33333333333333333333333333333333,4,[0,2,4,3]),(0xf000f000f000f000f000f000f000f0,4,[0,1,4])]
theorem s25_Y : ∀ s ∈ s25_Z, SliceN true s25_R s25_T s := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s25_B s6_B s6_L rfl,mkSlice (w:=0) s25_B s20_B s20_L rfl,mkSlice (w:=4) s25_B s16_B s16_L rfl,mkSlice (w:=0) s25_B s23_B s23_L rfl,mkSlice (w:=0) s25_B s24_B s24_L rfl,mkSlice (w:=4) s25_B s5_B s5_L rfl,by simp⟩
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (3,[])) (RL (1,[(1,0,2)]))) (RL (0,[(2,1,3)]))) (RN (RL (2,[(1,1,2),(2,4,0)])) (RL (0,[(1,1,3)])))) (RN (RN (RL (2,[])) (RL (2,[(2,1,2)]))) (RN (RL (5,[])) (RL (0,[(1,1,3),(2,4,0)]))))) (RN (RN (RN (RL (4,[])) (RL (0,[]))) (RN (RL (0,[(2,2,3)])) (RL (2,[(1,1,2)])))) (RN (RN (RL (1,[])) (RL (1,[(2,0,2)]))) (RN (RL (1,[(2,1,2)])) (RL (3,[(3,0,1)]))))))
def s25_t : Tabs := (17,16,s25_C.map (mkCut true s25_Z),(RN (RN (RN (RN (RL (9,8)) (RL (14,26))) (RN (RL (9,1)) (RL (3,1)))) (RN (RN (RL (18,22)) (RL (20,4))) (RN (RL (20,16)) (RL (2,8))))) (RN (RN (RN (RL (23,22)) (RL (10,26))) (RN (RL (10,8)) (RL (20,5)))) (RN (RN (RL (18,26)) (RL (2,0))) (RN (RL (6,22)) (RL (19,17)))))),RE)
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s25_D4 : BTree StP := BL []
theorem s25_I4 : LevelNT true s25_T 4 s25_D4 := levelEmpty
noncomputable def s25_G5x0:=[([w84,w4,w0,w1,w9,w3],[7,8,1,2,3,14,4,10,15,6,13,5,20,21]),([w84,w4,w0,w1,w3],[13,1,2,7,5,14,4,3,8,6,21,16,32,9,31])]
noncomputable def s25_D5:=(BL s25_G5x0)
theorem s25_C5x0 : K true s25_T s25_t 4 s25_D4 s25_G5x0 = true := rfl
theorem s25_I5 : LevelNT true s25_T 5 s25_D5 := (LL s25_B s25_W s25_I4 s25_C5x0)
noncomputable def s25_G6x0:=[([w23,w2,w4,w0,w1,w3],[2,1,3,8,18,5,6,17,27,28,25,4,9]),([w194,w2,w4,w1,w3],[23,1,9,12,22,24,2,4,5,3,11,18,19]),([w2,w4,w0,w1,w9,w3],[1,7,8,2,6,4,3,11,10,33,17,30,29,18,0])]
noncomputable def s25_D6:=(BL s25_G6x0)
set_option maxHeartbeats 0 in theorem s25_C6x0 : K true s25_T s25_t 5 s25_D5 s25_G6x0 = true := rfl
theorem s25_I6 : LevelNT true s25_T 6 s25_D6 := (LL s25_B s25_W s25_I5 s25_C6x0)
noncomputable def s25_G7x0:=[([w2,w4,w0,w1,w3],[1,2,12,19,5,10,4,26,20,7,6,11,3,17,0])]
noncomputable def s25_D7:=(BL s25_G7x0)
theorem s25_C7x0 : K true s25_T s25_t 6 s25_D6 s25_G7x0 = true := rfl
theorem s25_I7 : LevelNT true s25_T 7 s25_D7 := (LL s25_B s25_W s25_I6 s25_C7x0)
theorem s25_L : LowN true s25_R s25_T 8 := lowSearchT s25_B s25_I7 48 (rfl)
def s26_T : Nat := 0xbfcfcfc0bfcfcfc0bfcfcfc0bfcfcfc
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,26,27),(1,0,2),(2,0,4),(3,16,24),(4,8,24)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3])]
theorem s26_Y : ∀ s ∈ s26_Z, SliceN true s26_R s26_T s := by
  unfold s26_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s26_B s8_B s8_L rfl,by simp⟩
def s26_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s26_t : Tabs := (1,0,s26_C.map (mkCut true s26_Z),RE,RE)
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGoodT s26_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s26_D5 : BTree StP := BL []
theorem s26_I5 : LevelNT true s26_T 5 s26_D5 := levelEmpty
noncomputable def s26_G6x0:=[([w2,w4,w0,w1,w3],[1])]
noncomputable def s26_D6:=(BL s26_G6x0)
theorem s26_C6x0 : K true s26_T s26_t 5 s26_D5 s26_G6x0 = true := rfl
theorem s26_I6 : LevelNT true s26_T 6 s26_D6 := (LL s26_B s26_W s26_I5 s26_C6x0)
theorem s26_L : LowN true s26_R s26_T 7 := lowSearchT s26_B s26_I6 48 (rfl)
def s27_T : Nat := 0x3eee3eee3eee3eee3eee3eee3eee3eee
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s27_Y : ∀ s ∈ s27_Z, SliceN true s27_R s27_T s := by
  unfold s27_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s27_B s19_B s19_L rfl,by simp⟩
def s27_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s27_t : Tabs := (1,0,s27_C.map (mkCut true s27_Z),RE,RE)
theorem s27_W : TabsP true s27_R s27_T s27_t := ⟨cutsGoodT s27_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s27_D3 : BTree StP := BL []
theorem s27_I3 : LevelNT true s27_T 3 s27_D3 := levelEmpty
noncomputable def s27_G4x0:=[([w2,w4,w0,w1],[1])]
noncomputable def s27_D4:=(BL s27_G4x0)
theorem s27_C4x0 : K true s27_T s27_t 3 s27_D3 s27_G4x0 = true := rfl
theorem s27_I4 : LevelNT true s27_T 4 s27_D4 := (LL s27_B s27_W s27_I3 s27_C4x0)
theorem s27_L : LowN true s27_R s27_T 5 := lowSearchT s27_B s27_I4 5 (rfl)
def s28_T : Nat := 0xacecacecacecacecacecacecacecacec
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := []
theorem s28_Y : ∀ s ∈ s28_Z, SliceN true s28_R s28_T s := by
  intro s hs; cases hs
def s28_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s28_t : Tabs := (0,9,s28_C.map (mkCut true s28_Z),(RN (RN (RN (RN (RL (2,1)) (RL (13,9))) (RL (5,1))) (RN (RL (11,14)) (RL (2,4)))) (RN (RN (RL (2,0)) (RL (13,12))) (RN (RL (5,4)) (RL (10,8))))),RE)
theorem s28_W : TabsP true s28_R s28_T s28_t := ⟨cutsGoodT s28_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s28_D2 : BTree StP := BL []
theorem s28_I2 : LevelNT true s28_T 2 s28_D2 := levelEmpty
noncomputable def s28_G3x0:=[([w2,w4,w0,w1],[2,4,5,6,8,9,1,3,7])]
noncomputable def s28_D3:=(BL s28_G3x0)
theorem s28_C3x0 : K true s28_T s28_t 2 s28_D2 s28_G3x0 = true := rfl
theorem s28_I3 : LevelNT true s28_T 3 s28_D3 := (LL s28_B s28_W s28_I2 s28_C3x0)
theorem s28_L : LowN true s28_R s28_T 4 := lowSearchT s28_B s28_I3 5 (rfl)
def s29_T : Nat := 0xaaafefe0aaafefe0aaafefe0aaafefe
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,21,29),(4,2,18)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
def s29_Z : List SliceD := []
theorem s29_Y : ∀ s ∈ s29_Z, SliceN true s29_R s29_T s := by
  intro s hs; cases hs
def s29_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s29_t : Tabs := (0,12,s29_C.map (mkCut true s29_Z),(RN (RN (RN (RN (RL (1,0)) (RL (10,8))) (RL (4,0))) (RN (RN (RL (2,0)) (RL (12,8))) (RL (1,16)))) (RN (RN (RN (RL (17,18)) (RL (4,20))) (RL (9,8))) (RN (RN (RL (17,20)) (RL (10,26))) (RL (27,29))))),RE)
theorem s29_W : TabsP true s29_R s29_T s29_t := ⟨cutsGoodT s29_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s29_D3 : BTree StP := BL []
theorem s29_I3 : LevelNT true s29_T 3 s29_D3 := levelEmpty
noncomputable def s29_G4x0:=[([w2,w4,w0,w1,w3],[1,3,5,10,12,6,9,11,2,4,7,8])]
noncomputable def s29_D4:=(BL s29_G4x0)
theorem s29_C4x0 : K true s29_T s29_t 3 s29_D3 s29_G4x0 = true := rfl
theorem s29_I4 : LevelNT true s29_T 4 s29_D4 := (LL s29_B s29_W s29_I3 s29_C4x0)
theorem s29_L : LowN true s29_R s29_T 5 := lowSearchT s29_B s29_I4 48 (rfl)
def s30_T : Nat := 0xafe0afe0afe0afe0afe0afe0afe0afe
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
def s30_Z : List SliceD := []
theorem s30_Y : ∀ s ∈ s30_Z, SliceN true s30_R s30_T s := by
  intro s hs; cases hs
def s30_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s30_t : Tabs := (0,9,s30_C.map (mkCut true s30_Z),(RN (RN (RN (RN (RL (1,0)) (RL (2,10))) (RL (4,0))) (RN (RL (2,0)) (RL (11,13)))) (RN (RN (RL (9,10)) (RL (1,8))) (RN (RL (9,12)) (RL (4,12))))),RE)
theorem s30_W : TabsP true s30_R s30_T s30_t := ⟨cutsGoodT s30_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s30_D2 : BTree StP := BL []
theorem s30_I2 : LevelNT true s30_T 2 s30_D2 := levelEmpty
noncomputable def s30_G3x0:=[([w2,w4,w0,w1],[1,3,5,8,9,2,4,6,7])]
noncomputable def s30_D3:=(BL s30_G3x0)
theorem s30_C3x0 : K true s30_T s30_t 2 s30_D2 s30_G3x0 = true := rfl
theorem s30_I3 : LevelNT true s30_T 3 s30_D3 := (LL s30_B s30_W s30_I2 s30_C3x0)
theorem s30_L : LowN true s30_R s30_T 4 := lowSearchT s30_B s30_I3 5 (rfl)
def s31_T : Nat := 0xaafcfefcaafcfefcaafcfefcaafcfefc
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,10,26)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
def s31_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3,4])]
theorem s31_Y : ∀ s ∈ s31_Z, SliceN true s31_R s31_T s := by
  unfold s31_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s31_B s28_B s28_L rfl,by simp⟩
def s31_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s31_t : Tabs := (1,0,s31_C.map (mkCut true s31_Z),RE,RE)
theorem s31_W : TabsP true s31_R s31_T s31_t := ⟨cutsGoodT s31_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s31_D3 : BTree StP := BL []
theorem s31_I3 : LevelNT true s31_T 3 s31_D3 := levelEmpty
noncomputable def s31_G4x0:=[([w2,w4,w0,w1,w3],[1])]
noncomputable def s31_D4:=(BL s31_G4x0)
theorem s31_C4x0 : K true s31_T s31_t 3 s31_D3 s31_G4x0 = true := rfl
theorem s31_I4 : LevelNT true s31_T 4 s31_D4 := (LL s31_B s31_W s31_I3 s31_C4x0)
theorem s31_L : LowN true s31_R s31_T 5 := lowSearchT s31_B s31_I4 48 (rfl)
def s32_T : Nat := 0xffefefe0ffefefe0ffefefe0ffefefe
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,16,24),(4,8,24)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
def s32_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,2,3,4])]
theorem s32_Y : ∀ s ∈ s32_Z, SliceN true s32_R s32_T s := by
  unfold s32_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s32_B s27_B s27_L rfl,by simp⟩
def s32_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s32_t : Tabs := (1,0,s32_C.map (mkCut true s32_Z),RE,RE)
theorem s32_W : TabsP true s32_R s32_T s32_t := ⟨cutsGoodT s32_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s32_D4 : BTree StP := BL []
theorem s32_I4 : LevelNT true s32_T 4 s32_D4 := levelEmpty
noncomputable def s32_G5x0:=[([w2,w4,w0,w1,w3],[1])]
noncomputable def s32_D5:=(BL s32_G5x0)
theorem s32_C5x0 : K true s32_T s32_t 4 s32_D4 s32_G5x0 = true := rfl
theorem s32_I5 : LevelNT true s32_T 5 s32_D5 := (LL s32_B s32_W s32_I4 s32_C5x0)
theorem s32_L : LowN true s32_R s32_T 6 := lowSearchT s32_B s32_I5 48 (rfl)
def s33_T : Nat := 0x1eeeee001eeeee001eeeee001eeeee
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,17,25),(4,4,20)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
def s33_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,2,3,4])]
theorem s33_Y : ∀ s ∈ s33_Z, SliceN true s33_R s33_T s := by
  unfold s33_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s33_B s20_B s20_L rfl,by simp⟩
def s33_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s33_t : Tabs := (1,0,s33_C.map (mkCut true s33_Z),RE,RE)
theorem s33_W : TabsP true s33_R s33_T s33_t := ⟨cutsGoodT s33_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s33_D5 : BTree StP := BL []
theorem s33_I5 : LevelNT true s33_T 5 s33_D5 := levelEmpty
noncomputable def s33_G6x0:=[([w2,w4,w0,w1,w3],[1])]
noncomputable def s33_D6:=(BL s33_G6x0)
theorem s33_C6x0 : K true s33_T s33_t 5 s33_D5 s33_G6x0 = true := rfl
theorem s33_I6 : LevelNT true s33_T 6 s33_D6 := (LL s33_B s33_W s33_I5 s33_C6x0)
theorem s33_L : LowN true s33_R s33_T 7 := lowSearchT s33_B s33_I6 48 (rfl)
def stop_T : Nat := 0x4fcf4fcc5fdf5fa04fcf4fcc5fdf5fa0
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,21,23),(2,1,5),(3,0,8),(4,0,16),(5,2,34)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,9,[1,4,5,3,0]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[1,4,5,3,2]),(0xffff0000ffff0000ffff0000ffff,8,[1,5,3,0,2]),(0xff00ff00ff00ff00ff00ff00ff00ff,8,[1,4,0,5,2]),(0x330033003300330033003300330033,6,[4,0,5,2]),(0xffffffff00000000ffffffff,7,[1,4,3,0,2]),(0xaa00aa00aa00aa00aa00aa00aa00aa,6,[1,4,5,2]),(0xaa00aa0000000000aa00aa,4,[1,2,4]),(0x888888880000000088888888,4,[4,2,3]),(0x8888000088880000888800008888,4,[5,2,3]),(0xaaaa0000aaaa0000aaaa0000aaaa,6,[1,5,3,2]),(0x220022002200220022002200220022,4,[4,5,2]),(0xcccccccc00000000cccccccc,5,[4,3,0,2]),(0x222222220000000022222222,4,[3,4,2]),(0xc0c0c0c000000000c0c0c0c0,4,[4,0,3]),(0xf0f0f0f000000000f0f0f0f0,6,[1,4,3,0]),(0xaaaaaaaa00000000aaaaaaaa,6,[1,4,3,2]),(0x3333000033330000333300003333,6,[3,0,5,2]),(0x3300330000000000330033,4,[4,0,2]),(0x550055005500550055005500550055,4,[1,4,5,2]),(0x33330000000000003333,4,[3,0,2]),(0xffffffff00000000ffffffff00000000,5,[1,4,3,0,2]),(0x5555000055550000555500005555,4,[1,3,5,2]),(0xaaaaaaaa00000000aaaaaaaa00000000,4,[1,4,3,2]),(0xff00ff0000000000ff00ff,5,[1,4,0,2]),(0x55555555555555555555555555555555,5,[1,3,4,5,2]),(0xaa000000aa000000aa000000aa,3,[1,2,5]),(0xcccc000000000000cccc,4,[3,0,2]),(0xcccc0000cccc0000cccc0000cccc,5,[5,3,0,2]),(0x2222000022220000222200002222,4,[3,5,2]),(0x22222222222222222222222222222222,5,[3,4,5,2]),(0xcccccccccccccccccccccccccccccccc,6,[4,5,3,0,2]),(0x33333333333333333333333333333333,7,[3,4,0,5,2])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) stop_B s12_B s12_L rfl,mkSlice (w:=1) stop_B s18_B s18_L rfl,mkSlice (w:=0) stop_B s22_B s22_L rfl,mkSlice (w:=0) stop_B s25_B s25_L rfl,mkSlice (w:=0) stop_B s20_B s20_L rfl,mkSlice (w:=0) stop_B s26_B s26_L rfl,mkSlice (w:=1) stop_B s16_B s16_L rfl,mkSlice (w:=1) stop_B s5_B s5_L rfl,mkSlice (w:=3) stop_B s1_B s1_L rfl,mkSlice (w:=3) stop_B s1_B s1_L rfl,mkSlice (w:=1) stop_B s15_B s15_L rfl,mkSlice (w:=1) stop_B s13_B s13_L rfl,mkSlice (w:=2) stop_B s27_B s27_L rfl,mkSlice (w:=1) stop_B s7_B s7_L rfl,mkSlice (w:=6) stop_B s1_B s1_L rfl,mkSlice (w:=4) stop_B s8_B s8_L rfl,mkSlice (w:=1) stop_B s8_B s8_L rfl,mkSlice (w:=0) stop_B s20_B s20_L rfl,mkSlice (w:=0) stop_B s19_B s19_L rfl,mkSlice (w:=0) stop_B s28_B s28_L rfl,mkSlice (w:=0) stop_B s19_B s19_L rfl,mkSlice (w:=32) stop_B s29_B s29_L rfl,mkSlice (w:=0) stop_B s28_B s28_L rfl,mkSlice (w:=33) stop_B s30_B s30_L rfl,mkSlice (w:=0) stop_B s23_B s23_L rfl,mkSlice (w:=0) stop_B s31_B s31_L rfl,mkSlice (w:=1) stop_B s3_B s3_L rfl,mkSlice (w:=2) stop_B s19_B s19_L rfl,mkSlice (w:=2) stop_B s27_B s27_L rfl,mkSlice (w:=1) stop_B s13_B s13_L rfl,mkSlice (w:=1) stop_B s17_B s17_L rfl,mkSlice (w:=2) stop_B s32_B s32_L rfl,mkSlice (w:=0) stop_B s33_B s33_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (27,[])) (RL (0,[(1,1,3),(0,4,5),(1,2,6),(2,0,3)]))) (RL (0,[(3,0,2),(1,5,3),(1,1,6)]))) (RN (RL (3,[(2,1,3)])) (RL (0,[(1,0,3)])))) (RN (RN (RL (6,[(1,1,2)])) (RL (0,[(0,0,4)]))) (RN (RL (12,[(1,0,1)])) (RL (0,[(0,2,4),(1,5,1),(1,1,3)]))))) (RN (RN (RN (RN (RL (24,[])) (RL (0,[(1,1,3),(1,0,2),(1,6,1)]))) (RL (5,[(0,0,3)]))) (RN (RL (0,[(1,1,3),(0,2,5),(1,2,5),(3,6,7)])) (RL (0,[(1,1,3),(1,2,5),(3,3,4)])))) (RN (RN (RL (17,[(0,0,1),(1,4,2)])) (RL (0,[(1,0,2),(2,5,1)]))) (RN (RL (0,[(3,0,4),(2,1,3)])) (RL (0,[(1,1,3),(0,4,5),(1,2,6),(3,3,4)])))))) (RN (RN (RN (RN (RN (RL (21,[])) (RL (0,[(1,1,3),(1,2,5),(3,0,6),(2,0,3)]))) (RL (0,[(3,2,4),(2,5,3)]))) (RN (RL (0,[(0,2,4),(1,1,3),(3,5,6)])) (RL (0,[(2,0,3),(1,5,2)])))) (RN (RN (RL (9,[(1,0,2)])) (RL (0,[(3,0,4),(1,5,2)]))) (RN (RL (0,[(3,3,4),(2,5,1),(1,2,6)])) (RL (0,[(1,0,2),(1,1,3),(1,5,6)]))))) (RN (RN (RN (RL (12,[])) (RL (0,[(1,2,3),(2,5,1)]))) (RN (RL (0,[(1,0,2),(1,1,3)])) (RL (0,[(3,2,4),(2,5,1),(2,0,6)])))) (RN (RN (RL (3,[(2,2,3)])) (RL (7,[(3,0,2)]))) (RN (RL (0,[(1,0,1),(1,1,3),(3,3,4)])) (RL (0,[(1,0,2),(2,2,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (9,[])) (RL (0,[(2,0,3),(1,1,3),(3,0,6)]))) (RL (0,[(3,0,2),(1,1,3),(1,5,6)]))) (RN (RL (0,[(1,1,3),(3,2,4)])) (RL (0,[(2,0,3),(3,5,4)])))) (RN (RN (RL (14,[(1,0,2)])) (RL (0,[(1,1,2),(2,5,3)]))) (RN (RL (0,[(1,1,3),(3,3,4)])) (RL (0,[(2,1,3),(0,2,4)]))))) (RN (RN (RN (RL (31,[])) (RL (0,[(1,2,3)]))) (RN (RL (0,[(1,1,3),(1,0,5)])) (RL (0,[(3,2,4),(2,5,1)])))) (RN (RN (RL (2,[(3,2,3)])) (RL (0,[(1,1,3),(3,1,2),(1,6,3),(3,2,5)]))) (RN (RL (5,[(1,1,2)])) (RL (0,[(1,0,2),(1,1,3),(3,5,6)])))))) (RN (RN (RN (RN (RN (RL (28,[])) (RL (0,[(1,0,1)]))) (RL (0,[(3,0,4),(1,1,3),(0,5,6)]))) (RN (RL (0,[(1,1,3),(1,1,2),(2,6,0)])) (RL (0,[(2,0,3),(3,0,2),(1,1,3),(3,6,7)])))) (RN (RN (RL (2,[(3,1,2)])) (RL (0,[(1,1,3),(1,1,2),(2,6,3),(2,4,7)]))) (RN (RL (0,[(3,3,4)])) (RL (0,[(2,0,1)]))))) (RN (RN (RN (RL (8,[(1,0,2)])) (RL (0,[(1,1,2),(0,5,0),(2,4,5)]))) (RN (RL (0,[(1,1,3),(3,0,2)])) (RL (0,[(0,2,4)])))) (RN (RN (RL (0,[(1,1,3),(0,4,5)])) (RL (0,[(3,2,4),(1,1,3),(2,5,6),(1,0,7)]))) (RN (RL (0,[(3,0,2)])) (RL (0,[(3,2,4),(2,5,1),(1,3,6)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (26,[])) (RL (0,[(2,0,3),(1,1,3),(2,4,6)]))) (RL (0,[(3,0,2),(1,5,1),(1,1,3)]))) (RN (RL (0,[(1,1,3),(0,2,5),(1,2,5)])) (RL (0,[(1,0,3),(1,5,1)])))) (RN (RN (RL (2,[(1,1,2)])) (RL (0,[(1,1,2),(1,3,5)]))) (RN (RL (0,[(3,2,4),(2,5,1),(1,0,6)])) (RL (0,[(0,2,4),(1,1,3),(1,5,6)]))))) (RN (RN (RN (RN (RL (13,[(1,0,1)])) (RL (0,[(1,0,1),(1,1,2),(1,6,3)]))) (RL (1,[(1,0,2)]))) (RN (RL (0,[(1,1,3),(0,2,5)])) (RL (0,[(0,2,4),(1,5,3)])))) (RN (RN (RL (2,[(3,0,1),(1,1,2)])) (RL (0,[]))) (RN (RL (0,[(1,1,3),(1,0,5),(3,0,5)])) (RL (0,[(1,1,3),(1,0,2),(2,6,3)])))))) (RN (RN (RN (RN (RN (RL (10,[])) (RL (0,[(2,0,3),(1,1,3),(3,2,6)]))) (RL (0,[(1,1,3),(1,1,2),(3,0,2)]))) (RN (RL (0,[(1,1,3),(0,2,4)])) (RL (0,[(3,0,2),(1,1,3),(2,0,3)])))) (RN (RN (RL (30,[])) (RL (0,[(1,0,1),(3,5,4)]))) (RN (RL (0,[(1,1,3),(0,4,5),(1,2,6),(3,3,7),(2,4,8)])) (RL (0,[(1,0,2),(1,5,1)]))))) (RN (RN (RN (RL (3,[])) (RL (0,[(1,1,3),(1,1,2),(0,6,4)]))) (RN (RL (0,[(1,1,3),(3,0,2),(3,6,4)])) (RL (0,[(3,2,4),(2,5,1),(1,0,6),(1,1,3)])))) (RN (RN (RL (2,[(3,0,1),(1,1,2),(3,5,6)])) (RL (0,[(1,1,3),(1,1,2)]))) (RN (RL (0,[(1,0,2),(1,1,3),(3,3,4)])) (RL (0,[(1,0,2),(1,1,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (20,[])) (RL (0,[(1,1,3),(3,0,5),(3,3,4)]))) (RL (0,[(3,0,2),(1,1,3),(3,0,6)]))) (RN (RL (0,[(1,1,3),(1,2,5),(0,0,6)])) (RL (0,[(2,0,3),(3,5,4),(1,1,3),(2,4,7)])))) (RN (RN (RL (10,[(1,1,2)])) (RL (0,[(3,2,4),(2,5,0),(1,1,3)]))) (RN (RL (0,[(1,1,3),(0,4,5),(1,0,6)])) (RL (0,[(1,1,2),(3,3,4)]))))) (RN (RN (RN (RL (13,[])) (RL (0,[(1,2,3),(0,5,4),(1,1,6)]))) (RN (RL (1,[(2,0,3),(1,1,3),(1,2,6),(3,5,7)])) (RL (0,[(1,1,3),(3,1,4)])))) (RN (RN (RL (0,[(1,1,3),(1,2,5),(3,0,6)])) (RL (4,[(2,1,2)]))) (RN (RL (1,[(1,1,3),(3,0,5),(1,2,6)])) (RL (0,[(1,0,2),(2,1,3)])))))) (RN (RN (RN (RN (RN (RL (11,[])) (RL (0,[(1,1,3),(1,0,5),(3,3,4)]))) (RL (0,[(1,1,2),(0,5,4)]))) (RN (RL (0,[(1,1,2),(2,5,0)])) (RL (0,[(1,1,3),(1,2,5),(0,4,6),(3,3,4)])))) (RN (RN (RL (3,[(1,1,3)])) (RL (0,[(1,1,3),(1,1,2),(2,6,3),(3,2,5)]))) (RN (RL (0,[(1,2,3),(3,0,2)])) (RL (0,[(0,0,2)]))))) (RN (RN (RN (RL (5,[])) (RL (0,[(0,0,4),(1,5,2)]))) (RN (RL (0,[(1,1,3)])) (RL (0,[(0,2,4),(1,5,3),(1,1,6)])))) (RN (RN (RL (16,[(1,1,2)])) (RL (0,[(3,3,4),(1,1,3),(3,2,6)]))) (RN (RL (0,[(1,0,2),(3,3,4)])) (RL (0,[(1,1,3),(3,2,5),(1,0,6),(2,0,3)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (18,[])) (RL (0,[(2,0,3),(1,1,3),(2,4,6),(1,0,7)]))) (RL (0,[(3,0,2),(1,5,1)]))) (RN (RL (0,[(3,2,4),(1,1,3),(0,4,6)])) (RL (0,[(1,0,3),(3,0,2)])))) (RN (RN (RL (4,[(0,0,1),(1,4,2)])) (RL (0,[(1,1,2),(2,5,0),(1,3,5)]))) (RN (RL (0,[(1,1,3),(0,5,4),(2,4,5)])) (RL (0,[(3,1,4)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (0,[(1,1,3),(0,4,5),(2,2,6),(3,3,4)]))) (RL (0,[(1,1,3),(1,1,2),(3,2,5)]))) (RN (RL (0,[(1,1,3),(1,2,5),(3,0,2)])) (RL (0,[(1,1,3),(2,0,3)])))) (RN (RN (RL (0,[(1,1,3),(1,2,5)])) (RL (0,[(1,1,3),(3,2,5),(2,4,6)]))) (RN (RL (0,[(1,1,3),(1,0,5),(0,4,6)])) (RL (0,[(1,0,2),(0,5,4)])))))) (RN (RN (RN (RN (RN (RL (17,[])) (RL (0,[(2,0,2)]))) (RL (3,[(2,2,3),(2,5,1)]))) (RN (RL (0,[(1,1,3),(2,2,5),(3,2,5)])) (RL (0,[(3,0,2),(2,0,3)])))) (RN (RN (RL (2,[(3,0,1)])) (RL (0,[(1,0,1),(3,5,4),(1,1,3)]))) (RN (RL (0,[(3,3,4),(2,5,1)])) (RL (0,[(1,0,1),(1,1,2)]))))) (RN (RN (RN (RL (23,[])) (RL (0,[(1,1,2)]))) (RN (RL (0,[(1,0,2),(1,1,3),(1,2,6)])) (RL (0,[(1,2,3),(3,1,4)])))) (RN (RN (RL (0,[(1,0,2)])) (RL (6,[(1,1,2),(2,4,0)]))) (RN (RL (0,[(3,0,2),(3,5,4)])) (RL (0,[(1,0,2),(2,5,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(1,1,3),(1,2,5),(2,0,3)]))) (RL (0,[(1,0,1),(3,3,4)]))) (RN (RL (0,[(1,1,3),(1,2,5),(0,4,6)])) (RL (0,[(1,1,3),(2,0,3),(3,6,4)])))) (RN (RN (RL (1,[(1,1,3),(1,2,5),(3,0,6)])) (RL (0,[(1,0,3),(3,5,4)]))) (RN (RL (0,[(3,0,4),(1,2,3)])) (RL (0,[(3,2,4)]))))) (RN (RN (RN (RL (3,[(1,1,3),(2,5,0)])) (RL (0,[(1,2,3),(0,5,4)]))) (RN (RL (0,[(1,1,3),(2,4,5)])) (RL (0,[(1,1,3),(3,2,4),(2,6,1)])))) (RN (RN (RL (0,[(1,1,3),(0,4,5),(2,2,6)])) (RL (0,[(3,0,4),(1,5,3)]))) (RN (RL (0,[(1,1,3),(3,0,5),(2,4,6)])) (RL (0,[(1,0,2),(1,1,3),(1,1,2)])))))) (RN (RN (RN (RN (RN (RL (16,[])) (RL (0,[(1,0,1),(1,1,3)]))) (RL (0,[(1,1,2),(3,0,2)]))) (RN (RL (0,[(1,1,2),(0,5,0)])) (RL (0,[(3,0,2),(1,1,3),(1,2,6),(2,0,3)])))) (RN (RN (RL (15,[(1,1,2)])) (RL (0,[(1,1,3),(1,1,2),(2,6,3)]))) (RN (RL (0,[(1,1,3),(2,4,5),(1,0,6)])) (RL (0,[(2,0,1),(1,5,2)]))))) (RN (RN (RN (RL (1,[(1,1,3),(1,2,5)])) (RL (0,[(1,1,2),(2,5,0),(2,4,5)]))) (RN (RL (0,[(3,0,2),(1,1,3),(3,5,6)])) (RL (0,[(1,1,3),(0,4,5),(2,0,3)])))) (RN (RN (RL (0,[(1,1,3),(3,0,4)])) (RL (0,[(3,2,4),(1,1,3),(2,5,6)]))) (RN (RL (0,[(3,0,2),(1,5,3)])) (RL (0,[(2,0,2),(3,5,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (0,[(2,0,3),(1,1,3),(3,0,6),(1,5,7)]))) (RL (1,[(1,2,3),(2,5,1)]))) (RN (RL (0,[(3,2,4),(1,1,3),(0,5,6)])) (RL (0,[(1,0,2),(1,5,3)])))) (RN (RN (RL (25,[])) (RL (0,[(1,1,2),(2,5,3),(2,4,6)]))) (RN (RL (0,[(1,1,3),(0,4,5),(3,3,4)])) (RL (0,[(1,1,2),(2,5,0),(3,3,4)]))))) (RN (RN (RN (RN (RL (22,[])) (RL (0,[(1,0,1),(1,1,3),(2,6,2)]))) (RL (0,[(2,1,3)]))) (RN (RL (0,[(1,1,3),(3,0,5)])) (RL (0,[(3,2,4),(2,5,1),(1,3,6),(1,1,3)])))) (RN (RN (RL (0,[(1,1,3),(3,2,5)])) (RL (0,[(3,0,4),(1,5,3),(1,1,3)]))) (RN (RL (0,[(3,0,4),(1,1,3),(2,5,6)])) (RL (0,[(1,0,1),(1,2,3)])))))) (RN (RN (RN (RN (RN (RL (19,[])) (RL (0,[(1,1,3),(1,0,5),(0,4,6),(3,3,4)]))) (RL (0,[(2,1,3),(3,0,2)]))) (RN (RL (0,[(1,1,3),(2,2,5),(2,4,6)])) (RL (0,[(1,1,3),(1,2,5),(3,0,6),(3,3,4)])))) (RN (RN (RL (14,[])) (RL (0,[(3,0,4),(1,5,1)]))) (RN (RL (0,[(1,1,3),(0,4,5),(1,2,6),(3,3,7)])) (RL (0,[(2,0,1),(3,5,4)]))))) (RN (RN (RN (RL (32,[])) (RL (0,[(1,1,2),(2,4,5)]))) (RN (RL (0,[(3,0,2),(1,5,3),(1,1,3)])) (RL (0,[(0,2,4),(1,5,0)])))) (RN (RN (RL (0,[(1,1,3),(0,4,5),(1,2,6),(3,0,7)])) (RL (0,[(2,0,3)]))) (RN (RL (0,[(2,1,3),(3,0,2),(3,6,4)])) (RL (0,[(1,0,2),(3,1,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (29,[])) (RL (0,[(2,0,3),(1,1,3),(1,2,6),(3,5,7)]))) (RL (0,[(3,0,2),(1,1,3),(2,6,0),(1,2,6)]))) (RN (RL (0,[(1,1,3),(1,2,5),(3,2,5)])) (RL (0,[(1,1,3),(1,1,2),(3,3,4)])))) (RN (RN (RL (15,[])) (RL (0,[(3,2,4),(2,5,0)]))) (RN (RL (0,[(3,3,4),(2,5,1),(3,2,6)])) (RL (0,[(1,1,3),(1,1,2),(2,6,0),(3,3,4)]))))) (RN (RN (RN (RL (2,[])) (RL (0,[(1,2,3),(1,1,5)]))) (RN (RL (0,[(1,1,3),(0,4,5),(1,2,6),(0,0,7)])) (RL (0,[(3,1,4),(1,1,3),(0,4,6)])))) (RN (RN (RL (11,[(1,0,1)])) (RL (0,[(0,0,4),(3,2,4)]))) (RN (RL (0,[(3,0,4),(1,1,3),(0,5,6),(1,2,7)])) (RL (0,[(1,0,2),(1,2,3)])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (0,[(1,0,1),(1,1,3),(3,0,6)]))) (RL (0,[(1,1,3),(1,1,2),(0,0,6)]))) (RN (RL (2,[(3,1,3),(1,5,2)])) (RL (0,[(3,0,4)])))) (RN (RN (RL (0,[(1,1,3),(0,4,5),(1,2,6)])) (RL (0,[(1,1,3),(1,2,5),(3,3,6)]))) (RN (RL (0,[(1,1,3),(2,4,5),(1,2,6)])) (RL (0,[(0,0,2),(1,5,1)]))))) (RN (RN (RN (RL (1,[])) (RL (0,[(1,1,2),(0,5,0),(1,3,5)]))) (RN (RL (1,[(1,1,2),(2,5,3)])) (RL (0,[(0,2,4),(1,5,1)])))) (RN (RN (RL (3,[(0,1,2),(1,5,3),(3,0,6)])) (RL (0,[(2,1,3),(3,2,4)]))) (RN (RL (0,[(3,0,2),(1,5,3),(1,1,3),(3,0,7)])) (RL (0,[(1,1,3),(0,4,5),(1,0,6),(2,0,3)]))))))))))
def stop_t : Tabs := (276,62,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RL (40,44)) (RL (54,52))) (RN (RL (34,2)) (RL (62,60)))) (RN (RN (RL (17,21)) (RL (48,0))) (RN (RL (11,3)) (RL (48,52))))) (RN (RN (RN (RL (5,4)) (RL (14,15))) (RN (RL (16,0)) (RL (34,0)))) (RN (RN (RL (55,47)) (RL (9,1))) (RN (RL (55,63)) (RL (9,33)))))) (RN (RN (RN (RN (RL (7,3)) (RL (35,33))) (RN (RL (23,31)) (RL (43,47)))) (RN (RN (RL (23,15)) (RL (7,37))) (RN (RL (41,44)) (RL (5,13))))) (RN (RN (RN (RL (20,52)) (RL (41,45))) (RN (RL (18,2)) (RL (7,36)))) (RN (RN (RL (12,13)) (RL (25,32))) (RL (5,1)))))) (RN (RN (RN (RN (RN (RL (46,47)) (RL (49,33))) (RN (RL (8,0)) (RL (20,4)))) (RN (RN (RL (48,32)) (RL (16,3))) (RN (RL (19,3)) (RL (38,6))))) (RN (RN (RN (RL (23,21)) (RL (42,32))) (RN (RL (7,6)) (RL (55,21)))) (RN (RN (RL (40,32)) (RL (24,32))) (RN (RL (62,63)) (RL (54,53)))))) (RN (RN (RN (RN (RL (34,32)) (RL (16,32))) (RN (RL (12,44)) (RL (17,1)))) (RN (RN (RL (35,3)) (RL (50,32))) (RN (RL (39,15)) (RL (7,4))))) (RN (RN (RN (RL (46,44)) (RL (41,33))) (RN (RL (5,37)) (RL (8,1)))) (RN (RN (RL (20,21)) (RL (10,2))) (RL (28,60))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D3 : BTree StP := BL []
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := levelEmpty
noncomputable def stop_G4x0:=[([w46,w73,w0,w6,w18],[5,3,1,18,2,4,6,25,81,69,63]),([w73,w68,w0,w6,w18],[2,3,5,1,18,6,4,14,63]),([w2,w85,w0,w71,w6],[5,3,2,9,63,27])]
noncomputable def stop_D4:=(BL stop_G4x0)
set_option maxHeartbeats 0 in theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LL stop_B stop_W stop_I3 stop_C4x0)
noncomputable def stop_G5x0:=[([w2,w4,w0,w251,w6,w18],[5,3,1,2,18,8,81,11,23,67]),([w23,w46,w2,w0,w6,w18],[5,1,3,18,11,2,4,22,23,63,67,66,74,65,68]),([w89,w28,w2,w0,w1,w6],[5,17,9,4,8,2,1,3,63,67,66]),([w199,w2,w4,w0,w6,w18],[4,11,1,3,22,2,6,66,69,67]),([w64,w46,w2,w0,w6,w18],[5,3,9,18,11,8,2,71,65,27,67,69,0]),([w73,w4,w0,w6,w18],[22,3,1,4,18,6,82,14,169,5,66,23,69,63,65,0]),([w64,w73,w4,w0,w6,w18],[8,3,9,18,22,4,66,14,5,69,74,63])]
noncomputable def stop_G5x1:=[([w46,w221,w0,w1,w6,w18],[27,3,5,2,4,8,67,63,15,18,66]),([w64,w2,w68,w0,w6,w18],[5,3,18,11,2,9,8,4,71,27,68,63,0]),([w2,w4,w0,w171,w6,w18],[5,3,1,2,11,21,8,4,23,69,67,82]),([w46,w2,w0,w171,w6,w18],[5,3,1,21,14,2,8,67,63,149,74,69]),([w15,w46,w17,w0,w6,w5],[4,1,5,12,3,2,14,18,67,17,66,9,37]),([w15,w28,w17,w0,w6,w5],[4,1,5,12,3,2,7,15,14,67,9,78]),([w15,w32,w17,w0,w6,w5],[4,1,5,12,3,2,14,18,67,17,66,9,15])]
noncomputable def stop_G5x2:=[([w15,w28,w54,w0,w6,w5],[5,4,2,1,3,13,17,14,7,66,9,67]),([w73,w4,w0,w6,w5,w18],[22,3,1,4,14,66,5,6,82,65,69,63]),([w64,w46,w17,w2,w0,w6],[11,4,17,6,3,9,5,2,25,1,42,18,70]),([w23,w2,w85,w0,w6,w13],[22,6,3,2,9,64,27,65,121,0]),([w15,w54,w69,w0,w6,w5],[2,5,4,6,1,3,13,18,14,9,70]),([w23,w2,w86,w0,w6,w13],[22,3,1,2,64,6,5,65,75])]
noncomputable def stop_G5x3:=[([w28,w2,w0,w56,w6,w5],[4,1,10,25,3,17,2,6,9,63,15,67,70]),([w32,w2,w0,w56,w6,w5],[4,1,10,25,3,17,2,6,9,70,63,15]),([w23,w2,w81,w0,w6,w18],[1,3,2,5,6,8,65,63,82,67,66]),([w15,w17,w68,w0,w6,w18],[5,1,11,3,6,4,9,14,18,47,15,67]),([w2,w69,w0,w56,w6,w5],[1,21,2,6,4,9,45,15,63,3,70,71,67]),([w2,w55,w0,w56,w6,w5],[1,21,15,6,4,9,25,2,63,67,3,71]),([w41,w2,w0,w71,w6,w13],[1,3,5,2,14,63,7,149,65,0]),([w28,w2,w85,w0,w1,w6],[15,6,1,5,3,63,9,64,0]),([w36,w2,w85,w0,w1,w13],[5,3,1,4,2,10,6,63,9,121,64]),([w15,w46,w17,w0,w6,w18],[5,1,3,11,4,14,18,9,66,47,37,70])]
noncomputable def stop_D5:=(BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BN (BL stop_G5x2) (BL stop_G5x3)))
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x1 : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x2 : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x3 : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LL stop_B stop_W stop_I4 stop_C5x1)) (LN (LL stop_B stop_W stop_I4 stop_C5x2) (LL stop_B stop_W stop_I4 stop_C5x3)))
noncomputable def stop_G6x0:=[([w36,w2,w0,w1,w6,w88,w5],[15,1,3,7,5,12,13,64,8,63]),([w89,w2,w4,w0,w1,w6],[66,8,1,4,5,15,3,12,7,11,63,143,64,9]),([w89,w2,w4,w0,w1,w3],[65,1,63,16,9,6,143,64,5,15,69])]
noncomputable def stop_G6x1:=[([w15,w155,w4,w0,w6,w5],[67,1,7,3,5,14,77,17,2,330,13,80,79]),([w2,w68,w0,w1,w6,w18],[118,1,5,2,3,4,8,21,150,11,18,100,69,111,0]),([w46,w17,w2,w0,w1,w6,w5],[6,3,12,4,1,13,5,9,21,67,8,2,17,11,100,63,0]),([w28,w17,w2,w0,w1,w6,w5],[6,3,12,4,1,13,7,67,9,8,2,5,10,11,64,100,0]),([w2,w68,w0,w1,w3,w18],[96,30,51,34,7,18,28,150,5,21,4,1,3,105,66,9,71,83]),([w32,w17,w2,w0,w1,w6,w5],[6,3,12,4,1,13,7,67,9,8,2,5,10,11,64,248,0]),([w25,w28,w2,w0,w1,w6,w5],[5,3,8,1,15,12,13,64,9,63,7,2,71]),([w25,w32,w2,w0,w1,w6,w5],[5,3,4,1,15,12,8,63,9,7,66,2,13,71]),([w23,w36,w2,w0,w6,w5,w13],[3,1,15,4,5,7,64,65,6,63]),([w89,w2,w4,w0,w1,w6,w13],[5,4,3,15,1,8,66,9,11,63,64,0]),([w89,w2,w4,w0,w1,w3,w13],[5,3,6,9,15,63,1,64,16,11,69,65])]
noncomputable def stop_G6x2:=[([w25,w2,w4,w0,w129,w6],[65,64,15,6,11,5,9,4,243,27,12]),([w23,w2,w4,w0,w6,w18],[81,3,5,1,23,11,2,8,319,22,65,67,0]),([w45,w65,w2,w4,w0,w6,w5],[1,7,11,4,65,6,9,5,66,18,82,70]),([w15,w17,w4,w0,w6,w5,w13],[5,4,1,6,3,11,7,2,66,65,9,77,0]),([w15,w17,w4,w0,w6,w5,w30],[5,4,1,6,3,2,18,66,7,65,11,9,77,0]),([w36,w2,w0,w109,w6,w5],[67,1,20,64,15,12,5,3,190,8]),([w23,w2,w123,w0,w6,w5],[65,64,2,6,4,5,9,267,27,7,12,14]),([w64,w2,w4,w0,w6,w18],[95,8,3,9,18,4,5,11,2,170,23,69,27,63,81,0])]
noncomputable def stop_G6x3:=[([w46,w2,w4,w0,w1,w6,w18],[3,1,5,2,11,21,23,96,4,18,63,66,74,65,126,71,0]),([w45,w119,w4,w0,w6,w5],[81,3,12,1,8,7,22,14,4,82,261,78,70]),([w64,w17,w2,w4,w0,w6,w5],[3,11,6,4,1,95,9,74,66,2,70,65]),([w65,w17,w2,w4,w0,w6,w5],[3,11,4,7,6,9,5,18,95,1,2,82,79,70,65]),([w15,w95,w17,w4,w0,w6],[65,1,6,5,4,17,11,9,14,23,336,66,2,37,15,3,77]),([w45,w28,w2,w0,w1,w6,w5],[1,3,12,8,7,16,2,67,10,5,13,11,70]),([w45,w32,w2,w0,w1,w6,w5],[1,3,12,8,7,16,2,67,10,5,13,11,77]),([w46,w2,w0,w1,w6,w18],[5,3,1,100,4,8,21,2,11,122,10,126,96,18,63,103,0]),([w46,w2,w0,w1,w3,w18],[103,1,21,5,3,6,30,122,8,71,63,90])]
noncomputable def stop_G6x4:=[([w23,w2,w81,w0,w6,w5],[67,1,7,3,12,5,18,22,6,318,63,70,2,73]),([w23,w2,w162,w0,w6,w5],[65,1,7,22,11,3,15,35,63,320,70,74]),([w28,w2,w0,w1,w87,w6,w13],[5,3,1,2,4,8,13,63,6,64,71,0]),([w2,w4,w0,w1,w6,w18,w272],[5,3,2,1,11,21,4,8,31,71,43,18,100,67,63,68,0]),([w2,w4,w0,w1,w6,w268],[96,2,1,3,7,4,10,5,8,13,182,181,11,75,87,70]),([w36,w41,w2,w0,w1,w6,w13],[15,1,3,5,7,6,63,65,20,24,64,113]),([w15,w17,w4,w0,w6,w5,w18],[5,4,1,13,3,6,14,66,2,9,65,77,0]),([w23,w2,w86,w0,w6,w5],[64,67,1,14,22,3,12,8,317,2,6,13,5,65,0])]
noncomputable def stop_G6x5:=[([w15,w17,w4,w0,w6,w18],[65,1,6,5,11,3,12,23,303,14,2,96,9,66,77,0]),([w23,w28,w2,w0,w6,w5],[64,67,1,7,22,3,12,15,327,4]),([w2,w55,w0,w1,w56,w3,w5],[1,16,2,6,9,8,21,25,88,4,80,68,0]),([w15,w28,w2,w0,w6,w5],[67,1,7,3,12,4,14,13,2,266,15,5,78,63,79,80,84,0]),([w15,w32,w2,w0,w6,w5],[67,1,7,3,12,4,14,13,2,294,18,78,5,15,63,79,84,0]),([w25,w2,w4,w0,w1,w20,w13],[5,9,63,1,15,69,3,65]),([w64,w2,w4,w0,w6,w5,w18],[5,8,3,18,1,11,2,66,4,13,9,71,69,63,74,0]),([w25,w2,w4,w0,w1,w24,w13],[5,9,15,8,31,63,1,64,65,69]),([w64,w2,w4,w0,w3,w6,w18],[8,3,5,9,30,19,32,65,6,27,82,63,74]),([w41,w28,w2,w0,w1,w6,w13],[1,3,15,5,7,63,10,20,64,65,100,0]),([w2,w4,w0,w1,w6,w24,w18],[5,1,2,3,6,11,65,31,63,8,28,70,111]),([w45,w23,w17,w4,w0,w6,w5],[3,12,9,8,70,65,2,74,15,1,14,18,67])]
noncomputable def stop_G6x6:=[([w15,w17,w4,w0,w20,w6,w5],[1,5,17,67,15,14,9,70,2,65,18]),([w2,w4,w85,w0,w1,w6,w13],[22,6,3,2,1,64,11,9,63,65,0]),([w2,w4,w85,w0,w1,w3,w13],[5,6,3,2,10,9,63,1,64,11,66,69,121]),([w65,w54,w2,w4,w0,w6,w5],[8,3,11,18,7,9,5,95,4,1,2,82,66,63,64,71]),([w32,w2,w0,w1,w56,w3,w5],[4,1,16,2,9,10,17,8,6,25,88,7,80,72,0]),([w15,w17,w4,w0,w6,w24,w5],[5,1,17,31,2,24,67,15,7,77,9,65]),([w15,w54,w4,w0,w6,w5],[66,1,4,6,2,5,13,3,17,18,7,9,23,269,68,92]),([w76,w65,w2,w4,w0,w6,w5],[1,8,3,11,18,15,2,66,4,5,82,9,71,64,63,65]),([w2,w4,w86,w0,w1,w6,w13],[5,1,3,2,64,63,65,69,0]),([w134,w28,w2,w0,w1,w6,w13],[15,9,5,3,8,1,63,64,20,7,65]),([w73,w2,w4,w0,w6,w5],[66,4,1,3,14,63,82,235,95,69,65])]
noncomputable def stop_G6x7:=[([w15,w17,w4,w81,w0,w6,w5],[5,1,17,7,67,77,2,9,37,65]),([w25,w23,w2,w86,w0,w6,w5],[5,9,6,1,15,12,14,13,3,64,22,2,8,65,0]),([w2,w161,w0,w1,w6,w5,w13],[4,22,3,1,2,6,63,13,8,12,64,71]),([w2,w4,w0,w56,w6,w5,w13],[4,1,15,3,66,10,2,9,6,7,63,65,74,64,0]),([w2,w4,w0,w56,w6,w5,w30],[4,1,66,10,15,3,2,9,6,63,73,72,82,0]),([w15,w17,w4,w0,w6,w5,w39],[5,1,2,14,9,15,67,18,77,17,3,66]),([w17,w2,w68,w0,w1,w6,w18],[3,11,6,1,4,7,5,9,21,2,34,42,8,20,111,70,96,64,67,0]),([w17,w2,w68,w0,w1,w3,w18],[3,18,19,21,5,9,6,4,7,2,34,1,42,70,96,64,67]),([w15,w2,w4,w0,w6,w39,w13],[1,3,7,4,66,14,17,8,31,68,79,65]),([w23,w17,w2,w81,w0,w6,w5],[3,12,1,7,6,70,74,9,2,67,63,0]),([w2,w4,w0,w71,w6,w5,w13],[5,3,1,2,8,64,7,63,14,12,65,0]),([w36,w41,w2,w0,w1,w13],[91,1,2,3,10,4,20,5,198,64,6,24,63,113,65,0])]
noncomputable def stop_G6x8:=[([w2,w4,w0,w1,w20,w6,w18],[5,1,3,2,6,11,23,111,63,65]),([w46,w17,w2,w0,w1,w6,w18],[3,1,4,6,17,100,8,9,21,2,5,103,70,63,0]),([w25,w65,w2,w4,w0,w6,w13],[5,9,8,3,16,11,63,4,79,27,69]),([w46,w17,w2,w0,w1,w3,w18],[14,3,21,19,9,5,4,6,17,100,18,2,1,70,87]),([w28,w2,w0,w1,w6,w88,w5],[15,1,3,7,5,12,6,8,63,13,10,64]),([w2,w68,w0,w1,w6,w5,w18],[5,3,2,1,6,4,11,21,13,71,8,18,7,75,68,69]),([w28,w2,w0,w71,w6,w5,w13],[15,1,3,5,7,14,63,8,2,13,12,64,0]),([w2,w68,w0,w1,w3,w6,w18],[5,3,30,6,1,4,19,9,111,64,21,70,75,69]),([w32,w2,w0,w1,w6,w88,w5],[16,1,3,7,12,5,13,6,63,8,2,10,64]),([w25,w23,w2,w4,w0,w6,w13],[5,9,3,8,15,64,22,12,65,27,63,0])]
noncomputable def stop_G6x9:=[([w15,w2,w69,w0,w6,w5,w13],[1,3,4,6,11,15,34,7,14,5,13,2,46,24,70,63,67,85,0]),([w15,w2,w55,w0,w6,w5,w30],[1,18,3,4,6,13,15,2,14,63,5,70,67]),([w15,w28,w2,w0,w6,w5,w13],[1,3,4,11,2,14,7,34,15,66,5,13,46,12,63,68,67,80,0]),([w15,w32,w2,w0,w6,w5,w30],[1,3,18,4,13,15,14,2,63,66,5,67,68]),([w28,w2,w0,w1,w6,w39,w13],[1,5,7,3,2,4,8,63,64,20,66]),([w73,w2,w4,w0,w6,w5,w13],[1,3,4,66,14,7,63,65,69,82,95]),([w15,w54,w4,w0,w6,w5,w13],[5,4,1,13,3,2,6,66,9,14,65,0]),([w23,w28,w2,w0,w6,w5,w13],[22,3,1,15,13,7,14,63,4,2,12,64,65]),([w2,w4,w81,w0,w1,w6,w18],[5,1,3,2,6,11,23,65,63,111,70,0])]
noncomputable def stop_G6x10:=[([w36,w209,w2,w0,w6,w5],[67,1,7,31,15,24,5,322,63,68]),([w2,w4,w0,w1,w6,w18,w39],[5,3,2,1,81,11,4,63,8,18,71,66]),([w76,w28,w2,w0,w1,w6,w5],[1,3,8,16,17,2,10,11,7,5,12,34,14,13,65,70,80,0]),([w25,w65,w2,w4,w0,w6],[65,63,9,5,11,15,8,237,7,17,4,27]),([w58,w32,w2,w0,w1,w6,w5],[1,3,8,16,10,13,2,63,70,11,80,66,0])]
noncomputable def stop_G6x11:=[([w136,w2,w4,w0,w1,w6,w13],[5,1,3,4,2,63,64,8,65,69]),([w25,w2,w69,w0,w1,w6,w13],[5,3,15,4,1,6,11,9,69,8,12,64]),([w25,w2,w55,w0,w1,w6,w30],[5,3,4,2,1,63,6,19,15,9,64,12]),([w23,w41,w2,w0,w6,w13],[64,22,3,1,2,6,14,7,268,66,4,24,113,75,95,65,0]),([w46,w2,w0,w1,w6,w5],[67,1,3,12,6,5,4,2,13,63,122,8,100,126]),([w28,w54,w2,w0,w1,w6,w5],[4,3,17,6,1,13,10,100,9,8,2,5,14,11,7,63,0]),([w28,w2,w0,w71,w6,w5],[99,67,1,7,15,3,5,12,8,64]),([w32,w2,w0,w71,w6,w5],[99,67,1,7,16,3,5,12,8,64])]
noncomputable def stop_G6x12:=[([w64,w17,w2,w4,w0,w6,w18],[8,3,9,11,5,6,20,65,2,74,56,66,0]),([w23,w17,w2,w4,w0,w6,w18],[1,3,11,8,81,74,9,65,2,67,0]),([w2,w4,w0,w71,w6,w5],[64,2,3,1,67,7,12,5,326])]
noncomputable def stop_G6x13:=[([w46,w2,w0,w1,w6,w5,w18],[5,3,1,2,4,6,11,21,13,71,8,18,12,68,67,63]),([w54,w2,w69,w0,w1,w6,w5],[3,7,6,4,1,11,34,21,9,5,2,55,8,18,13,69,96,0]),([w76,w2,w69,w0,w1,w6,w5],[1,3,6,16,4,2,21,34,11,13,5,24,8,18,67,85,0]),([w25,w28,w2,w0,w1,w6,w13],[5,3,15,1,8,7,11,63,65,9,64]),([w46,w2,w0,w1,w3,w6,w18],[5,3,1,30,4,6,19,103,9,8,21,63,68,100,247]),([w58,w2,w55,w0,w1,w6,w5],[1,3,6,19,21,4,16,2,13,63,80,67,71,68,0]),([w25,w32,w2,w0,w1,w6,w30],[5,3,1,7,4,12,15,8,63,9,2,11,64,66,71]),([w2,w124,w0,w1,w6,w5],[67,1,20,3,12,4,22,2,8,13,281,63,68]),([w2,w4,w0,w56,w6,w5],[66,4,1,74,6,3,21,17,7,11,2,25,15,274,68,63,73]),([w2,w161,w0,w1,w6,w5],[67,1,7,3,22,4,12,2,6,11,13,251,8,63,74])]
noncomputable def stop_D6:=(BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BL stop_G6x2)) (BN (BL stop_G6x3) (BL stop_G6x4))) (BN (BN (BN (BL stop_G6x5) (BL stop_G6x6)) (BN (BL stop_G6x7) (BL stop_G6x8))) (BN (BL stop_G6x9) (BN (BN (BL stop_G6x10) (BL stop_G6x11)) (BN (BL stop_G6x12) (BL stop_G6x13))))))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x2 : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x3 : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x4 : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x5 : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x6 : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x7 : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x8 : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x9 : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x10 : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x11 : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x12 : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x13 : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LL stop_B stop_W stop_I5 stop_C6x2)) (LN (LL stop_B stop_W stop_I5 stop_C6x3) (LL stop_B stop_W stop_I5 stop_C6x4))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x5) (LL stop_B stop_W stop_I5 stop_C6x6)) (LN (LL stop_B stop_W stop_I5 stop_C6x7) (LL stop_B stop_W stop_I5 stop_C6x8))) (LN (LL stop_B stop_W stop_I5 stop_C6x9) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x10) (LL stop_B stop_W stop_I5 stop_C6x11)) (LN (LL stop_B stop_W stop_I5 stop_C6x12) (LL stop_B stop_W stop_I5 stop_C6x13))))))
noncomputable def stop_G7x0:=[([w154,w4,w0,w1,w6,w5],[66,8,1,10,64,2,138,4,7,11,3,13,17,63,78]),([w2,w4,w0,w1,w3,w87,w13],[65,8,1,2,64,129,3,20,7,16,5,63,6,9,0]),([w136,w2,w4,w0,w1,w6,w5],[99,64,2,1,3,24,5,6,91,8,13,75,71,0]),([w2,w4,w0,w1,w20,w6,w5,w13],[5,3,1,2,6,7,64,13,20,63,33,69,65,0]),([w23,w41,w2,w0,w6,w5],[66,1,14,68,22,265,12,6,3,8,2,4,104,78,0]),([w23,w36,w2,w0,w6,w5],[22,3,1,12,7,81,15,4,11,323,8,23,65,2,38,6,68,63,0])]
noncomputable def stop_G7x1:=[([w145,w2,w4,w0,w1,w6,w5],[65,64,1,8,15,7,5,135,11,13,6,4,63]),([w145,w2,w4,w0,w1,w3,w5],[65,63,1,16,7,6,135,15,8,66,9,20,71]),([w95,w2,w4,w0,w1,w3,w6],[65,64,1,20,15,6,116,16,63,17,7,9,66,69]),([w95,w17,w2,w4,w0,w1,w6],[66,1,8,7,4,11,12,3,74,23,6,9,116,81,20,15,5,63,82,92,0]),([w25,w2,w4,w0,w1,w6,w5,w13],[5,6,9,2,4,1,11,3,13,15,64,8,63,0]),([w95,w17,w2,w4,w0,w1,w3],[66,82,19,9,12,6,7,14,23,4,3,15,116,21,92,87,64]),([w25,w2,w4,w0,w1,w6,w5,w30],[5,9,4,2,13,63,1,64,15,65,7,79,69,71,0])]
noncomputable def stop_G7x2:=[([w15,w17,w4,w0,w6,w5],[78,1,17,4,6,162,23,2,15,14,5,13,7,65,9,77,66,3,0]),([w2,w4,w0,w1,w3,w6,w39,w13],[5,3,2,9,33,7,4,63,1,64,16,69,79,65]),([w11,w104,w4,w0,w1,w5],[64,67,18,10,27,4,186,11,28,12,75,76,83,79,73]),([w15,w2,w4,w0,w3,w6,w5,w13],[4,1,6,3,19,2,7,66,14,9,65,30,63,79,82,68,67]),([w2,w4,w0,w1,w6,w24,w5,w13],[5,3,2,1,6,7,64,8,31,63,13,65,69,0]),([w2,w4,w0,w129,w6,w5],[64,2,108,4,14,66,1,6,7,5,3,89,0]),([w25,w36,w2,w4,w0,w1,w5],[99,65,1,15,5,10,24,12,13,26,7,6,2,38,4,68,79,63,107])]
noncomputable def stop_G7x3:=[([w45,w23,w2,w4,w0,w6,w5],[81,1,3,12,7,8,23,2,321,65,5,67,73,78,0]),([w104,w4,w0,w1,w6,w5],[66,27,8,10,64,2,153,4,7,5,11,3,13,12,75]),([w17,w2,w4,w0,w1,w6,w5,w18],[6,9,11,4,5,1,10,66,3,13,74,2,8,101,65,77,0]),([w17,w2,w4,w0,w1,w3,w5,w18],[6,9,19,10,18,4,1,66,98,3,14,2,65,70,67]),([w72,w17,w4,w0,w1,w3,w6,w5],[9,6,4,1,2,19,66,65,20,82,8,7,74]),([w2,w4,w0,w1,w3,w6,w5,w18],[5,4,1,30,3,66,6,19,9,101,8,65,63,68,95])]
noncomputable def stop_G7x4:=[([w15,w2,w4,w0,w6,w5,w39],[81,1,14,4,3,17,2,67,15,185,77,68,66,0]),([w76,w2,w4,w0,w1,w3,w6,w5],[3,4,1,2,20,16,6,7,66,8,9,5,82,65,68,75,142]),([w54,w2,w4,w0,w1,w3,w6,w5],[9,6,20,4,1,19,66,82,65,2,8,7,74]),([w25,w60,w2,w4,w0,w1,w6,w5],[3,13,22,4,9,12,81,24,10,37,1,63,7,5,6,60,2]),([w2,w4,w0,w1,w3,w5,w180],[65,15,6,18,9,4,23,1,2,19,10,24,12,14,3,167,16,98,90,83]),([w2,w4,w0,w1,w6,w5,w180],[65,1,8,15,66,11,174,2,21,3,6,13,16,23,12,24,9,18,81,75,71,74])]
noncomputable def stop_G7x5:=[([w135,w2,w4,w0,w1,w6,w5],[66,8,1,74,4,3,11,12,23,7,6,9,13,130,81,15,5,2,82,75,92]),([w135,w2,w4,w0,w1,w3,w5],[66,82,19,9,6,4,18,23,71,3,15,130,5,21,83,90,92]),([w41,w2,w4,w0,w1,w3,w6,w13],[1,2,3,6,7,5,20,64,63,16,9,4,24,65,69,113]),([w36,w2,w4,w0,w1,w6,w5,w13],[15,1,3,7,5,4,13,63,64,65,6,97,0]),([w156,w2,w4,w0,w1,w6,w5],[65,1,8,7,11,66,16,240,3,23,13,5,74,15,12,81,82]),([w156,w2,w4,w0,w1,w3,w5],[65,1,23,4,19,6,88,18,98,3,50,66,71]),([w15,w2,w4,w0,w6,w24,w5],[91,1,17,31,24,6,2,23,77,333,7,68,72,65,0]),([w2,w4,w0,w109,w3,w6,w5],[66,75,1,16,32,8,12,154,2,5,6,3,9,11,68])]
noncomputable def stop_G7x6:=[([w2,w4,w0,w1,w3,w6,w132,w5],[5,8,1,20,3,2,6,7,64,16,9,63,65]),([w2,w123,w4,w0,w1,w6,w5],[65,64,2,1,6,5,4,11,156,9,7,13,10,75,0]),([w2,w123,w4,w0,w1,w3,w5],[65,64,2,156,14,10,6,4,5,1,9,7,75,66,69]),([w28,w2,w0,w1,w3,w6,w5],[67,7,1,3,4,5,6,19,12,2,117,20,63,8,16,9,64]),([w23,w17,w2,w4,w0,w6,w5],[81,3,12,7,9,11,8,23,5,284,22,65,2,1,73,0]),([w25,w23,w2,w4,w0,w6,w5],[81,5,3,13,8,9,12,329,15,11,22,7,27,2,38,65,24,14,107,0]),([w2,w4,w0,w1,w6,w18],[95,1,8,20,110,3,2,5,4,21,12,11,23,96,18,66,65,101,0]),([w2,w4,w0,w1,w3,w18],[101,110,4,18,23,95,1,5,3,2,28,96,103,6,90,83,0]),([w25,w15,w2,w4,w0,w6,w5],[65,1,6,4,17,14,66,253,11,2,15,9,7,3,24,67,81,79,91]),([w2,w4,w164,w1,w3,w6,w5],[64,2,1,6,4,20,9,12,66,108,63,5,16,7,65,69])]
noncomputable def stop_G7x7:=[([w137,w2,w4,w0,w1,w6,w5],[70,1,12,3,22,13,10,75,7,2,11,232,72,35,77,87]),([w133,w2,w4,w0,w1,w6,w5],[81,1,4,10,13,22,31,75,2,7,229,5,6,35,12,77]),([w205,w2,w4,w0,w1,w6,w5],[77,159,1,5,12,2,203,3,7,15,6,9,4,8,13,75,72,179,0]),([w185,w2,w4,w0,w1,w6,w5],[77,159,1,10,31,2,24,4,22,7,178,6,5,35,70,8,13]),([w155,w2,w4,w0,w1,w6,w5],[77,1,3,7,6,8,11,10,67,5,176,13,74,87,65,75,72,0]),([w222,w2,w4,w0,w1,w6,w5],[65,8,1,67,10,180,16,74,11,3,13,15,77,87,75,73]),([w2,w4,w0,w1,w3,w6,w88,w5],[5,6,1,20,3,2,12,8,64,16,9,75,7]),([w25,w100,w2,w4,w0,w1,w6],[65,64,15,8,1,5,136,17,4,6,9,11,63,71,0]),([w25,w102,w2,w4,w0,w1,w6],[65,108,2,1,8,5,64,15,20,6,9,4,63,71,0]),([w25,w100,w2,w4,w0,w1,w3],[65,64,15,6,136,4,5,9,17,16,1,63,14,10,69,0])]
noncomputable def stop_G7x8:=[([w15,w2,w4,w0,w20,w6,w5],[67,1,7,18,3,77,2,17,15,70,13,14,183,68,63,65,0]),([w25,w2,w4,w0,w1,w20,w5],[63,1,5,14,9,64,12,23,15,338,17,7,11,6,33,73,65,69,71,0]),([w25,w2,w4,w0,w1,w24,w5],[99,5,9,12,15,1,6,8,13,91,64,31,7,2,65,69,71,0]),([w134,w2,w4,w0,w1,w6,w5],[65,63,1,15,8,5,307,6,9,7,2,24,13,64,75,73,71]),([w2,w4,w0,w1,w87,w6,w13],[65,8,1,2,5,3,64,129,11,13,12,63,71,0]),([w2,w4,w0,w1,w87,w6,w30],[65,63,1,2,8,108,5,12,7,20,64,86,71]),([w28,w2,w0,w1,w3,w6,w5,w13],[5,3,1,4,2,6,20,7,63,16,9,8,19,64,12,71])]
noncomputable def stop_G7x9:=[([w15,w36,w2,w4,w0,w6,w5],[91,1,65,7,2,325,15,17,23,68,6,70,115]),([w2,w69,w0,w1,w3,w6,w5,w13],[5,3,4,2,1,6,20,7,69,16,19,9,24,64,63,71]),([w77,w2,w4,w0,w1,w6,w5,w13],[4,1,3,16,7,101,10,19,6,66,30,8,63,65,74,72,67]),([w17,w2,w4,w0,w1,w6,w5,w13],[6,9,5,4,11,1,7,3,66,10,2,8,14,13,65,63,92,74,77,0]),([w45,w2,w4,w0,w1,w6,w5,w13],[4,1,3,7,16,65,8,2,66,5,10,11,13,101,74,77,0]),([w17,w2,w4,w0,w1,w6,w5,w30],[9,4,7,19,6,5,3,66,1,10,73,2,8,13,95,74,77,0]),([w17,w2,w4,w0,w1,w3,w5,w13],[9,4,5,1,19,14,6,10,7,66,3,2,18,65,71,98,70,67]),([w45,w2,w4,w0,w1,w6,w5,w30],[1,3,4,7,16,66,19,10,2,8,65,5,13,73,74,77,0]),([w45,w2,w4,w0,w1,w3,w5,w13],[1,4,3,2,16,10,66,14,19,65,5,40,6,9,18,71,98,70,67]),([w2,w4,w86,w0,w1,w6,w5],[99,64,67,1,24,5,2,3,6,13,10,65,72,0]),([w2,w4,w81,w0,w1,w6,w5],[77,63,1,5,12,7,2,3,165,6,13,74,72,0]),([w2,w4,w162,w0,w1,w6,w5],[65,63,1,15,7,22,172,77,13,75,74,73,0])]
noncomputable def stop_G7x10:=[([w2,w4,w0,w1,w3,w132,w5],[64,2,1,8,17,3,63,66,7,285,5,16,6,9,11,28]),([w2,w4,w0,w1,w6,w132,w5],[64,2,1,3,4,7,5,8,17,66,289,63,11,13]),([w2,w4,w0,w1,w3,w262,w5],[64,82,30,6,19,7,9,5,4,18,213,88]),([w2,w4,w0,w1,w56,w3,w5],[66,1,4,16,2,17,9,6,25,20,21,59,74,3,23,7,315,83,90,98,142,0]),([w45,w17,w4,w0,w1,w3,w5],[65,6,9,19,14,17,4,2,23,160,15,10,5,22,1,3,70,78,98]),([w77,w17,w4,w0,w1,w6,w5],[65,6,9,20,19,16,4,10,30,1,278,73,74,67,8,29,70,66]),([w72,w17,w4,w0,w1,w6,w5],[66,8,1,2,10,11,74,4,3,13,17,7,23,128,73,9,64,81]),([w72,w17,w4,w0,w1,w3,w5],[66,1,4,2,19,6,14,10,9,98,128,23,67,77,73]),([w45,w17,w4,w0,w1,w6,w5],[65,6,9,11,4,2,12,160,15,23,10,74,1,13,73,3,8,77,78,0]),([w2,w4,w0,w1,w253,w3,w5],[69,74,2,20,6,4,1,5,19,9,88,50,40,21]),([w2,w4,w0,w1,w71,w3,w5],[64,2,1,80,7,12,14,106,5,10,3,75,0])]
noncomputable def stop_G7x11:=[([w41,w2,w4,w0,w1,w6,w13],[64,1,2,3,22,6,7,10,144,66,20,63,4,24,11,92,65,75,0]),([w41,w2,w4,w0,w1,w6,w30],[66,1,63,10,2,201,5,7,72,4,32,3,11,75,73,65]),([w41,w2,w4,w0,w1,w3,w13],[63,66,1,10,14,144,5,2,6,3,7,24,64,92,71,113,0]),([w36,w2,w0,w1,w6,w24,w5],[65,1,63,15,7,5,177,4,72,8,13,24]),([w36,w2,w4,w0,w1,w5,w13],[99,1,3,2,5,4,10,7,64,91,6,38,28,63,65,66,97,0]),([w142,w2,w4,w0,w6,w5],[81,22,4,10,11,12,20,3,8,1,305,2,64,73]),([w17,w2,w4,w81,w0,w1,w6,w5],[9,7,13,5,1,67,65,77,2,74,11,63,70,0]),([w32,w2,w0,w1,w71,w3,w5],[80,1,10,14,16,7,3,12,75,106,5,84,64,0]),([w36,w41,w2,w0,w1,w6,w5],[63,1,15,3,4,12,5,6,13,197,67,68,54,44,2,84,65,104,0]),([w119,w2,w4,w0,w6,w5],[81,12,4,1,14,260,7,13,22,8,68,3,73,70,0]),([w36,w2,w0,w1,w20,w6,w5],[65,63,1,15,7,5,334,72,6,13]),([w65,w2,w4,w0,w6,w5],[63,10,16,9,7,236,4,11,1,5,6,95,2,3,73,68,0])]
noncomputable def stop_G7x12:=[([w54,w2,w4,w0,w1,w6,w5,w13],[6,3,1,4,11,5,7,10,66,9,2,8,14,13,92,63,65,74,0]),([w76,w2,w4,w0,w1,w6,w5,w13],[4,1,3,16,2,8,66,10,11,13,5,14,65,64,74,0]),([w58,w2,w4,w0,w1,w6,w5,w30],[1,3,4,19,10,16,66,2,63,13,73,69,0]),([w15,w2,w55,w0,w1,w3,w5,w30],[1,6,3,8,34,18,15,2,14,10,85,71,5,4,9,63,80,70,0])]
noncomputable def stop_G7x13:=[([w2,w4,w0,w1,w6,w5,w181],[64,67,2,1,7,31,5,335,12,69,13,72,84]),([w2,w4,w0,w1,w6,w5,w182],[63,5,1,31,2,4,7,8,13,12,295,67,64,24,84,69]),([w2,w69,w0,w1,w6,w5,w13],[64,2,1,3,4,5,8,10,7,133,11,34,69,118,13,24,66,84,0]),([w2,w55,w0,w1,w6,w5,w30],[64,2,1,3,4,5,7,19,10,206,70,63,79,13,73,84,0]),([w2,w69,w0,w1,w3,w5,w13],[64,88,2,19,1,4,133,69,10,5,79,3,24,83]),([w2,w55,w0,w1,w3,w5,w13],[63,88,2,19,10,3,4,5,1,222,64,79,24,84]),([w60,w2,w4,w0,w1,w6,w5,w13],[3,1,7,4,22,2,81,13,10,63,125,5,12,118]),([w2,w4,w0,w1,w3,w88,w5],[64,67,2,1,7,191,14,10,5,3,12,6,8,11,66,69]),([w2,w4,w0,w1,w6,w88,w5],[64,2,1,3,8,7,22,12,66,195,75,11,44,13,84,0])]
noncomputable def stop_G7x14:=[([w15,w32,w2,w0,w1,w3,w5,w30],[1,3,34,14,15,18,80,10,2,66,82,71,5,9,63,68,67,0]),([w95,w2,w4,w0,w1,w6],[64,116,17,4,66,1,20,15,8,3,63,73]),([w28,w2,w0,w1,w6,w5,w13],[5,1,3,4,2,6,7,11,10,63,117,8,13,15,34,84,100,64,36,12,0]),([w32,w2,w0,w1,w6,w5,w30],[63,1,2,10,3,13,4,6,5,7,139,84,67,8,68,0]),([w28,w2,w0,w1,w3,w5,w13],[63,88,6,2,14,10,117,4,5,1,3,8,20,7,12,64]),([w32,w2,w0,w1,w3,w5,w62],[64,88,106,14,10,4,63,71,27,13,12,102]),([w28,w2,w0,w1,w3,w5,w62],[64,88,106,14,10,4,63,71,27,13,12,102]),([w32,w2,w0,w1,w3,w5,w13],[63,88,6,2,14,10,1,3,4,5,224,8,11,36,7,12,64,84]),([w28,w2,w4,w0,w1,w6,w5,w13],[15,1,3,7,5,63,64,4,2,13,12,65,84,71,0]),([w25,w2,w4,w0,w1,w20,w6,w5],[5,9,2,6,1,13,69,12,24,65,15,7,63,0]),([w25,w2,w4,w0,w1,w6,w24,w5],[5,9,2,8,1,6,12,31,63,15,24,64,7,13,65,69,0])]
noncomputable def stop_G7x15:=[([w17,w2,w4,w0,w1,w20,w6,w5],[9,17,70,1,23,5,13,22,67,2,11,7,65,63,0]),([w45,w2,w4,w0,w1,w20,w6,w5],[1,3,17,70,23,15,13,2,65,5,16,11,7,75]),([w15,w2,w4,w0,w6,w5,w13],[66,4,1,14,3,11,15,6,7,271,2,91,81,63,13,65,79,68,0]),([w15,w2,w4,w0,w6,w5,w30],[66,1,4,14,3,19,15,2,6,7,262,67,13,70,63,79,68,65,0]),([w2,w4,w0,w1,w6,w39,w13],[64,2,1,3,17,22,4,7,10,8,152,66,11,63,20,65,0]),([w2,w4,w0,w1,w6,w39,w30],[64,67,1,2,3,5,308,69,11,79]),([w2,w4,w0,w1,w3,w39,w13],[64,2,63,1,3,10,17,14,5,152,66,28,16,33,4,69]),([w25,w2,w4,w86,w0,w1,w6,w5],[5,9,2,1,6,13,12,64,15,63,24,65,69,71,0])]
noncomputable def stop_G7x16:=[([w65,w2,w4,w0,w6,w5,w13],[63,16,9,8,10,238,5,7,6,1,3,11,95,4,13,2,69,0]),([w15,w17,w4,w0,w3,w6,w5],[65,9,6,5,7,29,2,4,17,1,15,14,162,66,67,89,77,0]),([w23,w2,w4,w0,w6,w5,w13],[81,22,3,1,11,8,2,324,13,38,7,14,12,97,64,66,0]),([w17,w2,w4,w0,w1,w6,w24,w5],[9,17,5,8,1,13,23,24,22,31,67,77,2,11,7,65,70,63,0]),([w45,w2,w4,w0,w1,w6,w24,w5],[1,17,31,8,15,24,65,67,23,5,70,16,13,11,7,74]),([w2,w4,w0,w1,w6,w5,w270],[99,64,2,1,3,7,5,91,4,13,67,8,54,84,71,65])]
noncomputable def stop_G7x17:=[([w2,w4,w0,w1,w56,w3,w5,w30],[4,1,16,66,2,25,9,6,88,3,45,74,75,72,82,0]),([w104,w4,w0,w1,w3,w6,w5],[64,67,27,2,7,153,16,5,6,3,20,12,4,9,69]),([w2,w4,w0,w1,w177,w6,w5],[66,67,1,10,7,2,193,16,4,29,72,5,3,12,84,63])]
noncomputable def stop_G7x18:=[([w2,w4,w0,w1,w6,w5,w13,w182],[5,3,2,1,4,8,63,6,31,13,64,12,84,69,71,0]),([w28,w2,w4,w0,w1,w6,w5],[99,64,67,1,7,15,5,3,12,4,13,84,0]),([w32,w2,w4,w0,w1,w6,w5],[99,64,67,1,7,16,10,4,2,5,3,13,12,72,0]),([w15,w32,w2,w0,w1,w3,w5],[80,1,10,14,12,3,67,290,17,84,26,82,78,68,0]),([w17,w2,w4,w0,w1,w6,w18],[74,6,9,12,20,3,11,23,5,4,92,110,2,96,101,8,1,66,0]),([w17,w2,w4,w0,w1,w3,w18],[74,6,9,19,18,3,23,92,4,110,96,2,103,66,70,67,0]),([w58,w32,w2,w0,w1,w3,w5],[80,14,1,10,71,16,19,3,4,2,220,25,63,70,8,64,76,0])]
noncomputable def stop_G7x19:=[([w36,w2,w4,w0,w108,w6,w5],[99,65,1,7,15,5,75,68,8,63]),([w2,w4,w164,w1,w6,w5],[64,2,1,66,8,108,10,4,13,5,3,7,12,63]),([w2,w4,w0,w1,w6,w5,w18],[66,1,8,3,5,2,4,11,110,23,13,81,18,63,65,71,96,68,101,92,0]),([w28,w2,w0,w1,w6,w5],[117,4,12,5,91,15,6,1,7,10,84,13,3,2,8,11,75,64,0]),([w25,w2,w4,w0,w1,w6,w13],[65,8,1,5,15,3,7,24,12,134,11,64,6,9,13,22,14,0]),([w2,w4,w0,w1,w3,w5,w18],[66,1,4,19,5,30,3,18,21,71,6,9,23,110,90,83,98]),([w2,w4,w0,w1,w3,w6,w18],[65,1,8,7,5,30,3,19,110,6,103,96,9,11,101,66,111,75,63,92,0]),([w32,w2,w0,w1,w6,w5],[5,4,1,3,7,99,6,2,12,10,84,13,67,16,139,8,11,64,91,0]),([w25,w2,w4,w0,w1,w6,w30],[65,8,1,5,7,2,24,12,19,63,4,208,15,6,9,69,71,79,0]),([w28,w2,w0,w1,w3,w5],[106,14,10,80,1,75,4,2,84,11,94,79]),([w25,w2,w4,w0,w1,w3,w13],[65,15,6,9,19,14,24,12,7,4,10,71,63,134,27,5,64,88,0])]
noncomputable def stop_G7x20:=[([w2,w4,w0,w1,w20,w5,w13],[64,2,1,3,63,14,5,7,23,337,118,11,4,33,6,12,69,71,0]),([w2,w4,w0,w1,w24,w5,w13],[99,1,5,3,2,6,7,64,91,8,31,4,69,28,12,71,0]),([w58,w2,w124,w0,w1,w3,w5],[63,74,18,4,161,25,21,3,71,76,19,80,70]),([w2,w4,w0,w109,w6,w5],[66,1,14,68,22,154,2,3,6,12,11,20,73,83,0]),([w73,w2,w4,w0,w1,w3,w5],[66,82,25,1,3,21,226,14,63,4,6,90,73,158,0])]
noncomputable def stop_G7x21:=[([w2,w4,w0,w1,w179,w6,w5],[64,1,15,8,17,73,287,6,63,5,3,13,7,2,9]),([w58,w2,w55,w0,w1,w3,w5],[63,19,1,3,2,21,71,18,4,16,8,219,25,80,76,68,70,0])]
noncomputable def stop_G7x22:=[([w2,w4,w0,w169,w6,w5],[81,22,4,10,12,242,2,8,3,1,11,7,13,68,72]),([w76,w2,w4,w0,w1,w3,w5],[125,4,1,18,21,3,7,98,19,6,17,9,8,23,166,5,25,26,2,15,200,28,83,90,194,65]),([w2,w124,w0,w1,w3,w5],[80,1,10,18,75,20,161,12,4,22,2,8,3,11,94,0]),([w58,w2,w234,w0,w1,w3,w5],[70,74,19,85,279,25,4,76,3,21,71,63,98]),([w58,w2,w4,w0,w1,w6,w5],[66,8,1,3,16,19,4,7,74,276,70,2,63,13,68,67,71,65,0]),([w76,w2,w4,w0,w1,w6,w5],[66,1,8,3,16,17,4,23,74,11,7,2,252,81,5,13,82,75,68,65,0]),([w17,w2,w4,w0,w1,w6,w5,w39],[3,13,12,4,9,5,21,67,1,81,66,2,17,10,74,70,0]),([w45,w2,w4,w0,w1,w6,w5,w39],[1,3,12,4,16,2,81,13,10,67,5,17,66,70]),([w54,w2,w4,w0,w1,w6,w5],[66,8,1,17,23,11,132,74,4,6,5,3,81,2,9,7,13,63,92,82,0]),([w157,w2,w4,w0,w1,w6,w5],[63,74,9,6,13,10,217,5,15,4,1,65,2,7,73,79,78,69]),([w54,w2,w4,w0,w1,w3,w5],[66,82,19,9,6,7,4,18,23,17,3,132,92,21,28,71,90,83]),([w154,w4,w0,w1,w3,w6,w5],[63,66,1,4,2,138,6,20,16,17,3,9,7,73,69])]
noncomputable def stop_D7:=(BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BN (BN (BN (BL stop_G7x4) (BL stop_G7x5)) (BL stop_G7x6)) (BN (BN (BL stop_G7x7) (BL stop_G7x8)) (BL stop_G7x9)))) (BN (BN (BN (BL stop_G7x10) (BL stop_G7x11)) (BN (BN (BL stop_G7x12) (BL stop_G7x13)) (BL stop_G7x14))) (BN (BN (BN (BL stop_G7x15) (BL stop_G7x16)) (BL stop_G7x17)) (BN (BN (BL stop_G7x18) (BL stop_G7x19)) (BN (BL stop_G7x20) (BN (BL stop_G7x21) (BL stop_G7x22)))))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x5 : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x6 : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x7 : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x8 : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x9 : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x10 : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x11 : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x12 : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x13 : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x14 : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x15 : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x16 : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x17 : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x18 : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x19 : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x20 : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := rfl
theorem stop_C7x21 : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x22 : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LN (LL stop_B stop_W stop_I6 stop_C7x2) (LL stop_B stop_W stop_I6 stop_C7x3))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x4) (LL stop_B stop_W stop_I6 stop_C7x5)) (LL stop_B stop_W stop_I6 stop_C7x6)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x7) (LL stop_B stop_W stop_I6 stop_C7x8)) (LL stop_B stop_W stop_I6 stop_C7x9)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x10) (LL stop_B stop_W stop_I6 stop_C7x11)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x12) (LL stop_B stop_W stop_I6 stop_C7x13)) (LL stop_B stop_W stop_I6 stop_C7x14))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x15) (LL stop_B stop_W stop_I6 stop_C7x16)) (LL stop_B stop_W stop_I6 stop_C7x17)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x18) (LL stop_B stop_W stop_I6 stop_C7x19)) (LN (LL stop_B stop_W stop_I6 stop_C7x20) (LN (LL stop_B stop_W stop_I6 stop_C7x21) (LL stop_B stop_W stop_I6 stop_C7x22)))))))
noncomputable def stop_G8x0:=[([w72,w11,w2,w4,w0,w1,w5],[66,1,4,10,25,73,14,254,17,63,11,80,64,70]),([w2,w4,w0,w1,w20,w6,w5],[68,2,1,3,17,72,23,332,22,11,73,33,7,13,91,6,79,0]),([w187,w2,w4,w0,w1,w3,w5],[69,67,7,2,21,64,6,4,19,18,12,27,239,28,83,85]),([w11,w105,w2,w4,w0,w1,w5],[63,78,21,39,35,40,34,291,18,17,11,2,79,1,87,64]),([w41,w2,w0,w1,w9,w3,w5],[80,68,1,2,10,8,75,256,11,28,79,78,90]),([w25,w2,w4,w0,w1,w6,w5],[5,6,3,4,114,127,2,64,13,1,17,65,15,11,10,9,24,66,7,8,14,41,112,107,0]),([w100,w2,w4,w0,w1,w6,w5],[66,4,1,108,64,2,8,7,5,3,10,12,13,41,112,63,78,0]),([w102,w2,w4,w0,w1,w6,w5],[66,1,8,108,2,64,4,7,5,3,78,10,86,29,41,112,0]),([w25,w2,w4,w0,w1,w3,w5],[127,15,1,6,4,114,107,9,88,17,24,5,19,14,10,63,64,7,16,41,71,94,97,0]),([w188,w2,w4,w0,w1,w3,w5],[66,1,4,97,19,64,2,7,215,21,10,14,6])]
noncomputable def stop_G8x1:=[([w23,w41,w2,w0,w1,w3,w5],[85,1,10,14,79,72,6,264,12,4,22,3,26,8,2,83,78,0]),([w2,w4,w0,w1,w3,w20,w5,w62],[69,80,2,1,64,32,306,20,16,4,33,6,26,13,68,0]),([w2,w4,w0,w1,w6,w5,w39],[64,2,1,10,4,151,11,17,22,3,8,66,68,67,13,0]),([w104,w4,w0,w1,w3,w5],[76,4,27,18,21,184,7,19,75,16,6,20,2,8,9,64,83,0]),([w15,w2,w4,w0,w1,w3,w5,w39],[80,77,1,21,17,14,15,189,2,67,85,10,68,66,0]),([w15,w2,w4,w0,w3,w6,w5],[78,4,1,17,6,7,163,18,115,19,30,68,67,9,14,29,15,65,66,0]),([w2,w4,w0,w1,w3,w24,w5],[80,68,2,12,257,72,5,24,27,16,4,25,26,31,11,28,7]),([w11,w41,w2,w4,w0,w1,w5],[63,66,1,10,14,2,202,68,11,4,83,73,75,0]),([w2,w4,w0,w1,w6,w24,w5],[68,2,1,17,31,147,5,91,24,6,8,23,7,13,72,3,4,11,73,79,0]),([w15,w2,w4,w0,w1,w3,w20,w5],[77,80,1,17,14,23,70,2,15,196,7,68,65,0])]
noncomputable def stop_G8x2:=[([w2,w4,w0,w1,w3,w5,w267],[85,68,2,10,263,4,14,12,72,22,27,8,26,3,13,64,66]),([w2,w4,w0,w1,w3,w5,w266],[85,75,68,10,2,300,6,4,12,27,18,64,19,28]),([w72,w118,w4,w0,w1,w3,w5],[245,76,27,14,2,4,10,246,19,26,15,16,3,30,62,9,7,17,94]),([w45,w2,w4,w0,w1,w3,w5],[78,1,4,17,168,23,19,14,6,70,10,35,3,12,15,2,67,7,115,5,98,65,93,0]),([w77,w2,w4,w0,w1,w6,w5],[78,1,8,20,73,21,277,17,4,30,16,19,66,72,67,10,29,65,0]),([w105,w2,w4,w0,w1,w6,w5],[64,39,78,8,34,35,15,137,17,13,11,5,7,2,1,3,73,0]),([w72,w2,w4,w0,w1,w6,w5],[66,1,8,10,11,131,4,13,2,17,3,7,64,91,73,119,78,81,0]),([w17,w2,w4,w0,w1,w6,w5],[78,1,8,17,123,21,6,11,7,4,3,5,77,66,9,23,13,10,73,65,2,22,0]),([w45,w2,w4,w0,w1,w6,w5],[78,1,8,17,3,148,35,7,21,11,12,66,15,77,2,23,13,10,65,73,5,16,74,0]),([w17,w2,w4,w0,w1,w3,w5],[73,123,4,17,21,18,6,78,1,9,67,70,5,14,10,66,2,22,19,23,98,93,0]),([w60,w2,w4,w0,w1,w3,w6,w5],[70,63,1,7,3,30,12,68,124,22,6,33,4,9,20,72,77,0]),([w2,w4,w0,w1,w129,w3,w5],[64,2,1,76,4,97,6,7,102,21,8,10,0])]
noncomputable def stop_G8x3:=[([w2,w4,w0,w1,w3,w87,w6,w5],[65,64,2,8,1,145,6,29,63,16,5,9,7,107,89,0])]
noncomputable def stop_G8x4:=[([w137,w2,w4,w0,w1,w3,w5],[70,87,10,1,12,233,2,22,20,72,35,18,26,11,77,0]),([w133,w2,w4,w0,w1,w3,w5],[85,75,1,10,20,230,12,18,4,5,22,2,11,76,77,83,0]),([w229,w2,w4,w0,w1,w3,w5],[80,64,1,17,18,10,67,4,304,76,11,28,83]),([w11,w2,w4,w0,w1,w5,w39],[63,64,10,18,2,309,12,9,67,72,11,27,28,83,76,79]),([w102,w2,w4,w0,w1,w3,w39],[69,67,2,21,1,64,314,72,58,28,10,87,11,76]),([w2,w4,w0,w1,w3,w5,w271],[68,2,1,26,209,72,221,25,5,31,21,18,14,10,35,12,207,11])]
noncomputable def stop_G8x5:=[([w41,w2,w4,w0,w1,w6,w5],[66,1,10,68,2,155,11,22,3,6,12,4,13,72,78,83,0]),([w36,w2,w4,w0,w1,w6,w5],[68,2,3,1,12,7,146,91,5,13,15,4,23,65,6,11,75,78,79,86,0]),([w36,w2,w4,w0,w1,w3,w5],[80,68,1,15,106,7,67,6,16,72,26,11,28]),([w77,w2,w4,w0,w1,w3,w5,w62],[101,4,1,3,6,14,20,21,16,78,280,30,10,63,29,76,79,72,68,71,80,103,0]),([w2,w4,w0,w1,w3,w6,w5,w13],[5,4,1,3,2,7,6,19,97,112,66,8,69,65,16,109,63,9,64,68,71,0]),([w2,w4,w235,w0,w1,w3,w5],[64,67,2,7,18,21,1,102,83,11,28,76]),([w2,w4,w242,w0,w1,w3,w5],[85,75,5,1,10,282,2,35,12,64,76,83,11,28,90])]
noncomputable def stop_G8x6:=[([w2,w4,w0,w1,w3,w179,w5],[63,73,1,6,9,16,7,19,8,286,15,20,79,0]),([w2,w4,w0,w1,w169,w3,w5],[70,68,26,244,12,2,85,4,8,1,10,22,3,25,61,0]),([w2,w4,w0,w1,w252,w3,w5],[64,2,1,76,4,34,8,273,29,16,6,40,7,9,17,86,89,0]),([w2,w4,w0,w1,w109,w3,w5],[79,2,8,1,10,76,68,188,14,6,16,3,9,32,75,0]),([w2,w4,w0,w1,w87,w6,w5],[64,2,1,4,66,8,145,11,13,5,3,12,10,7,36,63,114,0])]
noncomputable def stop_G8x7:=[([w15,w2,w4,w0,w6,w5],[78,4,1,17,18,163,6,7,11,2,3,68,14,13,15,66,80,86,0]),([w141,w2,w4,w0,w1,w3,w39],[64,63,10,18,76,17,311,28,27,11,68,87,67]),([w41,w2,w4,w0,w1,w3,w62],[79,1,10,76,68,173,14,2,29,20,6,4,32,16,3,26,9,113,78,83,0]),([w41,w2,w4,w0,w1,w3,w30],[63,1,14,76,10,204,6,7,2,72,4,32,79,19,104,73,0]),([w105,w2,w4,w0,w1,w3,w6,w5],[63,78,39,8,16,17,7,35,137,29,5,6,3,2,1,15,9,73,79,65,0]),([w72,w2,w4,w0,w1,w3,w6,w5],[66,1,8,2,17,4,73,3,19,7,131,29,64,6,63,30,9,65,119,70,91,0]),([w23,w2,w4,w0,w6,w5],[68,22,3,12,26,272,2,14,1,7,11,8,81,13,78,86,0]),([w17,w2,w4,w0,w1,w3,w6,w5],[65,6,9,20,5,19,4,1,17,78,123,7,67,2,22,8,70,29,66,73,77,0]),([w45,w2,w4,w0,w1,w3,w6,w5],[65,1,8,20,15,17,19,148,6,16,66,2,7,73,5,4,67,70,9,29,77,0])]
noncomputable def stop_G8x8:=[([w2,w4,w0,w1,w3,w261,w5],[77,75,16,19,7,85,1,6,4,234,18,9,28,83]),([w15,w2,w4,w0,w1,w3,w5,w30],[66,1,8,10,18,15,3,7,293,2,115,14,80,63,6,68,79,72,76,95,71,67,0]),([w58,w2,w4,w0,w1,w3,w5,w30],[63,1,19,6,3,71,16,18,10,76,218,25,73,2,69,79,0])]
noncomputable def stop_G8x9:=[([w2,w4,w0,w1,w3,w5,w273],[64,75,80,14,2,10,258,68,27,12,11,79,85]),([w2,w4,w0,w1,w3,w5,w181],[69,80,2,10,1,297,32,12,5,18,11,64,72,104,0]),([w41,w2,w4,w0,w1,w3,w6,w5],[63,66,1,2,155,5,12,6,68,3,4,16,9,29,73,65,72,104,0]),([w36,w2,w4,w0,w1,w3,w6,w5],[65,63,1,16,7,146,68,15,5,6,9,20,75,72,0]),([w2,w55,w0,w1,w3,w5,w30],[63,2,19,1,4,14,140,10,7,3,16,70,64,8,32,88,93,72,104,0]),([w60,w2,w4,w0,w1,w3,w5,w62],[85,63,1,10,3,2,20,68,164,21,22,4,76,13,87,77]),([w2,w4,w0,w1,w3,w177,w5],[75,76,1,10,18,32,19,16,6,192,12,2,44,72,79,104,0]),([w2,w4,w0,w1,w6,w5,w13],[5,4,112,2,66,1,7,3,11,10,8,64,109,13,6,14,36,12,92,68,97,114,0]),([w2,w4,w0,w1,w6,w5,w30],[109,1,2,8,3,5,249,63,10,7,73,13,4,6,72,66,19,68,93,0]),([w2,w4,w0,w1,w3,w5,w13],[112,4,5,14,66,2,10,7,1,19,63,20,3,6,16,64,8,97,88,12,101,90,107,0])]
noncomputable def stop_G8x10:=[([w2,w4,w0,w1,w263,w5],[76,68,1,33,72,2,302,22,21,3,25,11,14,86]),([w32,w2,w0,w1,w3,w5,w30],[63,14,1,16,141,10,7,4,2,3,19,67,8,32,36,102,84,88,90,87,0])]
noncomputable def stop_G8x11:=[([w2,w4,w0,w1,w3,w6,w24,w5],[67,7,1,31,2,68,12,5,147,63,16,6,8,24,9,20,72,65]),([w226,w2,w4,w0,w1,w3,w5],[63,105,21,1,68,2,6,298,10,75,19,28,73]),([w228,w2,w4,w0,w1,w3,w5],[105,87,1,68,17,10,14,316,72,11,94]),([w2,w4,w0,w1,w3,w5,w269],[77,87,14,1,2,10,4,231,70,76,11,83]),([w2,w4,w0,w1,w3,w39,w62],[64,2,1,26,4,310,14,17,20,29,10,9,76,16,68,33,32,103,0]),([w2,w4,w0,w1,w3,w39,w30],[69,67,2,10,1,19,313,16,4,7,72,18,33,64,93,0])]
noncomputable def stop_G8x12:=[([w208,w2,w4,w0,w1,w3,w5],[80,68,1,2,10,14,106,75,15,4,11]),([w2,w4,w0,w1,w3,w260,w5],[69,76,4,19,109,20,102,10,1,2,8,16,6,9]),([w32,w2,w4,w0,w1,w3,w5],[80,72,1,14,10,2,106,16,12,4,11,32,64,0]),([w2,w4,w0,w1,w3,w5,w62,w30],[64,63,2,1,71,6,10,76,102,4,13,7,20,69,97,0]),([w2,w4,w0,w1,w3,w5,w62,w13],[64,88,2,6,1,214,8,10,5,3,29,14,16,9,28,20,63,7,127,0]),([w2,w4,w0,w1,w3,w5,w30,w13],[69,88,2,6,3,10,1,5,19,225,4,109,36,7,20,79,63,107,0]),([w32,w2,w0,w1,w3,w5],[104,16,9,19,14,7,141,2,80,4,1,10,8,32,84,94,93,67,0])]
noncomputable def stop_G8x13:=[([w2,w4,w0,w1,w20,w5,w30],[63,1,14,80,72,2,296,32,5,33,6,7,64,86,0]),([w2,w4,w0,w1,w3,w6,w5,w39],[63,64,2,1,3,12,151,5,67,33,16,72,4,9,29,69,79,0]),([w142,w2,w4,w0,w1,w3,w5],[64,2,3,12,26,20,69,312,8,4,10,22,85,27,18,83,0]),([w2,w55,w0,w1,w3,w5],[68,2,140,72,4,16,1,19,3,21,14,7,105,93,85,94]),([w60,w2,w4,w0,w1,w6,w5],[77,1,12,10,11,3,7,4,124,22,2,8,125,13,68,72,0]),([w119,w2,w4,w0,w1,w3,w5],[85,78,1,17,72,26,14,8,259,10,3,105,0]),([w25,w2,w4,w0,w1,w3,w6,w5],[65,5,6,9,19,4,16,1,114,2,29,64,24,12,63,7,8,11,97,68,69,107,71,0]),([w100,w2,w4,w0,w1,w3,w6,w5],[66,63,1,4,2,108,5,6,20,3,7,97,16,9,65,73,124,109,69,0]),([w225,w4,w0,w1,w3,w5],[76,4,1,14,21,102,119,19,2,6,17,7,16,87,9,64]),([w2,w4,w237,w0,w1,w3,w5],[64,67,2,18,10,1,102,68,11,28,83,76]),([w65,w2,w4,w0,w1,w3,w5],[63,16,9,7,109,8,1,6,227,20,2,158,14,18,10,93,0])]
noncomputable def stop_G8x14:=[([w11,w60,w2,w4,w0,w1,w5],[70,63,21,1,68,2,175,75,105,11,10,6,28,83]),([w190,w2,w4,w0,w1,w3,w5],[75,68,87,228,52,18,24,31,1,10,25,17,6,11,28,105]),([w183,w2,w4,w0,w1,w3,w5],[66,1,8,10,199,18,29,15,6,30,80,17,7,77,5,4,9,86,0]),([w58,w2,w4,w0,w1,w3,w5],[73,275,4,18,76,10,25,1,3,20,63,74,16,8,85,2,6,19,14,89,90,80,67,0]),([w230,w2,w4,w0,w1,w3,w5],[64,76,4,39,212,34,18,17,29,35,5,16,6,2,1,9,7,78,86,0]),([w157,w2,w4,w0,w1,w3,w5],[63,73,6,9,1,14,4,19,21,205,17,2,5,15,20,76,89,69,0])]
noncomputable def stop_D8:=(BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BN (BN (BL stop_G8x2) (BL stop_G8x3)) (BN (BL stop_G8x4) (BL stop_G8x5)))) (BN (BN (BN (BL stop_G8x6) (BL stop_G8x7)) (BN (BN (BL stop_G8x8) (BL stop_G8x9)) (BL stop_G8x10))) (BN (BL stop_G8x11) (BN (BL stop_G8x12) (BN (BL stop_G8x13) (BL stop_G8x14))))))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
theorem stop_C8x3 : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x4 : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x5 : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x6 : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x7 : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x8 : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x9 : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
theorem stop_C8x10 : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x11 : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x12 : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x13 : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x14 : K true stop_T stop_t 7 stop_D7 stop_G8x14 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LL stop_B stop_W stop_I7 stop_C8x1)) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x2) (LL stop_B stop_W stop_I7 stop_C8x3)) (LN (LL stop_B stop_W stop_I7 stop_C8x4) (LL stop_B stop_W stop_I7 stop_C8x5)))) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x6) (LL stop_B stop_W stop_I7 stop_C8x7)) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x8) (LL stop_B stop_W stop_I7 stop_C8x9)) (LL stop_B stop_W stop_I7 stop_C8x10))) (LN (LL stop_B stop_W stop_I7 stop_C8x11) (LN (LL stop_B stop_W stop_I7 stop_C8x12) (LN (LL stop_B stop_W stop_I7 stop_C8x13) (LL stop_B stop_W stop_I7 stop_C8x14))))))
noncomputable def stop_G9x0:=[([w41,w2,w4,w0,w1,w3,w5],[76,1,14,10,187,5,19,2,6,12,3,26,104,90,4,16,83,53,9,94,120,89,79,0]),([w2,w4,w0,w1,w3,w5,w39],[5,1,18,21,67,2,9,4,120,26,17,19,68,76,14,10,16,8,33,43,72,64,63,0]),([w77,w2,w4,w0,w1,w3,w5],[73,4,1,18,17,288,23,20,30,19,10,16,76,8,14,72,67,78,86,0]),([w105,w2,w4,w0,w1,w3,w5],[93,35,39,29,34,18,94,283,5,17,8,64,6,87,16,7,2,1,15,9,20,73,90,89,0]),([w72,w2,w4,w0,w1,w3,w5],[76,4,1,14,21,292,19,17,2,6,7,119,80,8,73,30,9,20,85,93,90,94,0]),([w2,w4,w0,w1,w3,w20,w5],[72,22,3,25,17,331,26,2,14,33,1,73,23,20,68,80,49,6,11,7,86,93,0]),([w102,w2,w4,w0,w1,w3,w5],[76,4,1,14,102,21,86,2,25,32,8,72,87,10,6,11,7,79,89,0]),([w2,w4,w0,w1,w3,w6,w5],[5,4,157,17,89,6,2,7,1,86,3,19,78,68,16,29,8,9,93,72,0])]
noncomputable def stop_G9x1:=[([w11,w2,w4,w0,w1,w5],[6,5,1,17,210,4,25,21,14,86,2,89,3,26,10,68,12,11,73,0]),([w186,w2,w4,w0,w1,w3,w5],[68,2,3,12,25,299,86,14,16,21,33,1,17,6,10,85,26,19,94,93,0]),([w184,w2,w4,w0,w1,w3,w5],[68,22,3,26,25,72,328,2,1,10,4,14,76,7,12,53,11,105,120,0]),([w2,w4,w0,w1,w9,w3,w5],[68,2,1,26,17,255,25,16,10,8,3,29,67,7,78,48,80,49,9,72,89,93,63,0]),([w2,w233,w4,w0,w1,w3,w5],[76,68,51,2,29,72,26,301,10,27,4,12,43,93,86,0]),([w2,w4,w0,w1,w3,w5,w62],[5,4,211,21,2,66,14,20,1,29,10,6,89,3,26,68,97,16,32,76,9,78,64,0]),([w2,w4,w0,w1,w3,w5,w30],[5,4,216,18,86,2,19,7,76,1,3,10,63,14,109,8,6,32,72,16,73,0])]
noncomputable def stop_G9x2:=[([w23,w2,w4,w0,w1,w3,w5],[72,22,3,12,26,250,10,89,2,1,8,18,17,14,85,25,78,93,0]),([w118,w2,w4,w0,w1,w3,w5],[68,3,26,12,25,72,223,94,14,10,4,5,1,22,17,11,76,0]),([w60,w2,w4,w0,w1,w3,w5],[3,25,26,12,270,94,4,63,14,10,24,68,45,52,30,1,9,19,20,8,33,7,76,72,105,0]),([w2,w4,w0,w1,w6,w5],[5,4,157,17,2,21,89,6,1,3,11,7,26,78,13,10,68,8,86,0]),([w141,w2,w4,w0,w1,w3,w5],[76,4,57,10,102,18,89,2,19,6,20,63,16,14,32,87,94,90,86,0]),([w15,w2,w4,w0,w1,w3,w5],[78,1,8,21,17,171,6,48,7,2,3,14,68,26,10,76,30,15,115,9,89,0])]
noncomputable def stop_D9:=(BN (BL stop_G9x0) (BN (BL stop_G9x1) (BL stop_G9x2)))
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x1 : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x2 : K true stop_T stop_t 8 stop_D8 stop_G9x2 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LL stop_B stop_W stop_I8 stop_C9x0) (LN (LL stop_B stop_W stop_I8 stop_C9x1) (LL stop_B stop_W stop_I8 stop_C9x2)))
noncomputable def stop_G10x0:=[([w2,w4,w0,w1,w3,w5],[5,4,241,18,21,17,2,6,19,1,3,26,7,94,14,89,86,16,8,20,10,9,0])]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (12695841085333741663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 234196931301638440820132004780641919071
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem neg_graphF : neg graphF = graph := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using neg_graphF
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨16, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨16, by omega⟩ ⟨21, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨21, by omega⟩ ⟨23, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨16, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨21, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨23, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList, List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graphF = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]
  rfl
theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega
theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  rw [nrm_graphF] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 11) :
    ∀ k, k < 11 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end LB


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [12]⟩, ⟨.or, [10, 14]⟩, ⟨.not, [11]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127578__k13

theorem PEqualNP.Outside.V_meta_127578__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12695841085333741663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12695841085333741663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127578__k13.Main.upper, PEqualNP.Outside.V_meta_127578__k13.LB.lower⟩
