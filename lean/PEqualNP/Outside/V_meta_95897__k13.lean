import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95897__k13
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
    rw [cost,if_pos c]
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
def decNumsN : Nat → Nat → List Nat → List Nat × Nat
  | 0, n, acc => (acc.reverse, n)
  | f + 1, n, acc =>
    if Nat.beq n 0 then (acc.reverse, 0)
    else
      let d := Nat.land n 15
      let n1 := Nat.shiftRight n 4
      if Nat.beq d 10 then (acc.reverse, n1)
      else if Nat.blt d 10 then decNumsN f n1 (d :: acc)
      else if Nat.blt d 14 then
        let d2 := Nat.land n1 15
        decNumsN f (Nat.shiftRight n1 4) ((10 + (d - 12) * 16 + d2) :: acc)
      else if Nat.beq d 14 then
        let d2 := Nat.land n1 15
        let n2 := Nat.shiftRight n1 4
        let d3 := Nat.land n2 15
        decNumsN f (Nat.shiftRight n2 4) ((42 + d2 * 16 + d3) :: acc)
      else
        let d2 := Nat.land n1 15
        let n2 := Nat.shiftRight n1 4
        let d3 := Nat.land n2 15
        let n3 := Nat.shiftRight n2 4
        let d4 := Nat.land n3 15
        decNumsN f (Nat.shiftRight n3 4) ((298 + d2 * 256 + d3 * 16 + d4) :: acc)
def decHintsN : Nat → Nat → List (List Nat) → List (List Nat)
  | 0, _, acc => acc.reverse
  | f + 1, n, acc =>
    if Nat.beq n 0 then acc.reverse
    else
      let (nums, rest) := decNumsN 32 n []
      decHintsN f rest (nums :: acc)
abbrev StP := List Nat × Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid (p.1))
  else bif Nat.blt (i - 1) t.nc then (match t.cuts.get? (i - 1) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt (i - 1 - t.nc) t.ns then (match t.seps.get? (i - 1 - t.nc) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else (match t.kws.get? (i - 1 - t.nc - t.ns) with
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
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StD) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  allZip (pairOK u k next t st.1) (pairs st.1) st.2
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
        cases h1 : Nat.blt (i - 1) t.nc
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.nc) t.ns
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.nc - t.ns) with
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
            cases hg : t.seps.get? (i - 1 - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              exact sep_sound (RTree.get_all ht.s hg) hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.cuts.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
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
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOK u T t k next ((p.1, decHintsN 40 p.2 []))
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (List.all_eq_true.mp h p hp)
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem levelLeafChunks {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (cs : List (List StP))
    (h : ∀ c ∈ cs, levelOKP u T t k next c = true) :
    LevelNT u T (k+1) (.leaf cs.flatten) := by
  intro _ p hp
  obtain ⟨c, hc, hp⟩ := List.mem_flatten.mp hp
  exact stStep hB ht hI (List.all_eq_true.mp (h c hc) p hp)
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

abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w2:=0xcccccccccccccccccccccccccccccccc
def w3:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w4:=0xffff0000ffff0000ffff0000ffff0000
def w5:=0xffffffff00000000ffffffff00000000
def w6:=0xffffffffffffffff0000000000000000
def w7:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w8:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w9:=0x88888888888888888888888888888888
def w10:=0xffffffffffffffffcccccccccccccccc
def w11:=0xf0f00000f0f00000f0f00000f0f00000
def w12:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w13:=0xaaaaaaaaaaaaaaaa8888888888888888
def w14:=0xcccc0000cccc0000cccc0000cccc0000
def w15:=0xffffff00ffffff00ffffff00ffffff00
def w16:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w17:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w18:=0xf000f000f000f000f000f000f000f000
def w19:=0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
def w20:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w21:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w22:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w23:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w24:=0xff000000ff000000ff000000ff000000
def w25:=0xffffffff88888888ffffffff88888888
def w26:=0xffccffccffccffccffccffccffccffcc
def w27:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w28:=0xffffffffaa00aa00ffffffffaa00aa00
def w29:=0xcccccccc88888888cccccccc88888888
def w30:=0xffaa0000ffaa0000ffaa0000ffaa0000
def w31:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w32:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w33:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w34:=0xf000f000f000f000f000f000f000f0
def w35:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w36:=0xffffffffaaaa0000ffffffffaaaa0000
def w37:=0xffffffffffffffff8888888888888888
def w38:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w39:=0xff80ff80ff80ff80ff80ff80ff80ff80
def w40:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w41:=0xffaaff00ffaaff00ffaaff00ffaaff00
def w42:=0xffffffffff00ff00ffffffffff00ff00
def w43:=0xff88ff88ff88ff88ff88ff88ff88ff88
def w44:=0x80808080808080808080808080808080
def w45:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w46:=0xffccff00ffccff00ffccff00ffccff00
def w47:=0xffffccccffffccccffffccccffffcccc
def w48:=0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w49:=0xff88ff00ff88ff00ff88ff00ff88ff00
def w50:=0xfff0ff00fff0ff00fff0ff00fff0ff00
def w51:=0xffffffff00aa00aaffffffff00aa00aa
def w52:=0xcccccc00cccccc00cccccc00cccccc00
def w53:=0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w54:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w55:=0x88880000888800008888000088880000
def w56:=0xffff8080ffff8080ffff8080ffff8080
def w57:=0xffffffffaaaaaaaaffffffff88888888
def w58:=0xa0a0a0a0a0a0a0a08080808080808080
def w59:=0xfafa0000fafa0000fafa0000fafa0000
def w60:=0xfafafafafafafafafafafafafafafafa
def w61:=0xffffffffffffffffc0c0c0c0c0c0c0c0
def w62:=0xff000000ff000000ff000000ff0000
def w63:=0xa0a00000a0a00000a0a00000a0a00000
def w64:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w65:=0xffff8888ffff8888ffff8888ffff8888
def w66:=0xffffffffaaaaaaaaffffffffaaaaaaaa
def w67:=0xffffffffccccccccffffffffcccccccc
def w68:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w69:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w70:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w71:=0xc0c00000c0c00000c0c00000c0c00000
def w72:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w73:=0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def w74:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w75:=0xffa0ff00ffa0ff00ffa0ff00ffa0ff00
def w76:=0xffffa0a0ffffa0a0ffff8080ffff8080
def w77:=0xffffffff80808080ffffffff80808080
def w78:=0xaa000000aa000000aa000000aa0000
def w79:=0x3f3f00003f3f00003f3f00003f3f0000
def w80:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w81:=0xf8f80000f8f80000f8f80000f8f80000
def w82:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w83:=0xff00cc00ff00cc00ff00cc00ff00cc00
def w84:=0xfffffffff0f0f0f0fffffffff0f0f0f0
def w85:=0xffffffffff000000ffffffffff000000
def w86:=0xffffffffffff0000ffffffffffff0000
def w87:=0x4444cccc4444cccc4444cccc4444cccc
def w88:=0x77770000777700007777000077770000
def w89:=0x88008800880088008800880088008800
def w90:=0xaa22aa22aa22aa22aa22aa22aa22aa22
def w91:=0xaaaaaaaa88888888aaaaaaaa88888888
def w92:=0xc000c000c000c000c000c000c000c000
def w93:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w94:=0xcccccccccc00cc00cccccccccc00cc00
def w95:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w96:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w97:=0xeecceecceecceecceecceecceecceecc
def w98:=0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def w99:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def w100:=0xf0f0f000f0f0f000f0f0f000f0f0f000
def w101:=0xf0f0f0f0f000f000f0f0f0f0f000f000
def w102:=0xf8f8f0f0f8f8f0f0f8f8f0f0f8f8f0f0
def w103:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w104:=0xff00aa00ff00aa00ff00aa00ff00aa00
def w105:=0xff330000ff330000ff330000ff330000
def w106:=0xffa0ffa0ffa0ffa0ff80ff80ff80ff80
def w107:=0xfff00000fff00000fff00000fff00000
def w108:=0xffff0000ff000000ffff0000ff000000
def w109:=0xffffc0c0ffffc0c0ffffc0c0ffffc0c0
def w110:=0xffffffffffffffffcccc0000cccc0000
def w111:=0x880088008800880088008800880088
def w112:=0xa000a000a000a000a000a000a000a0
def w113:=0x44cc44cc44cc44cc44cc44cc44cc44cc
def w114:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w115:=0x4c4ccccc4c4ccccc4c4ccccc4c4ccccc
def w116:=0x5050f0f05050f0f05050f0f05050f0f0
def w117:=0x50f050f050f050f050f050f050f050f0
def w118:=0x5f5f00005f5f00005f5f00005f5f0000
def w119:=0x70707070707070707070707070707070
def w120:=0x7070f0f07070f0f07070f0f07070f0f0
def w121:=0xa000a000a000a000a000a000a000a000
def w122:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w123:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w124:=0xc080c080c080c080c080c080c080c080
def w125:=0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w126:=0xcc44cc44cc44cc44cc44cc44cc44cc44
def w127:=0xcc4ccc4ccc4ccc4ccc4ccc4ccc4ccc4c
def w128:=0xcccc8888cccc8888cccc8888cccc8888
def w129:=0xececa0a0ececa0a0ececa0a0ececa0a0
def w130:=0xecececececececececececececececec
def w131:=0xeeee0000eeee0000eeee0000eeee0000
def w132:=0xeeeecccceeeecccceeeecccceeeecccc
def w133:=0xf030f030f030f030f030f030f030f030
def w134:=0xf050f050f050f050f050f050f050f050
def w135:=0xf070f070f070f070f070f070f070f070
def w136:=0xf0f0a0a0f0f0a0a0f0f08080f0f08080
def w137:=0xf0f0f0f0f0f0f0f08080808080808080
def w138:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w139:=0xff0f0000ff0f0000ff0f0000ff0f0000
def w140:=0xff550000ff550000ff550000ff550000
def w141:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w142:=0xffffaa00ffffaa00ffffaa00ffffaa00
def w143:=0xffffaaaaffffaaaaffff8888ffff8888
def w144:=0xffffffffffffffff8080808080808080
def w145:=0xffffffffffffffffcc00cc00cc00cc00
def w146:=0xff00ff0000000000ff00ff00
def w147:=0xffc0ffc000000000ffc0ffc0
def w148:=0xee00ee00ee00ee00ee00ee00ee00ee
def w149:=0xf0f0f000f0f0f000f0f0f000f0f0f0
def w150:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w151:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w152:=0xc0ccccc0c0ccccc0c0ccccc0c0ccccc
def w153:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w154:=0xf000f000f000f000f000f000f000f00
def w155:=0x22222222222222222222222222222222
def w156:=0x2222aaaa2222aaaa2222aaaa2222aaaa
def w157:=0x30303030303030303030303030303030
def w158:=0x3030f0f03030f0f03030f0f03030f0f0
def w159:=0x33003300330033003300330033003300
def w160:=0x3f003f003f003f003f003f003f003f00
def w161:=0x44444444444444444444444444444444
def w162:=0x50505050505050505050505050505050
def w163:=0x55005500550055005500550055005500
def w164:=0x5f005f005f005f005f005f005f005f00
def w165:=0x77007700770077007700770077007700
def w166:=0xaa000000aa000000aa000000aa000000
def w167:=0xaa80aa80aa80aa80aa80aa80aa80aa80
def w168:=0xaa88aa00aa88aa00aa88aa00aa88aa00
def w169:=0xaaa0aa00aaa0aa00aaa0aa00aaa0aa00
def w170:=0xaaaa8888aaaa8888aaaa8888aaaa8888
def w171:=0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
def w172:=0xc0c08080c0c08080c0c08080c0c08080
def w173:=0xc0c0c0c080808080c0c0c0c080808080
def w174:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w175:=0xcc000000cc000000cc000000cc000000
def w176:=0xcc88cc00cc88cc00cc88cc00cc88cc00
def w177:=0xccccccccc0c0c0c0ccccccccc0c0c0c0
def w178:=0xcccccccccccc0000cccccccccccc0000
def w179:=0xccfc00f0ccfc00f0ccfc00f0ccfc00f0
def w180:=0xeac0eac0eac0eac0eac0eac0eac0eac0
def w181:=0xeaeac0c0eaeac0c0eaeac0c0eaeac0c0
def w182:=0xeca0eca0eca0eca0eca0eca0eca0eca0
def w183:=0xf0000000f0000000f0000000f0000000
def w184:=0xf0a0f0a0f0a0f0a0c080c080c080c080
def w185:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w186:=0xf0f0a0a0f0f0a0a0c0c08080c0c08080
def w187:=0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
def w188:=0xf0f0f0f0f0f00000f0f0f0f0f0f00000
def w189:=0xf0fc00ccf0fc00ccf0fc00ccf0fc00cc
def w190:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w191:=0xf888f888f888f888f888f888f888f888
def w192:=0xf8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0
def w193:=0xf8f88888f8f88888f8f88888f8f88888
def w194:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w195:=0xfcfcccccf8f88888fcfcccccf8f88888
def w196:=0xfcfcccccfcfcccccfcfcccccfcfccccc
def w197:=0xfcfcececfcfcececfcfcececfcfcecec
def w198:=0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w199:=0xff00f000ff00f000ff00f000ff00f000
def w200:=0xff00ff00f000f000ff00ff00f000f000
def w201:=0xff00ff00ff000000ff00ff00ff000000
def w202:=0xff888888ff888888ff888888ff888888
def w203:=0xffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0
def w204:=0xffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8
def w205:=0xffc0c0c0ffc0c0c0ffc0c0c0ffc0c0c0
def w206:=0xffc0ff00ffc0ff00ffc0ff00ffc0ff00
def w207:=0xffccffccff88ff88ffccffccff88ff88
def w208:=0xfff0ffa0fff0ffa0fff0ffa0fff0ffa0
def w209:=0xfffaff00fffaff00fffaff00fffaff00
def w210:=0xfffcff00fffcff00fffcff00fffcff00
def w211:=0xffff0000f0f00000ffff0000f0f00000
def w212:=0xffff8800ffff8800ffff8800ffff8800
def w213:=0xffffa0a0ffffa0a0ffffa0a0ffffa0a0
def w214:=0xffffcc00ffffcc00ffffcc00ffffcc00
def w215:=0xfffff000fffff000fffff000fffff000
def w216:=0xfffff0f0fffff0f0ffffc0c0ffffc0c0
def w217:=0xffffffff3f3f0000ffffffff3f3f0000
def w218:=0xffffffffa0a0a0a0ffffffff80808080
def w219:=0xffffffffc0c0c0c0ffffffffc0c0c0c0
def w220:=0xffffffffffffffffcc88cc88cc88cc88
def w221:=0xffffffffffffffffff000000ff000000
def w222:=0xcccccccc00000000cccccccc
def w223:=0xf0f0f0f000000000f0f0f0f0
def w224:=0xaaaa0000aaaa0000aaaa0000aaaa
def w225:=0xcccc0000cccc0000cccc0000cccc
def w226:=0xeeee0000eeee0000eeee0000eeee
def w227:=0xf0f00000f0f00000f0f00000f0f0
def w228:=0xfcfc0000fcfc0000fcfc0000fcfc
def w229:=0xff000000ff000000ff000000ff00
def w230:=0xffaa0000ffaa0000ffaa0000ffaa
def w231:=0xfff00000fff00000fff00000fff0
def w232:=0xa00aa000a00aa000a00aa000a00aa
def w233:=0x2200aa002200aa002200aa002200aa
def w234:=0x2a002a002a002a002a002a002a002a
def w235:=0x3f0000003f0000003f0000003f0000
def w236:=0x5f0000005f0000005f0000005f0000
def w237:=0x770000007700000077000000770000
def w238:=0x88aaaa0088aaaa0088aaaa0088aaaa
def w239:=0xa0aaaa00a0aaaa00a0aaaa00a0aaaa
def w240:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w241:=0xc000c000c000c000c000c000c000c0
def w242:=0xcc000000cc000000cc000000cc0000
def w243:=0xcccccc00cccccc00cccccc00cccccc
def w244:=0xf0000000f0000000f0000000f00000
def w245:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w246:=0xff00aa00ff00aa00ff00aa00ff00aa
def w247:=0xa0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa
def w248:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w249:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w250:=0xf00ff000f00ff000f00ff000f00ff00
def w251:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w252:=0xf0f00000f0f00000f0f00000f0f0000
def w253:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w254:=0xfaf00000faf00000faf00000faf0000
def w255:=0xfcf00000fcf00000fcf00000fcf0000
def w256:=0xfff00000fff00000fff00000fff0000
def w257:=0x22aa22aa22aa22aa22aa22aa22aa22aa
def w258:=0x2a2a00002a2a00002a2a00002a2a0000
def w259:=0x30f030f030f030f030f030f030f030f0
def w260:=0x32323232323232323232323232323232
def w261:=0x33223322332233223322332233223322
def w262:=0x33303330333033303330333033303330
def w263:=0x33330000333300003333000033330000
def w264:=0x33333030333330303333303033333030
def w265:=0x33bb000033bb000033bb000033bb0000
def w266:=0x33f3000033f3000033f3000033f30000
def w267:=0x3f3f3f3f3f003f003f3f3f3f3f003f00
def w268:=0x55505550555055505550555055505550
def w269:=0x55550000555500005555000055550000
def w270:=0x55555500555555005555550055555500
def w271:=0x55ff000055ff000055ff000055ff0000
def w272:=0x7f7f00007f7f00007f7f00007f7f0000
def w273:=0x8080aaaa8080aaaa8080aaaa8080aaaa
def w274:=0x88808880888088808880888088808880
def w275:=0x88888080888880808888808088888080
def w276:=0x88888800888888008888880088888800
def w277:=0x88888888808080808888888880808080
def w278:=0x88888888880088008888888888008800
def w279:=0x88888888888800008888888888880000
def w280:=0x88f888f888f888f888f888f888f888f8
def w281:=0x8f8f00008f8f00008f8f00008f8f0000
def w282:=0xa080a080a080a080a080a080a080a080
def w283:=0xa0a08080a0a08080a0a08080a0a08080
def w284:=0xa0a0a000a0a0a000a0a0a000a0a0a000
def w285:=0xa0a0a0a080808080a0a0a0a080808080
def w286:=0xa0a0a0a0a000a000a0a0a0a0a000a000
def w287:=0xa0a0a0a0a0a00000a0a0a0a0a0a00000
def w288:=0xa0eca0eca0eca0eca0eca0eca0eca0ec
def w289:=0xa800a800a800a800a800a800a800a800
def w290:=0xa8a80000a8a80000a8a80000a8a80000
def w291:=0xaa00aa00aa00aa008800880088008800
def w292:=0xaa0a0000aa0a0000aa0a0000aa0a0000
def w293:=0xaa220000aa220000aa220000aa220000
def w294:=0xaaa0aaa0aaa0aaa08880888088808880
def w295:=0xaaaa0000aaaa00008888000088880000
def w296:=0xaaaaa0a0aaaaa0a08888808088888080
def w297:=0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00
def w298:=0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000
def w299:=0xaaaaaaaaaaaaaaaa8080808080808080
def w300:=0xaaaaaaaaaaaaaaaa8888000088880000
def w301:=0xaaee00ccaaee00ccaaee00ccaaee00cc
def w302:=0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w303:=0xaafa00f0aafa00f0aafa00f0aafa00f0
def w304:=0xaf00af00af00af00af00af00af00af00
def w305:=0xafaf0000afaf0000afaf0000afaf0000
def w306:=0xb3b30000b3b30000b3b30000b3b30000
def w307:=0xc0c0c000c0c0c000c0c0c000c0c0c000
def w308:=0xc0c0c0c0c000c000c0c0c0c0c000c000
def w309:=0xc0c0c0c0c0c00000c0c0c0c0c0c00000
def w310:=0xc0c0c0c0ffc0ffc0c0c0c0c0ffc0ffc0
def w311:=0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w312:=0xc0eac0eac0eac0eac0eac0eac0eac0ea
def w313:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w314:=0xcc80cc80cc80cc80cc80cc80cc80cc80
def w315:=0xcc880000cc880000cc880000cc880000
def w316:=0xcc88cc80cc88cc80cc88cc80cc88cc80
def w317:=0xccc0cc00ccc0cc00ccc0cc00ccc0cc00
def w318:=0xcccc000088880000cccc000088880000
def w319:=0xcccccccc00cc00cccccccccc00cc00cc
def w320:=0xcccccccc0c0c0c0ccccccccc0c0c0c0c
def w321:=0xccee00aaccee00aaccee00aaccee00aa
def w322:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w323:=0xccff0000ccff0000ccff0000ccff0000
def w324:=0xcececececececececececececececece
def w325:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w326:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w327:=0xeeaacc00eeaacc00eeaacc00eeaacc00
def w328:=0xeeccaa00eeccaa00eeccaa00eeccaa00
def w329:=0xeee0eee0eee0eee0eee0eee0eee0eee0
def w330:=0xeeeee0e0eeeee0e0eeeee0e0eeeee0e0
def w331:=0xeeeeee00eeeeee00eeeeee00eeeeee00
def w332:=0xf000f000f000f000c000c000c000c000
def w333:=0xf080f080f080f080f080f080f080f080
def w334:=0xf0a00000f0a00000f0a00000f0a00000
def w335:=0xf0a0f000f0a0f000f0a0f000f0a0f000
def w336:=0xf0c0f000f0c0f000f0c0f000f0c0f000
def w337:=0xf0f00000f0f00000c0c00000c0c00000
def w338:=0xf0f0f0f000f000f0f0f0f0f000f000f0
def w339:=0xf0f0f0f030303030f0f0f0f030303030
def w340:=0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
def w341:=0xf0f0f0f0f0f0f0f0c080c080c080c080
def w342:=0xf0f0f0f0f0f0f0f0c0c00000c0c00000
def w343:=0xf0fa00aaf0fa00aaf0fa00aaf0fa00aa
def w344:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w345:=0xf300f300f300f300f300f300f300f300
def w346:=0xf5f50000f5f50000f5f50000f5f50000
def w347:=0xfaaaf000faaaf000faaaf000faaaf000
def w348:=0xfac8fac8fac8fac8fac8fac8fac8fac8
def w349:=0xfaf0aa00faf0aa00faf0aa00faf0aa00
def w350:=0xfafa0000fafa0000f8f80000f8f80000
def w351:=0xfafaaaaafafaaaaafafaaaaafafaaaaa
def w352:=0xfafac8c8fafac8c8fafac8c8fafac8c8
def w353:=0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0
def w354:=0xfafafa00fafafa00fafafa00fafafa00
def w355:=0xfafafafafafafafac8c8c8c8c8c8c8c8
def w356:=0xfafafafafafafafaeaeaeaeaeaeaeaea
def w357:=0xfafafafafafafafaf8f8f8f8f8f8f8f8
def w358:=0xfc00cc00fc00cc00fc00cc00fc00cc00
def w359:=0xfca8fca8fca8fca8fca8fca8fca8fca8
def w360:=0xfcccf000fcccf000fcccf000fcccf000
def w361:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w362:=0xfcec0000fcec0000fcec0000fcec0000
def w363:=0xfcecfcecfcecfcecfcecfcecfcecfcec
def w364:=0xfcf0cc00fcf0cc00fcf0cc00fcf0cc00
def w365:=0xfcf80000fcf80000fcf80000fcf80000
def w366:=0xfcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8
def w367:=0xfcfc0000f8f80000fcfc0000f8f80000
def w368:=0xfcfca8a8fcfca8a8fcfca8a8fcfca8a8
def w369:=0xfcfcf0f0f8f8f0f0fcfcf0f0f8f8f0f0
def w370:=0xfcfcfc00fcfcfc00fcfcfc00fcfcfc00
def w371:=0xfcfcfcfca800a800fcfcfcfca800a800
def w372:=0xfcfcfcfcf8f8f8f8fcfcfcfcf8f8f8f8
def w373:=0xfefeaaaafefeaaaafefeaaaafefeaaaa
def w374:=0xfefeccccfefeccccfefeccccfefecccc
def w375:=0xff00ff00aa00aa00ff00ff00aa00aa00
def w376:=0xff00ff00cc00cc00ff00ff00cc00cc00
def w377:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w378:=0xff0cffccff0cffccff0cffccff0cffcc
def w379:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w380:=0xff30fff0ff30fff0ff30fff0ff30fff0
def w381:=0xff3f0000ff3f0000ff3f0000ff3f0000
def w382:=0xff3fff00ff3fff00ff3fff00ff3fff00
def w383:=0xff44ffccff44ffccff44ffccff44ffcc
def w384:=0xff4cff4cff4cff4cff4cff4cff4cff4c
def w385:=0xff50ff50ff50ff50ff50ff50ff50ff50
def w386:=0xff50fff0ff50fff0ff50fff0ff50fff0
def w387:=0xff5f0000ff5f0000ff5f0000ff5f0000
def w388:=0xff5fff00ff5fff00ff5fff00ff5fff00
def w389:=0xff70ff70ff70ff70ff70ff70ff70ff70
def w390:=0xff770000ff770000ff770000ff770000
def w391:=0xff77ff00ff77ff00ff77ff00ff77ff00
def w392:=0xff880000ff880000ff880000ff880000
def w393:=0xff88ff80ff88ff80ff88ff80ff88ff80
def w394:=0xffa00000ffa00000ffa00000ffa00000
def w395:=0xffa0ffa000000000ffa0ffa000000000
def w396:=0xffa0ffa0ff80ff80ffa0ffa0ff80ff80
def w397:=0xffa0ffa0ffa0ffa0cc80cc80cc80cc80
def w398:=0xffa80000ffa80000ffa80000ffa80000
def w399:=0xffaaaaaaffaaaaaaff888888ff888888
def w400:=0xffaacc88ffaacc88ffaacc88ffaacc88
def w401:=0xffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0
def w402:=0xffaaff0000000000ffaaff0000000000
def w403:=0xffaaff00ffaaff00ff88ff00ff88ff00
def w404:=0xffaaff88ffaaff88ffaaff88ffaaff88
def w405:=0xffaaffa0ffaaffa0ffaaffa0ffaaffa0
def w406:=0xffaaffaaffaaffaacc88cc88cc88cc88
def w407:=0xffaaffaaffaaffaaff88ff88ff88ff88
def w408:=0xffc00000ffc00000ffc00000ffc00000
def w409:=0xffc0ffc000000000ffc0ffc000000000
def w410:=0xffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8
def w411:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w412:=0xffccaa88ffccaa88ffccaa88ffccaa88
def w413:=0xffccccccffccccccffccccccffcccccc
def w414:=0xffccf0c0ffccf0c0ffccf0c0ffccf0c0
def w415:=0xffccff88ffccff88ffccff88ffccff88
def w416:=0xffccffc0ffccffc0ffccffc0ffccffc0
def w417:=0xffccffccffc0ffc0ffccffccffc0ffc0
def w418:=0xffccffccffccff00ffccffccffccff00
def w419:=0xffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0
def w420:=0xffeeccccffeeccccffeeccccffeecccc
def w421:=0xffeeff00ffeeff00ffeeff00ffeeff00
def w422:=0xfff0aaa0fff0aaa0fff0aaa0fff0aaa0
def w423:=0xfff0ccc0fff0ccc0fff0ccc0fff0ccc0
def w424:=0xfff0f0f0fff0f0f0ffc0c0c0ffc0c0c0
def w425:=0xfff0fcf0fff0fcf0fff0fcf0fff0fcf0
def w426:=0xfff0ff0000000000fff0ff0000000000
def w427:=0xfff0ffc0fff0ffc0fff0ffc0fff0ffc0
def w428:=0xfff0fff088808880fff0fff088808880
def w429:=0xfff0fff0aaa0aaa0fff0fff0aaa0aaa0
def w430:=0xfff0fff0ccc0ccc0fff0fff0ccc0ccc0
def w431:=0xfff0fff0ffa0ffa0fff0fff0ffa0ffa0
def w432:=0xfff0fff0ffc0ffc0fff0fff0ffc0ffc0
def w433:=0xfff0fff0fff00000fff0fff0fff00000
def w434:=0xfff0fff0fff0ff00fff0fff0fff0ff00
def w435:=0xfff0fff0fff0fff0ccc0ccc0ccc0ccc0
def w436:=0xfff0fff0fff0fff0ffc0ffc0ffc0ffc0
def w437:=0xfffaf0f0fffaf0f0fffaf0f0fffaf0f0
def w438:=0xffff0000aaaa0000ffff0000aaaa0000
def w439:=0xffff0000cccc0000ffff0000cccc0000
def w440:=0xffff00ccffff00ccffff00ccffff00cc
def w441:=0xffff0a0affff0a0affff0a0affff0a0a
def w442:=0xffff3300ffff3300ffff3300ffff3300
def w443:=0xffff5050ffff5050ffff5050ffff5050
def w444:=0xffffa8a8ffffa8a8ffffa8a8ffffa8a8
def w445:=0xffffaa00ffffaa00ffff8800ffff8800
def w446:=0xffffaaaaffffaaaacccc8888cccc8888
def w447:=0xffffc0c0ffff8080ffffc0c0ffff8080
def w448:=0xffffcc88ffffcc88ffffcc88ffffcc88
def w449:=0xffffccccaa008800ffffccccaa008800
def w450:=0xffffccccffff8888ffffccccffff8888
def w451:=0xfffff0a0fffff0a0fffff0a0fffff0a0
def w452:=0xfffff0f0aaaaa0a0fffff0f0aaaaa0a0
def w453:=0xfffff0f0ccccc0c0fffff0f0ccccc0c0
def w454:=0xfffff0f0ff00f000fffff0f0ff00f000
def w455:=0xfffff0f0fffff0f0ccccc0c0ccccc0c0
def w456:=0xfffffc00fffffc00fffffc00fffffc00
def w457:=0xffffff0088888800ffffff0088888800
def w458:=0xffffff00aaaaaa00ffffff00aaaaaa00
def w459:=0xffffff00cccccc00ffffff00cccccc00
def w460:=0xffffff00f0f0f000ffffff00f0f0f000
def w461:=0xffffff00ffaaff00ffffff00ffaaff00
def w462:=0xffffff00ffccff00ffffff00ffccff00
def w463:=0xffffff00fff0ff00ffffff00fff0ff00
def w464:=0xffffffff88008800ffffffff88008800
def w465:=0xffffffff88880000ffffffff88880000
def w466:=0xffffffffa000a000ffffffffa000a000
def w467:=0xffffffffa0a0a0a0ffffffffa0a0a0a0
def w468:=0xffffffffa800a800ffffffffa800a800
def w469:=0xffffffffaa88aa88ffffffffaa88aa88
def w470:=0xffffffffc0c00000ffffffffc0c00000
def w471:=0xffffffffcccc0000ffffffffcccc0000
def w472:=0xfffffffff0f00000fffffffff0f00000
def w473:=0xffffffffffffffffc8c8c8c8c8c8c8c8
def w474:=0xffffffffffffffffccc0ccc0ccc0ccc0
def w475:=0xffffffffffffffffcccc8888cccc8888
def w476:=0xffffffffffffffffccccc0c0ccccc0c0
def w477:=0xffffffffffffffffcccccc00cccccc00
def s1_T : Nat := 0xeee0eac0eee0eac0eee0eac0eee0eac0
def s1_R : List Nat := [0,1,2,3,4]
def s1_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,43,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RN (RN (RN (RL (6,2)) (RL (25,24))) (RL (11,10))) (RN (RN (RL (26,10)) (RL (9,0))) (RL (6,18)))) (RN (RN (RN (RL (21,5)) (RL (6,0))) (RL (26,19))) (RN (RL (6,20)) (RL (14,12))))) (RN (RN (RN (RN (RL (9,1)) (RL (11,1))) (RL (7,5))) (RN (RN (RL (9,5)) (RL (7,4))) (RL (13,12)))) (RN (RN (RN (RL (21,17)) (RL (21,4))) (RL (6,10))) (RN (RL (6,5)) (RL (22,20)))))) (RN (RN (RN (RN (RN (RL (9,8)) (RL (25,1))) (RL (26,18))) (RN (RN (RL (11,3)) (RL (6,3))) (RL (7,2)))) (RN (RN (RN (RL (21,20)) (RL (22,18))) (RL (14,10))) (RN (RL (9,17)) (RL (13,1))))) (RN (RN (RN (RN (RL (6,4)) (RL (9,3))) (RL (13,5))) (RN (RL (21,19)) (RL (22,4)))) (RN (RN (RN (RL (7,3)) (RL (25,17))) (RL (9,24))) (RN (RL (26,24)) (RL (21,1))))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D3 : BTree StP := BL []
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := levelEmpty
noncomputable def s1_G4x0:=[([w0,w97,w3,w1,w4],0xa95a71adc0c1a3c54a0c34a2c14a67ca67ca81a25c),([w153,w0,w2,w1,w4],0xa4c53a3c54a0c3a67ca67ca9c4a71a1c31a2c14a17c2),([w0,w2,w103,w1,w4],0xa95a71a1c31a3c54a8c1ca2c14a95a8c1ca81a9c4),([w230,w0,w2,w3,w1],0xa1c31a0c3a2c14a62a81a7c2a4c53a81a9c4a62)]
noncomputable def s1_G4x1:=[([w0,w2,w3,w1,w109],0xa4c53a95a71c3a3c54a0c3a6c3ca62a62a62a7c2),([w302,w2,w3,w1,w4],0xa4c53a71a1c31a95a0c3a2c15ca62a62a62a425c),([w113,w0,w3,w1,w4],0xa4c53a71a1c31a62a62a81a3c54a0c34a2c14a425c),([w0,w2,w3,w1,w142],0xa4c53a71adc4c1a3c54a8c4ca2c14a95a8c4ca81a9c4),([w0,w2,w3,w104,w4],0xa4c53a71a1c31a3c54a0c3a2c14aec65a632a81a9c4),([w90,w2,w3,w1,w4],0xa4c53a71a1c31a3c54abc3a71a62a62a62a425c),([w0,w2,w3,w1,w442],0xa4c0ca71adc0c1a3c54a4c0ca2c14a7c2a62a81a425c),([w0,w2,w3,w1,w215],0xa4c53a71a1c31a3c54a0c3a2c14a62a62a81a425c),([w0,w2,w3,w1,w107],0xa95a751a1c31a3c54a0c3a6c4a62a62a81a425c)]
noncomputable def s1_G4x2:=[([w0,w2,w3,w1,w443],0xa4c53a581a1c38a9c4a0c3a2c84a62a62a62a7c2),([w0,w2,w190,w1,w4],0xa95a71a1c31a3c54a1c0ca2c14a62a62a7c2a425c),([w0,w2,w99,w1,w4],0xa8c3a71adc31a6c93ca0c3a2c4a62a62a81a7c2),([w0,w2,w80,w1,w4],0xa4c53a71a1c31a95a0c3a2c4a95abc32a81a7c2),([w117,w0,w2,w1,w4],0xa4c53a3c54a0c3a62a62a425ca71a1c31a2c14a81),([w149,w0,w2,w1,w4],0xa4c53a3c54a0c3a62a62a425ca71a1c31a2c14a81)]
noncomputable def s1_G4x3:=[([w87,w0,w3,w1,w4],0xa4c53a2c1a1c31a62a62a81a3c54a0c3a2c1a425c),([w69,w2,w3,w1,w4],0xa4c53a71a1c31a3c54a0c3a2c14a62a62a812a425c),([w156,w2,w3,w1,w4],0xa4c53a71a1c31a3c54a0c3a71a62a62a81a425c),([w79,w0,w2,w3,w1],0xa1c31a0c3a2c14a62a81a425ca4c53a71a3c54a62),([w0,w313,w3,w1,w4],0xa4c53a2c1a1c31a3c54a8c3a2c1a62a62a62a425c),([w0,w2,w3,w1,w65],0xa0c3a81a1c31a3c9ca0c3a2c14a57c2a62a81a425c),([w246,w0,w2,w3,w4],0xa71a95a2c14a62a81a7c2a4c53a81a9c4a62)]
noncomputable def s1_G4x4:=[([w268,w2,w3,w1,w4],0xa4c53a78a1c38a3c54a0c3a2c84a62a62a62a425c),([w0,w72,w3,w1,w4],0xa4c53a95a1c2c3a3c54a6c4a2c14a62a62a62a425c),([w0,w73,w3,w1,w4],0xa4c53afc75a71c3a3c54a8c3a2c1a62a62a62a425c),([w0,w174,w2,w1,w4],0xa4c53a3c54a0c3a71a1c31a2c14a62a62a425ca81),([w0,w2,w96,w3,w4],0xa71a4c53a1c31a3c54a2c14a0c3a67ca81a67ca9c4),([w148,w0,w2,w3,w4],0xa71a95a2c19ca95a81a7c2a4c53a1c31a39c4a632),([w0,w2,w3,w385,w4],0xa4c53a78a1c1a3c54a9c4a2c84a95a632a0d82a7c2),([w0,w2,w3,w1,w30],0xa4c53a71a1c31a95a0c3a2c14a652abc32a81a425c),([w0,w2,w1,w141,w4],0xa71a4c53a1c31a3c54a2c14a0c3a62a81a62a425c)]
noncomputable def s1_G4x5:=[([w270,w2,w3,w1,w4],0xa4c53a71a1c31a95a0c3a2c15ca62a62a62a7c2),([w88,w0,w2,w3,w1],0xa1c31a0c3a71a62a81a425ca4c53a71a3c54a62),([w0,w304,w2,w3,w4],0xa71a3c54a2c14a4c53a1c31a0c3a62a81a425ca62),([w160,w0,w2,w3,w4],0xa71a3c54a2c14a62a81a425ca4c53a1c31a0c3a62),([w250,w0,w2,w3,w4],0xa71a3c54a2c14a62a81a425ca4c53a1c31a0c3a62)]
noncomputable def s1_G4x6:=[([w0,w2,w3,w53,w4],0xa4c53a95a1c1a95a0c3a6c72ca62a62a62a7c2),([w0,w2,w3,w1,w440],0xa50c3a95a1c31a3c54a8c3a3c2c1a62a62a81a7c2),([w271,w0,w2,w3,w1],0xa1c31a0c3a2c14a62a81a425ca4c53a71a3c54a62),([w2,w95,w3,w1,w4],0xa4c53a78a1c38a62a62a812a95a0c3a2c85ca425c),([w0,w2,w323,w3,w1],0xa1c31a4c53a71a0c3a2c14a3c54a62a81a62a425c),([w2,w98,w3,w1,w4],0xa4c53a71a1c31a62a62a81a3c54a0c3a2c14a425c),([w0,w2,w131,w3,w1],0xa1c31a4c53a71a0c3a2c14a95abc32a81a652a425c),([w0,w305,w2,w3,w1],0xa1c31a0c3a2c14a4c53a71a95abc32a81a425ca652),([w0,w2,w3,w45,w1],0xa95a1c31a751a0c3a3c54a2c14a62a62a81a425c),([w0,w2,w3,w1,w105],0xa4c53a71a1c31a3c54a0c3a71a62a62a81a425c),([w256,w0,w2,w3,w1],0xa1c31a0c3a2c14a62a81a425ca4c53a71a3c54a62)]
noncomputable def s1_G4x7:=[([w0,w2,w3,w346,w1],0xa95a1c31a751a0c3a3c54a6c4a62a62a81a425c),([w226,w0,w2,w3,w1],0xa1c31a0c3a2c19ca67ca81a9c7c5ca4c53a71a59c4a67c)]
noncomputable def s1_G4x8:=[([w68,w2,w3,w1,w4],0xa8c94ca71adc8c1a6c5ca6c5ca2c15ca62a62a62a7c2),([w70,w2,w3,w1,w4],0xa95a95abc1c1a3c54aacbca6c4a62a62a62a425c),([w228,w0,w2,w3,w1],0xaac3a0c3a2c14a62a81a425ca0c3a71a3c54a7c2),([w253,w0,w2,w1,w4],0xa95a3c54a0c3a62a62a425ca71a0c3a2c14a7c2),([w0,w324,w3,w1,w4],0xa4c53a95aac3a3c54aac3a2c14a67ca67ca81a25c),([w0,w132,w3,w1,w4],0xa8c3a2c1a1c31a3c5a0c3a6c4aec92abc32a81a425c),([w262,w0,w3,w1,w4],0xa95a95a1c0c1a62a62a81a3c54aac34a2c14a425c),([w264,w0,w3,w1,w4],0xa95a71aac3a62a62a81a3c54aac3a2c14a9c25c),([w0,w2,w3,w1,w441],0xa95a71aac3a3c54a0c3a2c14a95a8c3a71a9c4),([w0,w2,w3,w50,w4],0xa4c5afc91a1c31a6c4a0c3a6c4a62abc32a81a425c),([w231,w0,w2,w3,w1],0xa8c71caac8ca6c4a62a62a425ca95a751a3c54a62)]
noncomputable def s1_D4:=(BN (BN (BN (BN (BN (BL s1_G4x0) (BL s1_G4x1)) (BL s1_G4x2)) (BL s1_G4x3)) (BN (BN (BL s1_G4x4) (BL s1_G4x5)) (BN (BL s1_G4x6) (BL s1_G4x7)))) (BL s1_G4x8))
set_option maxHeartbeats 0 in theorem s1_C4x0 : K true s1_T s1_t 3 s1_D3 s1_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C4x1 : K true s1_T s1_t 3 s1_D3 s1_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C4x2 : K true s1_T s1_t 3 s1_D3 s1_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C4x3 : K true s1_T s1_t 3 s1_D3 s1_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C4x4 : K true s1_T s1_t 3 s1_D3 s1_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C4x5 : K true s1_T s1_t 3 s1_D3 s1_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C4x6 : K true s1_T s1_t 3 s1_D3 s1_G4x6 = true := rfl
theorem s1_C4x7 : K true s1_T s1_t 3 s1_D3 s1_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C4x8 : K true s1_T s1_t 3 s1_D3 s1_G4x8 = true := rfl
theorem s1_I4 : LevelNT true s1_T 4 s1_D4 := (LN (LN (LN (LN (LN (LL s1_B s1_W s1_I3 s1_C4x0) (LL s1_B s1_W s1_I3 s1_C4x1)) (LL s1_B s1_W s1_I3 s1_C4x2)) (LL s1_B s1_W s1_I3 s1_C4x3)) (LN (LN (LL s1_B s1_W s1_I3 s1_C4x4) (LL s1_B s1_W s1_I3 s1_C4x5)) (LN (LL s1_B s1_W s1_I3 s1_C4x6) (LL s1_B s1_W s1_I3 s1_C4x7)))) (LL s1_B s1_W s1_I3 s1_C4x8))
noncomputable def s1_G5x0:=[([w20,w0,w2,w3,w1,w4],0xa95a71adc8c1a3c54a6c4a2c14a95a8cbc6a81a9c4a05a3a01a04a2),([w23,w0,w2,w3,w1,w4],0xa95a71adc8c1a3c54a6c4a2c14a95afd8c2a81a7c2a95a3a81a9c4a6),([w0,w16,w2,w3,w1,w4],0xa4c53a71a1c31a3c54aad34a2c14a95a0cacc1a6ca62a62a81a425ca7c2),([w33,w0,w2,w3,w1,w4],0xa4c53a71a1c31a95a9d6c3a71a62a62a81a7c2a05a0ca71a4a02),([w9,w0,w2,w3,w1,w4],0xa4c53a71a1c31a3c54a0c3a71a62a62a81a425ca05a0c3a81a9ca7c),([w0,w2,w64,w3,w1,w4],0xa4c53a71a1c31a05a03a01a95a0c3a2c19ca4a95abc37ca81a2a9c7c5c),([w155,w0,w2,w3,w1,w4],0xa4c53a71a1c31a3c54a0c3a71a95abc37ca81a10e7c4a95a0c3a71a9ca2),([w161,w0,w2,w3,w1,w4],0xa4c53a71a1c31a95a0c3a2c19ca62a62a81a10e9c2a95a8c3a81a4a7c),([w0,w2,w18,w3,w1,w4],0xa4c53a71a1c31a05aacacca3c54a0c3a2c14a3d4a62a62a81a1d2a425c),([w229,w0,w2,w3,w1,w4],0xa8d8c5a71acc1a3c54a6c4a2c14a62a62a81a425ca9a3acc1a3d4a62)]
noncomputable def s1_G5x1:=[([w0,w2,w3,w60,w1,w4],0xa4c53a95a8c3a78a1c38a1a3c54a0c3a6c4a2c84a95a8c3a2a00e68a9c4),([w154,w0,w2,w3,w1,w4],0xa95a71a4dac1a3c54a6c4a2c14a62a62a81a425ca95a3acca6c4a62),([w227,w0,w2,w3,w1,w4],0xa8c3a6d97aac3a6c4a0c3a6c4a62a62a62a425ca5aac3a1a6c4a1d2),([w252,w0,w2,w3,w1,w4],0xa8c3a6d51a1c31a3c54a0c3a6c4a62a62a81a425ca9a8c3a7a6c4a7d2),([w159,w0,w2,w3,w1,w4],0xa95a71adc0c1a3c54a9d0c4a2c14a62a62a81a425ca05a3a01a6ca7c2),([w163,w0,w2,w3,w1,w4],0xa4c53a71a1c31a3c54a0c3a2c14a95afd63a81a9c4a95a8cacc1a6c4a2)]
noncomputable def s1_G5x2:=[([w0,w2,w3,w1,w31,w4],0xa05a4c53a8ca71a81a1c31a3c54a9c4a0c3a2c14a95a6abc32a81a7c2),([w151,w0,w2,w3,w1,w4],0xa4c53a95a71c3a3c54a0c3abd74a62a62a62a425ca95a0c3a1a6ca7c2),([w225,w0,w2,w3,w1,w4],0xa4c53a71a1c31a2d6c5a0c3a71a62a62a81a7c2a9a0c3a71a4a7c2),([w0,w2,w3,w24,w1,w4],0xa4c53a9a8ca71a1c31a01a3c54a0c3a6c4a2c14a62a62a7d2a81a425c),([w162,w0,w2,w3,w1,w4],0xa4c53a78a1c38a3c54a0c3a2c84a95abc32a0d82a7c2a05a03a1a9c4a6),([w269,w0,w2,w3,w1,w4],0xa4c53a71a1c31a6c4a0c3a2c14add52a8c3a81a425ca9a8c3acd1a6c4a6),([w0,w7,w2,w3,w1,w4],0xa4c53a95a71c3a95a0c3a6c72ca05a03a1a4a62a62a62a7c2a02),([w0,w14,w2,w3,w1,w4],0xa4c53a71a1c31a3c54a0c3a71a9a8c3acd1a6ca62a62a81a425ca02),([w0,w2,w3,w1,w4,w54],0xa9a03a4c53a81a71a1c31a9c4a6c4a0c3a2c14a2aec65a8c3a81a9c4),([w0,w2,w3,w1,w26,w4],0xa95a95a3a71a71adc0c1a95a4aad6c0ca71a62a62a62a81a7c2)]
noncomputable def s1_G5x3:=[([w62,w0,w2,w3,w1,w4],0xa8d93a71a1c31a6c4a0c3a2c14a62a62a81a425ca5a8ca71a5d4a62),([w0,w2,w3,w1,w4,w47],0xa5a0c3a8c3a01a71a1c31a4a6c93ca0c3a71a7c2a62a62a81a7c2),([w34,w0,w2,w3,w1,w4],0xa4c53a95a4dcc3a3c54a0c3a6c4a62a62a62a425ca95aaca1a6c4a62),([w0,w2,w11,w3,w1,w4],0xa8c3afc91a1c31a5a03a7a6c4a0c3a6c4a5d4a62a62a81a62a425c)]
noncomputable def s1_G5x4:=[([w0,w2,w3,w35,w1,w4],0xa4c53a05a0c3a95aac3a7a3c54a0c3a6ca2c14a62a62a7c2a81a425c),([w0,w2,w3,w1,w4,w27],0xa9a8c3a8c3a1afc75aac3a04a3c54a0c3a6c4a62a62a62a62a425c),([w8,w0,w2,w3,w1,w4],0xa4c53a95aac3a3c54a0c3a6c4a95abc32a00e12a7c2a95aac3a8a9c4a6),([w150,w0,w2,w3,w1,w4],0xa4c53a95aac3a3c54a0c3a6c4a95a8c3a0d61a9c4a05a8c3a8a04a2),([w12,w0,w2,w3,w1,w4],0xa8c3a71a1c31a6c4a0c3a2c14aec92a8c3a81a425ca5aed3a71a04a6),([w224,w0,w2,w3,w1,w4],0xa8c3a71a1c31a6c4a0c3a2c14add96a8c3a81a9c4a5a8c3a81a9c4a2),([w0,w2,w3,w1,w17,w4],0xa05a95a3a95a1accac1ca3c54a04a6c4a6c4a62a02a62a62a425c),([w0,w2,w3,w1,w4,w15],0xa5a3a8c94ca71a71acc1a6c4a6c4a6c4a2c14a02a62a62a81a425c),([w157,w0,w2,w3,w1,w4],0xa4c53a95aac3a95a0c3abd6c1a62a62a81a7c2a95aac3a7a4a62),([w263,w0,w2,w3,w1,w4],0xa8c3a71a1c31a2d94a0c3a71a62a62a81a425ca5aed3a71a6ca62)]
noncomputable def s1_D5:=(BN (BN (BN (BN (BL s1_G5x0) (BL s1_G5x1)) (BL [])) (BL s1_G5x2)) (BN (BL s1_G5x3) (BL s1_G5x4)))
set_option maxHeartbeats 0 in theorem s1_C5x0 : K true s1_T s1_t 4 s1_D4 s1_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C5x1 : K true s1_T s1_t 4 s1_D4 s1_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C5x2 : K true s1_T s1_t 4 s1_D4 s1_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C5x3 : K true s1_T s1_t 4 s1_D4 s1_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C5x4 : K true s1_T s1_t 4 s1_D4 s1_G5x4 = true := rfl
theorem s1_I5 : LevelNT true s1_T 5 s1_D5 := (LN (LN (LN (LN (LL s1_B s1_W s1_I4 s1_C5x0) (LL s1_B s1_W s1_I4 s1_C5x1)) levelEmpty) (LL s1_B s1_W s1_I4 s1_C5x2)) (LN (LL s1_B s1_W s1_I4 s1_C5x3) (LL s1_B s1_W s1_I4 s1_C5x4)))
noncomputable def s1_G6x0:=[([w0,w2,w3,w1,w4],0xa08c953a09751a0ccac31a06c954a06c0c34a06c714a09652a08c632a06812a09c7c42)]
noncomputable def s1_D6:=(BL s1_G6x0)
theorem s1_C6x0 : K true s1_T s1_t 5 s1_D5 s1_G6x0 = true := rfl
theorem s1_I6 : LevelNT true s1_T 6 s1_D6 := (LL s1_B s1_W s1_I5 s1_C6x0)
theorem s1_L : LowN true s1_R s1_T 7 := lowSearchT s1_B s1_I6 48 (rfl)
def s2_T : Nat := 0xeaa8eaa8eaa8eaa8eaa8eaa8eaa8eaa8
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,22,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RN (RN (RL (5,4)) (RL (9,0))) (RL (14,10))) (RN (RN (RL (9,1)) (RL (7,6))) (RL (7,1)))) (RN (RN (RN (RL (3,1)) (RL (13,12))) (RL (13,1))) (RN (RL (5,1)) (RL (3,6))))) (RN (RN (RN (RN (RL (14,12)) (RL (5,0))) (RL (5,6))) (RN (RN (RL (14,6)) (RL (11,10))) (RL (3,10)))) (RN (RN (RN (RL (3,2)) (RL (3,0))) (RL (11,1))) (RN (RL (9,8)) (RL (9,10)))))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D2 : BTree StP := BL []
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := levelEmpty
noncomputable def s2_G3x0:=[([w0,w2,w3,w40],0xa65a32a32a84a5c94a32),([w0,w130,w3,w1],0xa65a32a32a84a0c4a421),([w0,w2,w3,w379],0xa65a32a32a41a41a41),([w0,w322,w3,w1],0xa65a32a32a81a41a32)]
noncomputable def s2_G3x1:=[([w119,w0,w2,w1],0xa32a81a41a65a32a41),([w0,w2,w74,w1],0xa65a65a732a81a81a0c21),([w245,w0,w2,w3],0xa32a81a32a65a32a81),([w114,w0,w3,w1],0xa65a81a41a32a32a41),([w0,w7,w35,w1],0xa65a65a3ca81a81a0c21)]
noncomputable def s2_G3x2:=[([w0,w2,w3,w43],0xa65a532a97a81a81a0c21),([w113,w0,w3,w1],0xa65a81a41a32a32a41),([w0,w16,w3,w26],0xa97a2ca97a41a41a6c21),([w0,w97,w3,w1],0xa97a32a32a6c1a41a41),([w0,w21,w3,w1],0xa97a32a32a81a81a32),([w0,w2,w3,w345],0xa65a32a32a81a41a41),([w0,w311,w3,w1],0xa65a32a32a81a41a41),([w153,w0,w2,w1],0xa32a65a41a65a32a41),([w0,w2,w103,w1],0xa657a32a32a4c61a41a41)]
noncomputable def s2_G3x3:=[([w0,w2,w190,w1],0xa657a32a32a81a41a41),([w0,w2,w80,w1],0xa65a65a932a84a741a0c34),([w260,w0,w3,w1],0xa65a65a41a32a32a41),([w117,w0,w2,w1],0xa32a81a41a65a32a41),([w261,w0,w3,w1],0xa65a84a97a32a32a32),([w0,w326,w3,w1],0xa97a32a32a81a41a41),([w0,w2,w3,w138],0xa65a32a32a581a41a41)]
noncomputable def s2_G3x4:=[([w0,w2,w3,w377],0xa65a532a97a41a41a41),([w0,w2,w344,w1],0xa65a65a732a81a81a41),([w0,w93,w3,w1],0xa65a32a32a81a81a32),([w0,w2,w133,w1],0xa97a32a32a81a41a41)]
noncomputable def s2_G3x5:=[([w0,w2,w22,w1],0xa97a32a32a84a741a32),([w0,w2,w18,w17],0xa1ca32a32a41a9c1a41),([w0,w174,w2,w1],0xa65a65a932a81a41a41),([w165,w0,w2,w3],0xa32a41a41a65a32a81),([w164,w0,w2,w3],0xa32a41a41a65a32a81),([w251,w0,w2,w1],0xa32a81a32a65a32a741),([w0,w2,w325,w3],0xa65a97a632a41a81a41),([w0,w125,w3,w1],0xa97a32a32a81a41a41),([w0,w2,w96,w3],0xa65a97a632a41a581a41),([w148,w0,w2,w3],0xa32a97a32a65a32a84)]
noncomputable def s2_D3:=(BN (BL s2_G3x0) (BN (BN (BL s2_G3x1) (BN (BL s2_G3x2) (BL s2_G3x3))) (BN (BL s2_G3x4) (BL s2_G3x5))))
set_option maxHeartbeats 0 in theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s2_C3x1 : K true s2_T s2_t 2 s2_D2 s2_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem s2_C3x2 : K true s2_T s2_t 2 s2_D2 s2_G3x2 = true := rfl
set_option maxHeartbeats 0 in theorem s2_C3x3 : K true s2_T s2_t 2 s2_D2 s2_G3x3 = true := rfl
set_option maxHeartbeats 0 in theorem s2_C3x4 : K true s2_T s2_t 2 s2_D2 s2_G3x4 = true := rfl
set_option maxHeartbeats 0 in theorem s2_C3x5 : K true s2_T s2_t 2 s2_D2 s2_G3x5 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LN (LL s2_B s2_W s2_I2 s2_C3x0) (LN (LN (LL s2_B s2_W s2_I2 s2_C3x1) (LN (LL s2_B s2_W s2_I2 s2_C3x2) (LL s2_B s2_W s2_I2 s2_C3x3))) (LN (LL s2_B s2_W s2_I2 s2_C3x4) (LL s2_B s2_W s2_I2 s2_C3x5))))
noncomputable def s2_G4x0:=[([w0,w2,w3,w1,w17],0xa5a7a096a32a32a32a41a81a41a41),([w0,w2,w3,w35,w1],0xa65a65a7a65a3a092a81a81a41a41),([w8,w0,w2,w3,w1],0xa65a32a32a84a5c94a32a05a7a02a1),([w150,w0,w2,w3,w1],0xa65a32a32a65a8c91a32a65a7a32a4),([w157,w0,w2,w3,w1],0xa65a65a3c93a81a41a41a05a7a2a41),([w34,w0,w2,w3,w1],0xa1c95a32a32a81a41a41a6a7a02a41)]
noncomputable def s2_G4x1:=[([w9,w0,w2,w3,w1],0xa65a65a97a81a81a0c21a05a07a3a4),([w0,w2,w64,w3,w1],0xa65a05a07a65a97a2a65a97a1a0c34),([w155,w0,w2,w3,w1],0xa65a65a97a65a97aac42a65a97a3a1),([w161,w0,w2,w3,w1],0xa65a65a97a81a81aac31a65a97a2a4),([w0,w2,w18,w3,w1],0xa057a6a9a32a32a32a81a41a9c1a41),([w20,w0,w2,w3,w1],0xa97a32a32a4c61a41a41a5a07a02a8),([w23,w0,w2,w3,w1],0xa97a32a32a7c68a97a32a5a97a32a1),([w0,w16,w2,w3,w1],0xa97a053a97a6a97a2a81a41a41acc1),([w33,w0,w2,w3,w1],0xa97a2c52a97a81a41a41a6a07a3a41)]
noncomputable def s2_G4x2:=[([w159,w0,w2,w3,w1],0xa97a2c63a97a81a41a41a5a07a2a81),([w163,w0,w2,w3,w1],0xa97a32a32a7c51a41a41a6a97a32a8),([w0,w2,w3,w60,w1],0xa05a65a9a32a02a32a65a4a5c71a32),([w154,w0,w2,w3,w1],0xa1c67a32a32a81a41a41a5a9a02a81)]
noncomputable def s2_G4x3:=[([w0,w7,w2,w3,w1],0xa65a65a073a65a9a2a81a41a41abc1),([w162,w0,w2,w3,w1],0xa65a32a32a84a8c74a32a65a9a32a1),([w151,w0,w2,w3,w1],0xa65a65a3c72a81a41a41a05a9a3a41),([w0,w2,w3,w1,w26],0xa5a97a97a3a062a97a41a81a41a41),([w0,w2,w3,w1,w31],0xa6a07a97a02a32a32a1a4c58a97a32)]
noncomputable def s2_D4:=(BN (BL s2_G4x0) (BN (BN (BL []) (BN (BL s2_G4x1) (BL s2_G4x2))) (BL s2_G4x3)))
set_option maxHeartbeats 0 in theorem s2_C4x0 : K true s2_T s2_t 3 s2_D3 s2_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s2_C4x1 : K true s2_T s2_t 3 s2_D3 s2_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s2_C4x2 : K true s2_T s2_t 3 s2_D3 s2_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s2_C4x3 : K true s2_T s2_t 3 s2_D3 s2_G4x3 = true := rfl
theorem s2_I4 : LevelNT true s2_T 4 s2_D4 := (LN (LL s2_B s2_W s2_I3 s2_C4x0) (LN (LN levelEmpty (LN (LL s2_B s2_W s2_I3 s2_C4x1) (LL s2_B s2_W s2_I3 s2_C4x2))) (LL s2_B s2_W s2_I3 s2_C4x3)))
noncomputable def s2_G5x0:=[([w0,w2,w3,w1],0xa09657a06532a09732a06581a09741a03421)]
noncomputable def s2_D5:=(BL s2_G5x0)
theorem s2_C5x0 : K true s2_T s2_t 4 s2_D4 s2_G5x0 = true := rfl
theorem s2_I5 : LevelNT true s2_T 5 s2_D5 := (LL s2_B s2_W s2_I4 s2_C5x0)
theorem s2_L : LowN true s2_R s2_T 6 := lowSearchT s2_B s2_I5 5 (rfl)
def s3_T : Nat := 0xeeeaeac8eeeaeac8eeeaeac8eeeaeac8
def s3_R : List Nat := [0,1,2,3,4]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,1,3,4])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s3_B s2_B s2_L rfl,by simp⟩
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s3_t : Tabs := (1,0,s3_C.map (mkCut true s3_Z),RE,RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D5 : BTree StP := BL []
theorem s3_I5 : LevelNT true s3_T 5 s3_D5 := levelEmpty
noncomputable def s3_G6x0:=[([w0,w2,w3,w1,w4],0xa1a1a1a1a1a1a1a1a1a1)]
noncomputable def s3_D6:=(BL s3_G6x0)
theorem s3_C6x0 : K true s3_T s3_t 5 s3_D5 s3_G6x0 = true := rfl
theorem s3_I6 : LevelNT true s3_T 6 s3_D6 := (LL s3_B s3_W s3_I5 s3_C6x0)
theorem s3_L : LowN true s3_R s3_T 7 := lowSearchT s3_B s3_I6 48 (rfl)
def s4_T : Nat := 0xeae8eaa8eae8eaa8eae8eaa8eae8eaa8
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,6,22)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,6,[0,1,2,3])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s2_B s2_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s4_t : Tabs := (1,0,s4_C.map (mkCut true s4_Z),RE,RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D5 : BTree StP := BL []
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := levelEmpty
noncomputable def s4_G6x0:=[([w0,w2,w3,w1,w4],0xa1a1a1a1a1a1a1a1a1a1)]
noncomputable def s4_D6:=(BL s4_G6x0)
theorem s4_C6x0 : K true s4_T s4_t 5 s4_D5 s4_G6x0 = true := rfl
theorem s4_I6 : LevelNT true s4_T 6 s4_D6 := (LL s4_B s4_W s4_I5 s4_C6x0)
theorem s4_L : LowN true s4_R s4_T 7 := lowSearchT s4_B s4_I6 48 (rfl)
def s5_T : Nat := 0xeaa8c000eaa8c000eaa8c000eaa8c000
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,10,14),(3,6,14),(4,3,19)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s5_B s2_B s2_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s5_t : Tabs := (1,0,s5_C.map (mkCut true s5_Z),RE,RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D5 : BTree StP := BL []
theorem s5_I5 : LevelNT true s5_T 5 s5_D5 := levelEmpty
noncomputable def s5_G6x0:=[([w0,w2,w3,w1,w4],0xa1a1a1a1a1a1a1a1a1a1)]
noncomputable def s5_D6:=(BL s5_G6x0)
theorem s5_C6x0 : K true s5_T s5_t 5 s5_D5 s5_G6x0 = true := rfl
theorem s5_I6 : LevelNT true s5_T 6 s5_D6 := (LL s5_B s5_W s5_I5 s5_C6x0)
theorem s5_L : LowN true s5_R s5_T 7 := lowSearchT s5_B s5_I6 48 (rfl)
def s6_T : Nat := 0xa888a080a888a080a888a080a888a080
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,13,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RN (RL (13,12)) (RL (19,25))) (RN (RL (19,18)) (RL (19,11)))) (RN (RN (RL (7,3)) (RL (13,9))) (RL (19,3)))) (RN (RN (RN (RL (7,5)) (RL (19,17))) (RL (13,5))) (RN (RN (RL (7,6)) (RL (13,25))) (RL (13,11))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D3 : BTree StP := BL []
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := levelEmpty
noncomputable def s6_G4x0:=[([w0,w2,w3,w1,w4],0xa3c76a72c3a1c3a0c2a692a328a51a41a51a41)]
noncomputable def s6_D4:=(BL s6_G4x0)
theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_C4x0)
theorem s6_L : LowN true s6_R s6_T 5 := lowSearchT s6_B s6_I4 48 (rfl)
def s7_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  intro s hs; cases hs
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s7_t : Tabs := (0,6,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RL (5,4)) (RL (6,2))) (RL (3,2))) (RN (RN (RL (6,4)) (RL (5,1))) (RL (3,1)))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0:=[([w0,w2,w3],0xa6542a6531a4321)]
noncomputable def s7_D3:=(BL s7_G3x0)
theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_C3x0)
theorem s7_L : LowN true s7_R s7_T 4 := lowSearchT s7_B s7_I3 63 (rfl)
def s8_T : Nat := 0xa880a880a880a880a880a880a880a880
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s8_B s7_B s7_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s8_t : Tabs := (1,0,s8_C.map (mkCut true s8_Z),RE,RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D3 : BTree StP := BL []
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := levelEmpty
noncomputable def s8_G4x0:=[([w0,w2,w3,w1],0xa1a1a1a1a1a1)]
noncomputable def s8_D4:=(BL s8_G4x0)
theorem s8_C4x0 : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := rfl
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LL s8_B s8_W s8_I3 s8_C4x0)
theorem s8_L : LowN true s8_R s8_T 5 := lowSearchT s8_B s8_I4 5 (rfl)
def s9_T : Nat := 0xa8808880a8808880a8808880a8808880
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,13,29)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s9_B s8_B s8_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s9_t : Tabs := (1,0,s9_C.map (mkCut true s9_Z),RE,RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D4 : BTree StP := BL []
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := levelEmpty
noncomputable def s9_G5x0:=[([w0,w2,w3,w1,w4],0xa1a1a1a1a1a1a1a1a1a1)]
noncomputable def s9_D5:=(BL s9_G5x0)
theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LL s9_B s9_W s9_I4 s9_C5x0)
theorem s9_L : LowN true s9_R s9_T 6 := lowSearchT s9_B s9_I5 48 (rfl)
def s10_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s10_B s7_B s7_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s10_t : Tabs := (1,6,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RL (5,4)) (RL (6,2))) (RL (6,4))) (RN (RN (RL (3,2)) (RL (5,1))) (RL (3,1)))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D3 : BTree StP := BL []
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := levelEmpty
noncomputable def s10_G4x0:=[([w0,w2,w3,w1],0xa1a1a1a1a7632a5342)]
noncomputable def s10_D4:=(BL s10_G4x0)
theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_C4x0)
theorem s10_L : LowN true s10_R s10_T 5 := lowSearchT s10_B s10_I4 5 (rfl)
def s11_T : Nat := 0xeae8ea00eae8ea00eae8ea00eae8ea00
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,3,19)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s11_B s10_B s10_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s11_t : Tabs := (1,13,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RL (9,8)) (RL (19,18))) (RN (RL (21,17)) (RL (21,5)))) (RN (RN (RL (19,17)) (RL (11,10))) (RL (9,1)))) (RN (RN (RN (RL (14,12)) (RL (19,3))) (RL (14,6))) (RN (RN (RL (14,10)) (RL (13,12))) (RL (22,6))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D4 : BTree StP := BL []
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := levelEmpty
noncomputable def s11_G5x0:=[([w0,w2,w3,w1,w4],0xa1a1c965a8765a4c943a8743a6543a1c90c2a870c2a63c52a42c32)]
noncomputable def s11_D5:=(BL s11_G5x0)
theorem s11_C5x0 : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LL s11_B s11_W s11_I4 s11_C5x0)
theorem s11_L : LowN true s11_R s11_T 6 := lowSearchT s11_B s11_I5 48 (rfl)
def s12_T : Nat := 0xeac8eac8eac8eac8eac8eac8eac8eac8
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := []
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  intro s hs; cases hs
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s12_t : Tabs := (0,10,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RL (3,2)) (RL (6,12))) (RL (6,5))) (RN (RL (6,2)) (RL (9,8)))) (RN (RN (RN (RL (3,1)) (RL (9,5))) (RL (9,12))) (RN (RL (9,1)) (RL (6,4))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0:=[([w0,w2,w3,w1],0xa0c43a492a82a71a361a215)]
noncomputable def s12_D3:=(BL s12_G3x0)
theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
theorem s12_L : LowN true s12_R s12_T 4 := lowSearchT s12_B s12_I3 5 (rfl)
def s13_T : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s13_B s7_B s7_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s13_t : Tabs := (1,6,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RL (5,4)) (RL (14,10))) (RL (14,12))) (RN (RN (RL (3,2)) (RL (5,1))) (RL (3,1)))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D3 : BTree StP := BL []
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := levelEmpty
noncomputable def s13_G4x0:=[([w0,w2,w3,w1],0xa1a1a1a1a7632a5342)]
noncomputable def s13_D4:=(BL s13_G4x0)
theorem s13_C4x0 : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_C4x0)
theorem s13_L : LowN true s13_R s13_T 5 := lowSearchT s13_B s13_I4 5 (rfl)
def s14_T : Nat := 0xeae8ea00eaa8c000eae8ea00eaa8c000
def s14_R : List Nat := [0,1,2,3,4,5]
def s14_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,10,14),(3,6,14),(4,3,19),(5,9,41)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,7,[0,2,3,4,5]),(0xaaaaaaaa00000000aaaaaaaa,6,[4,1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[0,1,3,4,5]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[4,3,5,1,2]),(0xffff0000ffff0000ffff0000ffff0000,7,[0,1,2,3,5]),(0xffff000000000000ffff0000,6,[0,1,2,3]),(0xffffffff00000000ffffffff,7,[0,1,2,3,4]),(0x33333333333333333333333333333333,5,[0,3,4,2,5]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[4,0,1,2,5]),(0xffffffff00000000ffffffff00000000,6,[0,1,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,3,4,1,5]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,4,[3,4,1,5]),(0xff000000ff000000ff000000ff0000,5,[0,1,2,5]),(0x22222222222222222222222222222222,4,[3,4,2,5]),(0xff00ff0000000000ff00ff00000000,5,[4,0,1,2]),(0xff00000000000000ff000000000000,4,[0,1,2])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s14_B s1_B s1_L rfl,mkSlice (w:=1) s14_B s2_B s2_L rfl,mkSlice (w:=4) s14_B s1_B s1_L rfl,mkSlice (w:=1) s14_B s3_B s3_L rfl,mkSlice (w:=16) s14_B s4_B s4_L rfl,mkSlice (w:=16) s14_B s2_B s2_L rfl,mkSlice (w:=0) s14_B s5_B s5_L rfl,mkSlice (w:=0) s14_B s6_B s6_L rfl,mkSlice (w:=0) s14_B s9_B s9_L rfl,mkSlice (w:=32) s14_B s11_B s11_L rfl,mkSlice (w:=0) s14_B s6_B s6_L rfl,mkSlice (w:=1) s14_B s12_B s12_L rfl,mkSlice (w:=16) s14_B s13_B s13_L rfl,mkSlice (w:=1) s14_B s12_B s12_L rfl,mkSlice (w:=32) s14_B s8_B s8_L rfl,mkSlice (w:=48) s14_B s7_B s7_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (1,[(2,1,3),(2,2,4)]))) (RN (RL (0,[(0,2,3)])) (RL (1,[(0,0,2),(1,3,4)])))) (RN (RN (RL (0,[(2,0,2)])) (RL (0,[(0,1,2),(2,0,5)]))) (RN (RL (1,[(0,0,1)])) (RL (1,[(0,0,1),(1,3,4)]))))) (RN (RN (RN (RL (15,[])) (RL (2,[(3,0,3)]))) (RN (RL (2,[(0,2,3)])) (RL (0,[(1,0,2)])))) (RN (RN (RL (2,[(2,1,2)])) (RL (2,[(1,0,2)]))) (RL (2,[(2,2,4)]))))) (RN (RN (RN (RN (RL (13,[])) (RL (3,[(2,0,4)]))) (RN (RL (3,[(1,1,3)])) (RL (1,[(3,0,2)])))) (RN (RN (RL (2,[(0,0,1)])) (RL (2,[(1,2,3)]))) (RL (0,[(0,0,3),(1,2,5)])))) (RN (RN (RN (RL (3,[])) (RL (0,[(2,0,3)]))) (RN (RL (1,[(0,0,2)])) (RL (0,[(3,1,3),(1,4,5)])))) (RN (RN (RL (0,[(0,0,2)])) (RL (6,[(0,2,4)]))) (RL (2,[(1,2,4)])))))) (RN (RN (RN (RN (RN (RL (10,[])) (RL (1,[(0,2,3)]))) (RN (RL (2,[(0,0,3),(1,4,5)])) (RL (1,[(2,0,2)])))) (RN (RN (RL (2,[(2,0,2)])) (RL (5,[(2,2,3)]))) (RL (0,[(2,0,2),(1,4,5)])))) (RN (RN (RN (RL (14,[])) (RL (2,[(0,1,2)]))) (RN (RL (0,[(3,2,3)])) (RL (0,[(1,1,2),(3,4,5)])))) (RN (RN (RL (4,[(0,1,2)])) (RL (1,[(0,0,1),(2,2,4)]))) (RL (1,[(0,1,2)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (1,[(1,1,3)]))) (RN (RL (4,[(0,0,1)])) (RL (0,[(0,0,3),(1,1,5)])))) (RN (RN (RL (1,[(2,2,3)])) (RL (3,[(0,3,4)]))) (RL (0,[(2,2,4)])))) (RN (RN (RN (RL (1,[])) (RL (5,[(1,1,3)]))) (RN (RL (0,[(1,1,2)])) (RL (0,[(1,1,4)])))) (RN (RN (RL (2,[(0,1,3)])) (RL (3,[(2,1,4)]))) (RL (1,[(2,2,3),(2,1,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (11,[])) (RL (3,[(2,0,3)]))) (RN (RL (2,[(0,0,2)])) (RL (6,[(0,1,4)])))) (RN (RN (RL (0,[(0,0,3)])) (RL (0,[(3,0,3)]))) (RL (2,[(0,0,3),(1,2,5)])))) (RN (RN (RN (RL (9,[])) (RL (2,[(0,1,2),(2,0,5)]))) (RN (RL (4,[(0,0,2)])) (RL (0,[(2,0,2),(1,1,5)])))) (RN (RN (RL (0,[(2,1,2)])) (RL (1,[(1,0,3)]))) (RL (4,[(2,0,2)]))))) (RN (RN (RN (RN (RL (0,[])) (RL (0,[(1,2,3)]))) (RN (RL (2,[(2,0,2),(1,4,5)])) (RL (0,[(2,0,1)])))) (RN (RN (RL (0,[(0,0,1)])) (RL (5,[(1,2,3)]))) (RL (0,[(0,2,3),(1,4,5)])))) (RN (RN (RN (RL (6,[])) (RL (1,[(1,2,3)]))) (RN (RL (0,[(0,0,3),(1,4,5)])) (RL (0,[(3,1,3)])))) (RN (RN (RL (1,[(2,0,3)])) (RL (1,[(3,0,1)]))) (RL (2,[(0,2,3),(1,4,5)])))))) (RN (RN (RN (RN (RN (RL (12,[])) (RL (3,[(1,0,1)]))) (RN (RL (3,[(0,0,1)])) (RL (3,[(2,1,3)])))) (RN (RN (RL (2,[(0,0,3)])) (RL (2,[(2,0,3)]))) (RL (2,[(3,2,3)])))) (RN (RN (RN (RL (4,[])) (RL (5,[(2,1,3)]))) (RN (RL (4,[(2,0,1)])) (RL (0,[(3,1,2)])))) (RN (RN (RL (6,[(0,1,2)])) (RL (1,[(2,0,1)]))) (RL (5,[(0,1,2)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(1,2,4),(3,1,5)]))) (RN (RL (3,[(1,1,4)])) (RL (4,[(0,0,1),(1,3,5)])))) (RN (RN (RL (1,[(2,1,3)])) (RL (4,[(0,0,2),(1,3,5)]))) (RL (0,[(1,2,4)])))) (RN (RN (RN (RL (5,[])) (RL (0,[(0,1,2)]))) (RN (RL (1,[(0,0,3)])) (RL (0,[(3,0,1)])))) (RN (RN (RL (0,[(0,1,3)])) (RL (1,[(0,0,2),(2,1,4)]))) (RL (1,[(0,1,3)]))))))))
def s14_t : Tabs := (113,67,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RN (RN (RN (RN (RL (14,12)) (RL (19,39))) (RL (29,13))) (RN (RL (14,6)) (RL (14,11)))) (RN (RN (RL (19,3)) (RL (53,49))) (RN (RL (43,35)) (RL (21,7))))) (RN (RN (RN (RL (54,22)) (RL (27,26))) (RN (RL (15,11)) (RL (19,11)))) (RN (RN (RL (25,24)) (RL (45,37))) (RN (RL (30,22)) (RL (57,49)))))) (RN (RN (RN (RN (RN (RL (21,20)) (RL (41,1))) (RL (51,35))) (RN (RL (41,11)) (RL (21,52)))) (RN (RN (RL (19,18)) (RL (43,42))) (RN (RL (54,50)) (RL (19,7))))) (RN (RN (RN (RL (25,9)) (RL (45,13))) (RN (RL (23,22)) (RL (25,1)))) (RN (RN (RL (54,38)) (RL (41,37))) (RN (RL (46,42)) (RL (45,33))))))) (RN (RN (RN (RN (RN (RN (RL (14,10)) (RL (14,38))) (RL (30,26))) (RN (RL (47,39)) (RL (41,35)))) (RN (RN (RL (19,17)) (RL (51,49))) (RN (RL (14,13)) (RL (46,38))))) (RN (RN (RN (RL (15,7)) (RL (43,11))) (RN (RL (15,13)) (RL (14,2)))) (RN (RN (RL (25,17)) (RL (27,11))) (RN (RL (46,44)) (RL (43,33)))))) (RN (RN (RN (RN (RL (41,9)) (RL (29,28))) (RN (RL (41,13)) (RL (30,28)))) (RN (RN (RL (21,17)) (RL (45,44))) (RN (RL (41,33)) (RL (53,52))))) (RN (RN (RN (RL (41,40)) (RL (21,13))) (RN (RL (54,52)) (RL (14,4)))) (RN (RN (RL (23,7)) (RL (51,50))) (RN (RL (53,37)) (RL (21,39)))))))),RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D4 : BTree StP := BL []
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := levelEmpty
noncomputable def s14_G5x0:=[([w0,w2,w135,w1,w4,w51],0xa05ee4ea2c4ea05ee4ea3894ea35e94ea35e94ea15e84ea15e84ea15e84ea15e84ea245ea4eaf4e45ea06e85ea5c94ead5e84e),([w0,w2,w3,w75,w4,w36],0xa2c4ea0cd4ea1cd4ea3b5e94eaa6e65ea1c55ea15e84ea15e84ea15e84ea15e84ea2c4eaa6e65ea5c85eac5e94ead5e84e),([w0,w7,w189,w1,w4,w5],0xac4ea5eac4ea5ea05ee4eac4ea5ea81a36ac4ea5ea75ee4eaf5e84eaf5e84eaf4ea4eaf4ea4ea45ea4ea45ea4ea84ea4e16e),([w120,w0,w2,w1,w4,w36],0xa2c4ea95ed4ea55ed4ea15e84ea15e84ea15e84ea2c4eaa6e65ea85ed4ead5e84ea3894ea994ea1c94ea15e84ea5c94e),([w0,w2,w3,w49,w4,w36],0xa5c4ea0cd4ea1cd4ea35e94ea35e94ea35e94ea1a5e84eaf5e84ea1c55ea35e94ea5c4ea76e65ea5c85eac5e94ead5e84e),([w33,w0,w7,w50,w4,w5],0xac4ea5ea67e35ea05ee4ea984ea484ea4126eaf4ea4eaf4ea4ea25ea4ea84ea4e16eac4ea5ea05ee4ea16a484ea25ea4e),([w69,w2,w3,w1,w4,w51],0xab4ee5ea2e5ea05ee4ea3e5ea35e94ea35e94ea1e5ea15e84ea15e84ea15e84ea2e5ea9f4ea1c45ea5c45ea5c45e),([w115,w0,w3,w1,w4,w36],0xa2c4ea95ed4ea55ed4ea35e94ea35e94ea35e94ea2c4eaa6e65ea85ed4eac5e94ea1684ea984ea1c84ea15e84ea5c84e),([w69,w2,w3,w1,w4,w36],0xa2e5eab4ee5ea55ed4ea3e5ea35e94ea35e94ea1e5ea15e84ea15e84ea15e84ea2e5ea9f4ea1cf4ea5cf4ea5cf4e),([w34,w0,w7,w46,w4,w5],0xac4ea5ea97e15ea97e15ea984ea484ea43f5eaf4ea4eaf4ea4ea25ea4ea84ea4e16eac4ea5ea76ee4ea38a484ea25ea4e),([w0,w7,w179,w1,w4,w5],0xac4ea5eac4ea5ea75ee4eac4ea5ea36a81ac4ea5ea75ee4eaf5e84eaf5e84eaf4ea4eaf4ea4ea45ea4ea45ea4ea84ea4e16e),([w0,w127,w3,w1,w4,w51],0xa05ee4ea2c4ea05ee4ea35e94ea35e94ea35e94ea1684ea15e84ea1c84ea15e84ea245ea4eaf4e45ea06e85eac5e94ea5c84e)]
noncomputable def s14_D5:=(BL s14_G5x0)
set_option maxHeartbeats 0 in theorem s14_C5x0 : K true s14_T s14_t 4 s14_D4 s14_G5x0 = true := rfl
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := (LL s14_B s14_W s14_I4 s14_C5x0)
noncomputable def s14_G6x0:=[([w0,w2,w3,w1,w380,w4,w5],0xac4eb4ea4c0ca05ee4ea95ed4ea05ee4ea3a3b5e94ea386ea81a3d4eab4ea5e84ea15e84ea16a15e84ea384eaf4ea4eaf4ea4ea25ea4ea45ea4ea3a4ea284e),([w0,w2,w179,w3,w1,w4,w5],0xac4eb4eac4eb4ea75ee4eab4eb5e94ea75ee4ead7e55e94ea4c0ca2c6a87a87ab4ea5e84ea75ee4eaf5e84ea094e84ea2c6af4ea4eaf4ea4ea45ea4ea25ea4ea45ea4ea84ea4e16e),([w23,w122,w2,w3,w1,w4,w5],0xac4eb4eac4eb4ea05ee4ea2b5e94ea275ea285eab4ea5e84ea15e84ea15e84ea284ea1c5ca4f4ea3c45ea73ca284eaa7eb4ea4ea05ee4ea2a3a4eae5ea4ea383c),([w116,w0,w2,w3,w1,w4,w36],0xa2c4ea95ed4ea55ed4ea3c4eaa6e65ea55ed4ea15e84ea15e84ea15e84ea15e84ea2c4eaa6e65ea85ed4ea37ef4ead5e84ea5c0ca95ca55ed4ea94ea15e84ea95c),([w90,w12,w2,w3,w1,w4,w5],0xac4eb4eac4eb4ea85e55eab4eb5e94ea35e94ea35e94ea5a5e84ea565ea585ea594ea77e25ea5a85e55eae5e25ea125ea95ca2cf4ea53cd4ea594ea43ca125e)]
noncomputable def s14_G6x1:=[([w0,w306,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4eab4eb5e94ea35e94ea35e94ea1a5e84ea105ea1d4ea194ea4c0ca1a55ed4ea36a2c1af4ea4eaf4ea4ea45ea4ea25ea4ea184e16ea25ea4e),([w266,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4eab4eb5e94ea35e94ea35e94ea1a5e84ea105ea1d4ea194eaf4ea4eaf4ea4ea45ea4ea25ea4ea184e16ea4c0ca1a55ed4ea36a2c1a25ea4e),([w0,w7,w2,w3,w1,w4,w36],0xa2c4ea95ed4ea55ed4ea38aa6e65ea55ed4ea16a76e65ea55ed4ea9d15ea1c4eaa6e65ea55ed4ea94ea84ea2c4eaa6e65ea85ed4ea37ef4ea27ef4ea05cf4e),([w9,w0,w2,w3,w1,w4,w85],0xa5cb4ea95ed4eaf6e05ed4ea2b5e94ea35e94ea35e94ea16af5e84eaf5e84ea35e94ea45ea4eaf4ea4ea45ea4eac5e94ea84ea4e16ea1d6ea65e05ea85ed4eac5e94ead5ea25e),([w0,w2,w129,w3,w1,w4,w5],0xac4eb4ea95ed4ea75ee4eac4eb4ea75ee4ea55ed4ea4c0ca2c6a55ed4ea83ca5a5e84ea575ea5d4ea594ea2c6af4e25eaf4e25ea45e25ea594ea83cad5e84e),([w0,w2,w181,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4ea2b5e35ea275ea2d4ea4c0ca2c3ca06ed4ea86a5a5e15ea575ea5d4ead3e5a86af4ee5eaf4ee5eaf4ee5eaf4ee5ea2c3caf4ee5e),([w0,w2,w3,w1,w381,w4,w5],0xac4eb4ea4c0ca1a95ed4ea55ed4ea55ed4ea3b5e94ea35e94ea32ca3d4ea1a5e84ea15e84ea2c1a1d4ea384eaf4ea4eaf4ea4eae5ea4ea45ea4ea3a4ea284e),([w0,w2,w3,w1,w382,w4,w5],0xac4eb4ea4c0ca2c1ac4eb4ea75ee4ead4eab4eb5e94ea35e94ea32ca35e94eab4ea5e84ea15e84ea2c1a15e84ea15e84eaf4ea4eaf4ea4eae5ea4ea45ea4ea25ea4ea84ea4e16e)]
noncomputable def s14_G6x2:=[([w237,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea05ee4eab4eb5e94ea35e94ea35e94eab4ea5e84ea05ee4eaf5e84ea35e94eaf4ea4eaf4ea4ea45ea4eac5e94ea84ea4e16ea4c0ca65ea55ea38a3c6a3c6),([w0,w2,w3,w1,w394,w4,w5],0xac4eb4ea4c0cae4ea95ed4eac7e05ed4ea32cab4eb5e94ea65e05ea38a67ed4e94eab4ea5e84ea15e84ea16a15e84ea15e84eaf4e25eaf4e25ea3c25ea4ea45e25eac5e94ead5e84e),([w0,w2,w3,w1,w75,w4,w5],0xac4eb4ea4c0ca05ee4eac4eb4ea05ee4ea3a3b5e94ea365ea38a26e94eab4ea5e84ea15e84ea16a15e84ea384eaf4e25eaf4e25ea3c25ea4ea45e25eac5e94ea284e),([w62,w79,w0,w2,w3,w1,w5],0xa95ed4eab4eb5e94ea35e94eab4ea5e84ea15e84ea15e84eaf4ea4ea45ea4ea25ea4ea84ea4e16ea6c1ca7e4ea35e94ea15e84eae5ea4eac4eb4ea55ea35e94ea15e84ea45ea4ea7e4e),([w0,w7,w2,w1,w139,w4,w5],0xac4eb5ea07e35ea3a95ed4ea55ed4ea835eab5ea5e15ea76e75ea16a55ed4ea994ea494ea496ea494ea84eaf4ea4eaf4ea4ea25ea4ea45ea4ea25ea4ea3e5e),([w0,w2,w3,w193,w1,w4,w5],0xac4eb4ea95ed4ea05ee4ea4c0ca82ca55ed4ea2b5e94ea275ea2d4ea82cac4eb4ea05ee4ea55ed4ea3c6a284eaf4ea4eaf4ea4ea45ea4ea3c6ac5e94ea284e),([w0,w2,w3,w1,w203,w4,w5],0xac4eb4ea4c0ca2c05ee4ea95ed4eaf6e05ed4ea32cac4eb4ea75e05ea83ca06ed4eab4ea5e84ea15e84ea16a15e84ea15e84eaf4e25eaf4e25ea83ca45e25eab6e25ead5e84e),([w115,w12,w0,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4ea2b5e94ea35e94ea2d4ea2c4ea265ea285ea594ea063eb4ea2a55ed4ea35e94eaa4ea95ca2c84ea484ea284ea3c84ea1684e),([w69,w12,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4ea2b5e94ea35e94ea2d4ea5a5e84ea15e84ea5d4ea284ea0b4ee5ea2a55ed4ea3e5ea1e5ea95ca2cf4ea2d4ea594ea23c16ea1e5e),([w33,w0,w2,w3,w50,w4,w5],0xa4b4ea1c55ea05ee4ea994ea494ea4a984ea484ea16a094e84ea9a4ea4f4ea25ea4ea25ea4ea84ea4e16eac4eb4ea05ee4ea16a346ea4a25ea4e)]
noncomputable def s14_G6x3:=[([w0,w7,w2,w3,w1,w4,w217],0xa1c4ea95ed4ea55ed4ea38aa6e75ea55ed4ea16a76e75ea55ed4ea34e35ea4c0cc4eaa6e75ea55ed4ea94ea84eae5ea4eaf4ea4ea45ea4ea25ea4ea25ea4eae5ea4e),([w23,w34,w0,w2,w3,w4,w51],0xa4b4ea1c94ea994ea1c84ea984ea15e84ea27a9f4eac5e94ead5e84ea2c4ea75ee4ea1caf5e84ea5c85ea55ea05ee4ea68e06e94ea15e84ea1ca5c85e),([w272,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4eab4eb5e94ea35e94ea35e94ea1a5e84ea15e84ea1d4ea194eaf4ea4eaf4ea4ea45ea4ea25ea4ea184e16eac4eb4ea1a55ed4ea35e94ea2c1a2ce5ea4e),([w280,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea05ee4ea2b5e94ea275ea2d4eac4eb4ea05ee4ea55ed4ea284eaf4ea4eaf4ea4ea45ea4eac5e94ea284ea4c0ca05ee4ea87a87a3c6a3c6),([w0,w301,w2,w3,w1,w4,w5],0xac4eb4eac4eb4ea36e55eab4eb5e94ea35e94ea35e94ea5a5e84ea15e84ea15e84ea594ea4c0ca2c3ca76a38a76af4e25eaf4e25eaf4e25ea594ead5e84ea2c3c)]
noncomputable def s14_G6x4:=[([w0,w2,w3,w75,w4,w5],0xa65ec4ee4eb4ea4c0cc4eb4ea2c05ee4ed4ea366e94ea396e94ea326e94ea56ec4eb4e84ea05ee4e15e84ea1615e84ea80e3a2f4e25ea2f4e25ea245e25ea3c5e94ea245e25e),([w232,w0,w2,w3,w1,w4,w5],0xac4eb4eac4eb4ea05ee4ea2b5e94ea265ea285eab4ea5e84ea15e84ea15e84ea284eaf4ea4eaf4ea4ea45ea4eac5e94ea284ea4c0ca82ca2a82ca16a25e),([w12,w0,w2,w3,w1,w50,w5],0xa95ca4b4ea2a994ea4a494ea984ea15e84ea484ea284ea2c4ea3c65ea4f4eac5e94ea284ea9e4ea05ee4ea4e4ea386ea15e84ea4),([w169,w0,w2,w3,w1,w4,w5],0xac4eb4eac4eb4ea05ee4ea2b5e94ea265ea285eab4ea5e84ea15e84ea15e84ea284ea2c4ea265ea285eac5e94ea284ea4c0ca05ee4ea33ca38a16aa4e),([w112,w0,w2,w3,w1,w4,w51],0xa05ee4ea2c4ea05ee4ea3b5e94ea75ee4ea06e85ea15e84ea15e84ea15e84ea15e84ea245e25eaf4e45ea06e85eac5e94ead5e84ea42ea75ee4ea95ea35ea090e84eaa7e),([w0,w303,w2,w3,w1,w4,w5],0xac4eb4eac4eb4ea06e55ea2b5e94ea35e94ea35e94eab4ea5e84ea15e84ea15e84ea284ea4c0ca2c3ca87a87a16af4ea4eaf4ea4eaf4ea4eac5e94ea284ea2c3c),([w34,w0,w2,w3,w46,w4,w5],0xa4b4ea1c55ea706ea994ea494ea38a984ea484ea4a094e84ea9a4ea4f4ea25ea4ea25ea4ea84ea4e16eac4eb4ea76ee4ea38a4a146ea25ea4e)]
noncomputable def s14_G6x5:=[([w254,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4ea3b5e94ea35e94ea3d4eab4ea5e84ea15e84ea15e84ea384eaf4e25eaf4e25ea45e25eac5e94ea284ea4c0ca3a55ed4ea32ca16a48),([w88,w0,w7,w3,w1,w4,w5],0xac4ea5ea95ed4ea55ed4eab5e35ea5ea75e05ea55ed4ea1c4ea175ea1d4ea94eaf4ea4eaf4ea4ea45ea4ea45ea4ea184e16eac4ea5ea1a55ed4ea38af5e84eaf4ea4e),([w0,w2,w182,w3,w1,w4,w5],0xac4eb4ea95ed4ea05ee4eac4eb4ea75ee4ea55ed4ea4c0ca75ee4ea36a83ca5c4ea15ed5ea5d4ea594ea16af4e25eaf4e25ea45e25ea594ea83cad5e25e16e),([w0,w7,w2,w3,w1,w4,w85],0xac4eb4ea95ed4eaf6e05ed4ea38a75e05ea06ed4ea16a76e05ea36ed4eac0e35ea1c4ea75e05ea06ed4ea94ea84ea45ea4eaf4ea4ea45ea4ea25ea4ea25ea4eae5ea4e),([w0,w310,w2,w3,w1,w4,w5],0xa65ee4ea95ed4ea05ee4ea07e94ea35e94ea35e94ea17e84ea15e84ea15e84ea15e84ea4c0ca05ee4ea4c1a86a86af4ea4eaf4ea4ea45ea4ea25ea4ea84ea4e16eae5ea4e),([w265,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4eab4eb5e94ea35e94ea35e94ea1a5e84ea15e84ea1d4ea194eaf4ea4eaf4ea4ea45ea4ea594ea184e16ea4c0ca1a55ed4ea38a2c1a46)]
noncomputable def s14_G6x6:=[([w12,w0,w2,w3,w49,w4,w5],0xac4eb4ea95ca2cd4eab4eb5e94ea35e94ea2d4ea5a5e84ea565ea54a594ea5c4ea565ea3c85ea594ead5e84ea074eb4ea5a4d4ea35e94eab0e1aa4e),([w258,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4ea2b5e94ea35e94ea2d4ea5a5e84ea15e84ea5d4ea284eaf4ee5eaf4ee5eaf4ee5ea594ea284ea4c0ca2a55ed4ea86a86aa4e),([w293,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4eab4eb5e94ea35e94ea35e94ea5a5e84ea505ea5d4ea594eaf4e25eaf4e25eaf4e25ea594ead5e84ea4c0ca5a76a38a76aa4e),([w273,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4ea2b5e94ea35e94ea2d4ea5a5e84ea15e84ea5d4ea284ea2c4ea265ea45ea4ea25ea4ea284ea4c0ca2c1a55ed4ea32ca2c1ae5e),([w0,w7,w3,w1,w105,w4,w5],0xac4ea5ea17e15ea1a95ed4ea55ed4ea615eab5e35ea5ea75e05ea38a55ed4ea984ea484ea41f5ea484ea94eaf4ea4eaf4ea4ea25ea4ea45ea4ea25ea4ea184e16e),([w238,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4eab4eb5e94ea35e94ea35e94ea5a5e84ea505ea5d4ea594ea5c4ea565ea45ea4ea594ead5e84ea4c0ca2c1a55ed4ea38a2c1a25e),([w0,w2,w3,w1,w390,w4,w5],0xac4eb4ea4c0ca1a95ed4ea55ed4ea55ed4eab4eb5e94ea35e94ea38a35e94ea1a5e84ea105ea2c1a1d4ea194eaf4ea4eaf4ea4ea2c25ea4ea45ea4eac5e94ea184e16e),([w0,w2,w3,w1,w391,w4,w5],0xac4eb4ea4c0ca2c1ac4eb4ea05ee4ead4eab4eb5e94ea35e94ea38a35e94eab4ea5e84ea05ee4ea2c1af5e84ea35e94eaf4ea4eaf4ea4ea2c25ea4ea45ea4eac5e94ea84ea4e16e),([w118,w0,w7,w2,w1,w4,w5],0xac4eb5ea95ed4ea55ed4eab5ea5e15ea86e75ea55ed4ea3c4ea375ea3d4ea84eaf4e25eaf4e25ea45e25ea45e25eac5e94eac4eb5ea3a55ed4ea16a96e94ea28),([w120,w12,w0,w2,w1,w4,w5],0xac4eb4ea95ed4ea55ed4ea5a5e84ea15e84ea5d4ea2c4ea265ea285ea284ea013eb4ea2a55ed4ea15e84eaa4ea95ca2c94ea494ea284ea3c94ea3894e),([w288,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea05ee4eac4eb4ea75ee4ea55ed4ea5a5e84ea505ea5d4ea594eaf4e25eaf4e25ea45e25ea594ead5e84ea4c0ca05ee4ea76a83ca76a83c),([w235,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea75ee4eab4eb5e94ea35e94ea35e94eab4ea5e84ea15e84ea15e84ea15e84eaf4ea4eaf4ea4ea45ea4ea25ea4ea84ea4e16ea4c0ca05ea55ea86a86ae5ea4e)]
noncomputable def s14_G6x7:=[([w55,w0,w2,w3,w1,w4,w36],0xa5c4ea95ed4ea55ed4ea35e94ea35e94ea35e94ea1a5e84eaf5e84ea55ed4ea35e94ea5c4ea76e65ea85ed4eac5e94ead5e84ea23eaa6ea01cd4ea09d94ea15ea77e),([w87,w0,w2,w3,w1,w4,w36],0xa5c4ea95ed4ea55ed4ea35e94ea35e94ea35e94ea1c4ea76e65ea55ed4ea35e94ea5c4ea76e65ea85ed4eac5e94ea27ef4ea5c0ca95ca55ed4ea35e94ea84ea95c),([w0,w2,w3,w189,w1,w4,w5],0xac4eb4eac4eb4ea05ee4ea4c0ca82ca76ab4eb5e94ea75ee4ea46e55ea82cab4ea5e84ea05ee4eaf5e84ea76a094e84eaf4ea4eaf4ea4ea45ea4ea45ea4ea25ea4ea84ea4e16e),([w0,w2,w3,w1,w389,w4,w5],0xac4eb4ea4c0ca05ee4eac4eb4ea05ee4ead4eab4eb5e94ea75ee4ea81a67e85e94eab4ea5e84ea15e84ea16a15e84ea15e84eaf4ea4eaf4ea4ea25ea4ea45ea4ea25ea4ea84ea4e16e),([w12,w0,w14,w2,w3,w1,w36],0xa4b4ea994ea994ea984ea984ea35e94ea5c4ea46ed4ea96e94ea9a52ca9f4eac5e94ead5e84ea5c65eae4ea55ed4ea35e94ea78e76e84ea5c65ea9)]
noncomputable def s14_G6x8:=[([w33,w0,w7,w11,w1,w4,w5],0xac4ea5eac4ea5ea05ee4eac4ea5ea75ea055e35ea984ea484ea484ea16af4ea4eaf4ea4ea45ea4ea25ea4ea84ea4e16eac4ea5ea05ee4ead4ea031a38a25ea4e),([w34,w0,w7,w14,w1,w4,w5],0xac4ea5eac4ea5ea97e55eac4ea5ea05ea055e15ea984ea484ea484ea38af4ea4eaf4ea4ea45ea4ea25ea4ea84ea4e16eac4ea5ea76ee4ead4ea031a16a25ea4e),([w267,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea05ee4eab4eb5e35ea75ee4ea06ed4eab4ea5e15ea05ee4ea36ed4eae1e35eaf4ea4eaf4ea4ea45ea4ea25ea4ea25ea4ea4c0ca05ee4ea4c7a86a86a45ea4e),([w0,w7,w2,w1,w40,w4,w5],0xac4eb5eac4eb5ea05ee4ea95ed4ea05ee4ea3ab5ea5e15ea05ee4ea16a67ed4ea3c4ea375ea26e94ea3d4ea84eaf4e25eaf4e25ea28a45e25ea45e25eac5e94e),([w78,w0,w2,w3,w1,w140,w5],0xac4eb4ea4b4ea4e4eab4eb5e94ea65ee4ea494eab4ea5e84ea65ee4ea484ea15e84eaf4e45ea4a445eac5e94ead5e84eaa6e05ea2caf6ea35e94ea15e84ea4),([w255,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4ea3b5e94ea386ea3d4eab4ea5e84ea15e84ea15e84ea384eaf4ea4eaf4ea4ea45ea4ea3a4ea284ea4c0ca3a55ed4ea2c1a16a25ea4e),([w0,w2,w3,w1,w202,w4,w5],0xac4eb4ea4c0ca2c65ee4ea95ed4eaf6e05ed4ea2c1ab4eb5e94ea35e94ea38a35e94eac4eb4eaf5e84ea3c6af5e84ea35e94eaf4ea4eaf4ea4ea3c6a45ea4eac5e94ea84ea4e16e),([w122,w12,w2,w3,w1,w4,w5],0xac4eb4eac4eb4ea85e55ea2b5e94ea265ea285eab4ea5e84ea15e84ea15e84ea284eaa7eb4ea4ea2a85e55ea3a4eae5ea4ea95ca2cf4ea23cd4ea43ca284ea3a4e)]
noncomputable def s14_G6x9:=[([w0,w2,w3,w191,w1,w4,w5],0xac4eb4ea95ed4ea05ee4ea4c0ca05ee4ea81a2c4ea35ec5ea2d4ea38ac4eb4ea05ee4ea55ed4ea3c6a284eaf4ea4eaf4ea4ea45ea4ea3c6a45ea4ea284e),([w0,w312,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea05ee4ea2b5e35ea275ea2d4ea5a5e15ea505ea5d4ea04e5a4c0ca05ee4ea73ca86a86af4ee5eaf4ee5ea45ee5ea45ee5ea45ee5ea73c),([w23,w33,w0,w2,w3,w4,w51],0xa4b4ea1c94ea994ea1c84ea984ea35e94ea57a9f4eac5e94ead5e84ea5c4ea05ee4ea26e94ea1ca5c85ea55ea05ee4ea35e94ea58e36e84ea1ca5c85e),([w147,w0,w7,w2,w3,w1,w4],0xa05ee4ea75ee4ea06ed4ea05ee4ea36ed4ea14e35ea75ee4ea06ed4ea94ea84eaf4ea4ea45ea4ea25ea4ea25ea4eae5ea4ea05ee4ea95ed4ea38a16a4c0cc4eae5ea4e),([w0,w2,w180,w3,w1,w4,w5],0xac4eb4ea95ed4ea05ee4ea2b5ec5ea35ec5ea2d4ea4c0ca05ee4ea13ca86a5a5ed5ea15ed5ea5d4ea2d5ea86a2c4ea265ea285ea25ea4eae5ea4ea225e16e)]
noncomputable def s14_G6x10:=[([w0,w2,w134,w3,w1,w4,w51],0xa05ee4ea2c4ea05ee4ea3c4ea75ee4ea06e85ea5c0ca65ee4ea1c5ca94ea15e84ea15e84ea15e84ea15e84ea15e84ea245e25eaf4e45ea06e85eab6e45ea1c5cad5e84e),([w33,w34,w0,w7,w1,w4,w5],0xac4ea5eac4ea5ea05ee4ea1c84ea484ea784eaf4ea4eaf4ea4ea45ea4ea84ea4e16eac4ea5ea75ee4ea67ea16a25ea4eac4ea5ea05ee4ea97ea38a25ea4ea16),([w8,w0,w2,w3,w1,w4,w85],0xa5cb4ea95ed4eaf6e05ed4ea38a75e05ea06ed4ea5a5e84ea15e84ea15e84ea15e84ea45e25eaf4e25ea45e25ea87e94e25ead5e84ea3e6ea75e05ea85ed4eac5ead5e84eaa4e),([w12,w0,w2,w11,w3,w1,w36],0xa4b4ea994ea994ea2c4ea46ed4ea9a984ea984ea15e84eaf5e84ea22ca9f4eac5e94ea5c65ead5e84eae4ea55ed4ea88ea6e94ea5c65ea15e84ea9),([w12,w0,w2,w3,w1,w46,w5],0xa95ca4b4ea5a994ea35e94ea494ea984ea4a484ea594ea5c4ea3c65ea4f4ea594ead5e84ea9e4ea65e05ee4ea4e4ea35e94ea157ea4)]
noncomputable def s14_G6x11:=[([w0,w2,w3,w1,w39,w4,w5],0xac4eb4eac4eb4ea05ee4ea95ed4ea05ee4ea1ab4eb5e94ea35e94ea35e94ea35e94ea1a5e84ea15e84ea16a1d4ea194eaf4ea4eaf4ea4ea3ce5ea4ea45ea4ea25ea4ea184e16e),([w0,w2,w3,w1,w392,w4,w5],0xac4eb4ea4c0cae4ea95ed4eaf6e65ed4ea2c1ab4eb5e94ea35e94ea38a35e94eab4ea5e84eaf5e84ea16af5e84ea35e94eaf4ea4eaf4ea4ea3c25ea4ea45ea4eac5e94ea84ea4e16e),([w0,w2,w3,w1,w49,w4,w5],0xac4eb4ea4c0ca65ee4eac4eb4ea65ee4ea1ab4eb5e94ea35e94ea38a35e94ea1a5e84ea165ea16af5e84ea194eaf4ea4eaf4ea4ea3c25ea4ea45ea4eac5e94ea184e16e),([w0,w7,w2,w3,w1,w4,w51],0xa05ee4ea295ed4ea05ee4ea38a75ee4ea06e95ea16a05ee4ea36e95eacd15ea1c4ea75ee4ea06e95ea94ea84ea245ea4eaf4e45ea85e95eab6e45eac6e45ea05c45e),([w0,w2,w321,w3,w1,w4,w5],0xac4eb4eac4eb4ea05ee4eab4eb5e94ea35e94ea35e94ea4c0ca2c6a73ca38a5a5e84ea15e84ea15e84ea594ea2c6af4e25eaf4e25ea45e25ea594ea73cad5e84e),([w0,w2,w3,w1,w384,w4,w5],0xac4eb4ea4c0ca75ee4eac4eb4ea05ee4ea1ab4eb5e94ea35e94ea36a35e94ea1a5e84ea105ea16a185ea194eaf4ea4eaf4ea4ea25ea4ea45ea4ea25ea4ea184e16e),([w0,w2,w3,w1,w383,w4,w5],0xac4eb4ea4c0ca2c05ee4ea95ed4ea65ee4ea1ab4eb5e94ea35e94ea38a35e94ea1a5e84ea15e84ea16a1d4ea194eaf4ea4eaf4ea4ea46a45ea4ea594ea184e16e),([w236,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea75ee4eab4eb5e94ea75ee4ea67ed4e94eab4ea5e84ea15e84ea15e84ea15e84eaf4e25eaf4e25ea45e25eac5e94ead5e84ea4c0ca05ea55ea83ca16a83c),([w0,w7,w3,w1,w46,w4,w5],0xac4ea5ea17e15ea615eac4ea5eac7e46ee4ea1ab5e35ea5ea86ee4ea38a046e35ea984ea484ea41f5ea484ea94eaf4ea4eaf4ea4ea25ea4ea45ea4ea25ea4ea184e16e)]
noncomputable def s14_G6x12:=[([w281,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4ea3b5e94ea365ea3d4eab4ea5e84ea15e84ea15e84ea384eaf4ea4eaf4ea4ea45ea4ea3a4ea84ea4e16ea4c0ca3a55ed4ea2c1a16a25ea4e),([w23,w69,w2,w3,w1,w4,w5],0xac4eb4eac4eb4ea05ee4ea2b5e94ea35e94ea35e94ea5a5e84ea15e84ea15e84ea284ea1c5ca4f4ea745ea594ea23c16ea0b4ee5ea05ee4ea2a3e5ea1e5ea1e5e),([w0,w2,w135,w1,w4,w5],0xa65ec4ee4eb4ea06e55ec4eb4ea85e55e05ee4ea34c0ca32c94ea3894ea156e84ea115e84ea115e84ea316ac4eb4ef4ea4ea65ee4ef4ea4ea85e55e45ea4ea3894ea1d5e84e),([w147,w0,w2,w3,w1,w53,w4],0xa05ee4ea05ee4ea06ea35e94ea35e94ea35e94ea15e84ea15e84ea15e84ea15e84eaf4ea4eae5ea4ea45ea4ea25ea4ea84ea4e16ea05ee4ea4ca95ed4ea35e94ea15e84eae5ea4e),([w23,w0,w2,w135,w1,w4,w5],0xac4eb4eac4eb4ea05ee4ea25cb5ea494ea794ea5a5e84ea15e84ea15e84ea284eaf4e45eaf4e45ea285ea3c94ea284ea071eb4ea05ee4ea2a3894ea15e84eaa4e),([w115,w0,w3,w1,w4,w5],0xa65ec4ee4eb4eac4e95eb4ed4ea55e05ee4ed4ea366e94ea335e94ea335e94ea2f4ea4ea2f4ea4ea245ea4ea23a4ea4c0c1a2c184ea7184ea316a1684e)]
noncomputable def s14_G6x13:=[([w120,w0,w2,w1,w4,w5],0xa65ec4ee4eb4eac4e95eb4ed4ea55e05ee4ed4ea156e84ea115e84ea115e84eac4eb4ef4ea4ea65ee4ef4ea4ea85e45ed4ea4ea1d5e84ea34c0ca32c94ea3794ea316a3894e),([w0,w2,w3,w49,w4,w5],0xa65ec4ee4eb4ea4c0cc4eb4ea2c65ee4ed4ea66ec4eb4e94ea65ee4e35e94ea3835e94ea156e84ea1f5e84ea1f5e84eab0e1ac4eb4ef4ea4ea65ee4ef4ea4ea3c85e45ea4ea45ec5e94ea4ea1d5e84e),([w0,w127,w3,w1,w4,w5],0xa65ec4ee4eb4ea06e55ec4eb4ea85e55e05ee4ea366e94ea335e94ea335e94ea4c0c1a2c184ea1684ea316a2f4ea4ea2f4ea4ea245ea4ea23a4ea1684e),([w0,w2,w3,w1,w409,w53,w4],0xa05ee4eac4eb4ea0ca05ee4ea55ea95ed4ea35e94ea35e94ea3b5e94ea35e94ea15e84ea15e84ea1a5e84ea15e84ea15e84eaf4ea4eae5ea4eaf4ea4ea45ea4ea25ea4ea84ea4e16e)]
noncomputable def s14_G6x14:=[([w234,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea05ee4ea2b5e94ea35e94ea2d4ea5a5e84ea15e84ea5d4ea284eaf4ee5eaf4ee5ea45ee5ea594ea284ea4c0ca05ee4ea2a86a86aa4e),([w233,w0,w2,w3,w1,w4,w5],0xac4eb4eac4eb4ea65ee4eab4eb5e94ea35e94ea35e94ea5a5e84ea565ea585ea594eaf4e25eaf4e25ea45e25ea594ead5e84ea4c0ca2c6a5a38a2c6aa4e),([w167,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea05ee4ea2b5e94ea35e94ea2d4ea5a5e84ea15e84ea5d4ea284ea2c4ea265ea285ea25ea4ea284ea4c0ca05ee4ea13ca38a16ae5e),([w0,w2,w3,w1,w205,w4,w5],0xac4eb4ea4c0ca2c05ee4ea95ed4eaf6e05ed4ea2c1ab4eb5e35ea75e05ea86a06ed4eab4ea5e15ea76e05ea86a36ed4ea96e35eaf4ea4eaf4ea4eae5ea4ea45ea4ea25ea4ea25ea4e),([w168,w0,w2,w3,w1,w4,w5],0xac4eb4eac4eb4ea65ee4eab4eb5e94ea35e94ea35e94ea5a5e84ea565ea585ea594ea5c4ea565ea585ea594ead5e84ea4c0ca65ee4ea13ca38a16a25e),([w0,w2,w3,w1,w378,w4,w5],0xac4eb4ea4c0ca2c75ee4ea95ed4ea05ee4ea1ab4eb5e94ea35e94ea36a35e94ea1a5e84ea105ea16a1d4ea194eaf4ea4eaf4ea4ea25ea4ea45ea4ea25ea4ea184e16e),([w23,w0,w127,w3,w1,w4,w5],0xac4eb4eac4eb4ea05ee4ea2b5e94ea35e94ea35e94ea1c5ca484ea784ea284eaf4e45eaf4e45ea285ea594ea3c84ea051eb4ea05ee4ea2a35e94ea1684eaa4e),([w0,w2,w3,w1,w408,w4,w5],0xac4eb4ea4c0cae4ea95ed4eaf6e05ed4ea2c1ab4eb5e94ea35e94ea38a35e94eab4ea5e84ea15e84ea16a15e84ea15e84eaf4ea4eaf4ea4eae5ea4ea45ea4ea25ea4ea84ea4e16e),([w0,w2,w3,w1,w206,w4,w5],0xac4eb4ea4c0ca05ee4eac4eb4ea05ee4ea1a3b5e94ea35e94ea38a35e94ea1a5e84ea15e84ea16a15e84ea384eaf4ea4eaf4ea4eae5ea4ea45ea4ea3a4ea284e)]
noncomputable def s14_G6x15:=[([w63,w0,w2,w3,w1,w4,w36],0xa2c4ea95ed4ea55ed4ea3b5e94eaa6e65ea55ed4ea15e84ea15e84ea15e84ea15e84ea2c4eaa6e65ea85ed4eac5e94ead5e84ea93ea76ea01cd4ea35ea040e84eaa7e),([w0,w2,w3,w1,w386,w4,w5],0xac4eb4ea4c0ca05ee4ea95ed4ea05ee4ea3a3b5e94ea35e94ea38a3d4eab4ea5e84ea15e84ea16a15e84ea384eaf4e25eaf4e25ea48a45e25eac5e94ea284e)]
noncomputable def s14_G6x16:=[([w0,w7,w3,w1,w43,w4,w5],0xac4ea5eac4ea5ea65ee4ea95ed4ea05ee4ea1ab5e35ea5ea75ee4ea38a97ed4ea1c4ea175eaf5e84ea1d4ea94eaf4ea4eaf4ea4ea45ea4ea45ea4ea45ea4ea184e16e),([w12,w0,w2,w3,w75,w4,w5],0xac4eb4ea95ca2cd4ea2b5e94ea265ea42ab4ea5e84ea15e84ea5d4ea284ea2c4ea265ea3c85eac5e94ea284ea073eb4ea2a4d4ea80e3a15e84ea25e),([w79,w0,w2,w3,w1,w4,w217],0xa1c4ea95ed4ea55ed4ea35e94ea35e94ea35e94ea15e84ea15e84ea15e84ea15e84eae5ea4eaf4ea4ea45ea4ea25ea4ea84ea4e16ea4caa6ea55ed4ea35e94ea15e84eae5ea4e)]
noncomputable def s14_G6x17:=[([w0,w2,w3,w1,w387,w4,w5],0xac4eb4ea4c0ca3a95ed4ea55ed4ea55ed4ea3b5e94ea375ea32ca3d4eab4ea5e84ea15e84ea16a15e84ea384eaf4e25eaf4e25ea2c25ea4ea45e25eac5e94ea284e),([w0,w2,w3,w1,w388,w4,w5],0xac4eb4ea4c0ca32cac4eb4ea75ee4ead4eab4eb5e94ea75ee4ea32ca46e55eab4ea5e84ea15e84ea16a15e84ea15e84eaf4e25eaf4e25ea2c25ea4ea45e25eac5e94ead5e84e),([w0,w2,w3,w343,w1,w4,w5],0xac4eb4eac4eb4ea05ee4ea4c0ca82ca73ca2b5e94ea35e94ea35e94ea82cab4ea5e84ea15e84ea15e84ea16a284eaf4ea4eaf4ea4ea45ea4ea73cac5e94ea284e),([w0,w7,w2,w1,w50,w4,w5],0xac4eb5ea07e35ea835eac4eb5ea05ee4ea3ab5ea5e15ea05ee4ea16a046e15ea994ea494ea4126ea494ea84eaf4ea4eaf4ea4ea25ea4ea45ea4ea25ea4ea3e5e),([w23,w90,w2,w3,w1,w4,w5],0xac4eb4eac4eb4ea05ee4eab4eb5e94ea35e94ea35e94ea5a5e84ea505ea585ea594ea5cf4ea4f4ea3c45ea594ea73ca77e25ea05ee4ea5ae5e25ea125ea13c6),([w111,w0,w2,w3,w1,w4,w51],0xa05ee4ea5c4ea05ee4ea35e94ea35e94ea35e94ea1a5e84ea05ee4eaf5e84ea35e94ea545ea4eaf4e45ea36e85eac5e94ead5e84ead1ea05ee4ea95ea0cd94ea15ea77e),([w0,w126,w2,w3,w1,w4,w51],0xa05ee4ea5c4ea05ee4ea35e94ea35e94ea35e94ea1c4ea05ee4ea36e85ea35e94ea5c0ca65ee4ea1c5ca35e94ea84ea545ea4eaf4e45ea36e85eac5e94eac6e45ea1c5c),([w78,w0,w2,w3,w41,w4,w5],0xa4b4ea95ed4ea4d4eab4eb5e94ea494ea67ed4e94eab4ea5e84ea484eaf5e84ea15e84eaf4e45ea4f4ea4ac5e94ead5e84ea48e55eaf6ea2ca35e94ea15e84ea4),([w62,w12,w0,w2,w3,w41,w5],0xa9d4ea994ea67ed4e94ea984eaf5e84ea15e84eac4eb4ea4ac5e94ead5e84ea9e4ea7a35e94ea15e84ea4a4b4ea2cd4ea494ea484ea4f4ea4e4e),([w292,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4ea2b5e94ea275ea2d4eab4ea5e84ea15e84ea15e84ea284eaf4ea4eaf4ea4eaf4ea4eac5e94ea284ea4c0ca2a87a87a16a25e),([w239,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4ea2b5e94ea275ea2d4eab4ea5e84ea15e84ea15e84ea284ea2c4ea265ea45e25eac5e94ea284ea4c0ca32ca55ed4ea32ca16aa4e)]
noncomputable def s14_D6:=(BN (BN (BN (BN (BL s14_G6x0) (BL s14_G6x1)) (BN (BL s14_G6x2) (BL s14_G6x3))) (BN (BN (BL s14_G6x4) (BL s14_G6x5)) (BN (BL s14_G6x6) (BL s14_G6x7)))) (BN (BN (BN (BL s14_G6x8) (BL s14_G6x9)) (BN (BL s14_G6x10) (BL s14_G6x11))) (BN (BN (BL s14_G6x12) (BN (BL s14_G6x13) (BL s14_G6x14))) (BN (BL s14_G6x15) (BN (BL s14_G6x16) (BL s14_G6x17))))))
set_option maxHeartbeats 0 in theorem s14_C6x0 : K true s14_T s14_t 5 s14_D5 s14_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x1 : K true s14_T s14_t 5 s14_D5 s14_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x2 : K true s14_T s14_t 5 s14_D5 s14_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x3 : K true s14_T s14_t 5 s14_D5 s14_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x4 : K true s14_T s14_t 5 s14_D5 s14_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x5 : K true s14_T s14_t 5 s14_D5 s14_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x6 : K true s14_T s14_t 5 s14_D5 s14_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x7 : K true s14_T s14_t 5 s14_D5 s14_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x8 : K true s14_T s14_t 5 s14_D5 s14_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x9 : K true s14_T s14_t 5 s14_D5 s14_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x10 : K true s14_T s14_t 5 s14_D5 s14_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x11 : K true s14_T s14_t 5 s14_D5 s14_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x12 : K true s14_T s14_t 5 s14_D5 s14_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x13 : K true s14_T s14_t 5 s14_D5 s14_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x14 : K true s14_T s14_t 5 s14_D5 s14_G6x14 = true := rfl
theorem s14_C6x15 : K true s14_T s14_t 5 s14_D5 s14_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x16 : K true s14_T s14_t 5 s14_D5 s14_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x17 : K true s14_T s14_t 5 s14_D5 s14_G6x17 = true := rfl
theorem s14_I6 : LevelNT true s14_T 6 s14_D6 := (LN (LN (LN (LN (LL s14_B s14_W s14_I5 s14_C6x0) (LL s14_B s14_W s14_I5 s14_C6x1)) (LN (LL s14_B s14_W s14_I5 s14_C6x2) (LL s14_B s14_W s14_I5 s14_C6x3))) (LN (LN (LL s14_B s14_W s14_I5 s14_C6x4) (LL s14_B s14_W s14_I5 s14_C6x5)) (LN (LL s14_B s14_W s14_I5 s14_C6x6) (LL s14_B s14_W s14_I5 s14_C6x7)))) (LN (LN (LN (LL s14_B s14_W s14_I5 s14_C6x8) (LL s14_B s14_W s14_I5 s14_C6x9)) (LN (LL s14_B s14_W s14_I5 s14_C6x10) (LL s14_B s14_W s14_I5 s14_C6x11))) (LN (LN (LL s14_B s14_W s14_I5 s14_C6x12) (LN (LL s14_B s14_W s14_I5 s14_C6x13) (LL s14_B s14_W s14_I5 s14_C6x14))) (LN (LL s14_B s14_W s14_I5 s14_C6x15) (LN (LL s14_B s14_W s14_I5 s14_C6x16) (LL s14_B s14_W s14_I5 s14_C6x17))))))
noncomputable def s14_G7x0:=[([w12,w0,w2,w11,w3,w1,w5],0xa495eb4ed4ea92b5e94ea42d4e94ea925cc4ea04246ea2ca9c4eb4e84ea55e15ed4e84eaac2a52f5e65ea30e2c4ea4285ef4ea2c5e94ea23c65ea227ef4ea030ea6eb4ea455ee4ed4eaac2a23c65ea05ee4e15e84ea2c),([w62,w12,w0,w2,w3,w1,w5],0xa94b4ea9c4eb4ea406ed4ea9c4eb4ea436ed4ea35e15e94e84ea9c4eb4ea485ed4ea37ef4ec5e94ea27ef4ed5e84ea4d9a04e4ed4ea86ee4e35e94ea57ee4e15e84ea2ca94b4ea2ca4265e94ea5465e84ea43c65ea73c65ee4e),([w244,w0,w2,w3,w1,w4,w5],0xa94b4ea94b4ea405ee4ea9394ea4394ea4394ea9c4eb4ea405ee4ea455ed4eaa0e3a92a4ea42f4ea4245ea23a4ea225ea4ea34c0ca4375ea4346ea4a316f5ea23a4e),([w0,w2,w101,w3,w1,w4,w5],0xa90ce4ea1c0c55ea91ce4ea30c35ea9375ea1c395ea380ca9365ea384ca0ca0cd6eb4ea905ee4ea1c55e95ea31e3a31684ea20ca4ea92f4ea1c245ea23a4ea23b6ea225ea4e)]
noncomputable def s14_G7x1:=[([w8,w0,w16,w2,w3,w1,w4,w5],0xac4eb4eac4eb4ea05ee4eac4eb4ea75ee4ea26e94ea5c4ea505ea597e15ea594ea5d6ea557ead4ea38a84eaf4e25eaf4e25ea45e25ea594ea45e25eac6e25eae6eb4ea75ee4ea47e55ea5a16a037aa4e),([w78,w23,w0,w2,w3,w1,w4,w5],0xa4b4ea4b4ea65ee4ea994ea494ea494ea984ea484ea484ea15e84ea945ea4f4ea445eac5e94ead5e84ea4d9a04ad4ea35e94ea15e84ea4a1c5ca05eaa1ea35e94ea15e84ea4a2c),([w33,w0,w2,w3,w1,w105,w4,w5],0xa4b4eaec1ca1a4b4ea36e55ea76a994ea494ea35e94ea494ea984ea484ea76a484ea194ea9a4ea4f4ea25ea4ea445ea25ea4ea184e16ea1c4ea41a2cad4ea126ea4a125e),([w33,w34,w0,w2,w3,w1,w4,w5],0xa4b4ea7b4ea7e4ea1c94ea494ea794ea1c84ea484ea784ea094e84ea1ca4ea4f4ea745ea25ea4ea84ea4e16eac4eb4ea75ee4ea47ea7a16a25ea4eac4eb4ea05ee4ea06ea38a7a25ea4ea16),([w117,w0,w2,w3,w1,w4,w5],0xa465ee4ea706e55ea47e4ea8d3a43c5ea37c5ea56ec4eb4e84ea405ee4ea785e55ea8d3a2f4ea4ea42f4ea2745ea23a4ea225ea4ea34c0ca4375ea383ca7a31684ea23a4e),([w23,w0,w2,w11,w3,w1,w4,w5],0xa4b4ea4b4ea05ee4ea994ea494ea494ea1c5ca75ea246ea4a984ea484ea484ea284ea2f5ea945ea4f4ea42ac5e94eab6e45ea284ea33e9a05ee4ea2a38a03a15e84ea4),([w259,w0,w2,w3,w1,w4,w5],0xa1c4b4ea1c7b4ea47e4ea1c394ea4394ea3794ea1c1c4e15ea405ee4ea706e55ea31f5e94ea1c2a4ea42f4ea2745ea23a4ea225ea4ea34c0ca4375ea386a7a316f5ea23a4e),([w0,w2,w3,w1,w105,w4,w5],0xa94b4ea22e9a1a94b4ea455ed4ea455ed4ea9c4eb4ea475e05ea3835e94ea455ed4ea91c4e84ea4105e84ea4a41d4e84ea07d35e84ea95c4ea4ea5465ef4ea03c25ea4ea485ed4ea594e25ea4ea1d5e25e84e),([w149,w0,w2,w3,w1,w4,w5],0xa1c4b4ea1c7b4ea47e4ea1c3c4ea4375ea37d4ea1cc4eb4ea405ee4ea755ed4eafd3a1c2a4ea42f4ea2745ea23a4ea225ea4ea34c0ca4375ea382ca7a31684ea23a4e),([w0,w2,w3,w1,w4,w85],0xa0c2cb4ea4c0c2ca6c7d4ea380c94ea6c75e05ea706ed4ea0c1684ea6c76e05ea736ed4ea041ec0e35e15e84ea0c3cc4ea6c65e05ea785ed4ea041e60e94e25ea4ea0c0e60e84ea4e16e)]
noncomputable def s14_G7x2:=[([w112,w23,w0,w2,w3,w1,w4,w5],0xac4eb4eac4eb4ea05ee4ea2b5e94ea275ea285eab4ea5e84ea15e84ea15e84ea284eaf4e45eaf4e45ea285eac5e94ea284ea0dcb4ea05ee4ea2a9c3a15e84ea25ea1c5ca275eaeda35ea027ca0a8),([w33,w0,w2,w11,w3,w1,w4,w5],0xa4b4ea4b4ea05ee4ea994ea494ea494eac4eb4ea75ea0755ea4a984ea484ea484ea094e84ea16a9a4ea4f4ea445ea25ea4ea25ea4ea84ea4e16ea6c9a05ee4ead4ea38a031a4a25ea4e),([w9,w0,w2,w11,w3,w1,w4,w5],0xac4eb4ea95ed4ea05ee4ea2b5e94ea228e94ea2d4ea2c4ea75ea246ea35eac4eb4ea05ee4ea55ed4ea284ea16af4ea4eaf4ea4ea45ea4eac5e94ea45ea4ea284ead6eb4ea05ee4ea55ed4ea38a031a2a25e),([w23,w34,w0,w2,w3,w1,w4,w5],0xa4b4ea7b4ea7e4ea1c94ea494ea794ea1c84ea484ea784ea284ea1c45ea4f4ea27ac5e94ea284ea1c5ca275ea85ea7a2f5ea03c45eadc1ca05ee4ea2a38a15e84ea7a38)]
noncomputable def s14_G7x3:=[([w0,w2,w3,w1,w41,w4,w5],0xa94b4ea4c0cc4eb4ea2c3c65ee4ea94b4ea465ee4ea04d4ea9c4eb4ea465ee4ea3826e94ea80e455e94ea9c4eb4ea465ee4ea16f5e84ea4b0e55e84ea35e15e94e84ea9c4eb4ea465ee4ea4aa1e445eab6e45ec5e94eac6e45ed5e84e),([w34,w0,w14,w2,w3,w1,w4,w5],0xa4b4ea4b4ea06e55ea994ea494ea494ea984ea484ea484ea094e84eac4eb4ea05ea0755ea38a4a9a4ea4f4ea445ea25ea4ea84ea4e16ea25ea4ea6c9a76ee4ead4ea4a16a031a25ea4e),([w34,w0,w125,w2,w3,w1,w4,w5],0xac4eb4eac4eb4ea05ee4ea3b5e94ea375ea3d7e94eac4eb4ea05ee4ea06e55ea3f5ead6eb4ea05ee4ea87a87a3af4ea4eaf4ea4ea45ea4ea3a4ea25ea4ea25ea4ea3c4ea375ea47ea35ea3f5ea6a3a4e),([w34,w0,w2,w3,w1,w139,w4,w5],0xa4b4eadc1ca3a4b4ea06e55ea87a994ea494ea87a494ea984ea484ea15e84ea484ea384ea9a4ea4f4ea25ea4ea445ea3a4ea284ea3c4ea43a2cad4ea4a3f5ea3a4e),([w0,w2,w3,w1,w40,w4,w5],0xa65ec4ee4eb4ea4c0cc4eb4ea02c05ee4eac4e95eb4ed4eae2e05ee4ed4ea3a366ec4e94ea396e75e94ea83c26e94ea326ed4e94ea56ec4eb4e84ea05ee4e15e84ea1615e84ea47e15ed4e84ea0f2e15e94ea2c4ef4e25ea265ef4e25ea83c45e25eaed45e25eab6ec5e94e25ea245e25e84e),([w62,w0,w7,w2,w3,w1,w4,w5],0xac4eb4ea95ed4eae7ee4ed4eab4eb5e35ea86ee4ea06ed4eab4ea5e15ea57ee4ea36ed4ea10e35ea6c1ca02ce4ea06ed4ea94ea84eaf4ea4eaf4ea4ea45ea4ea25ea4ea25ea4eae5ea4eac4eb4ea05ea55ea38a16a041a45ea4e),([w146,w0,w7,w2,w3,w1,w4,w5],0xa65ee4eaa8ec4e95ea05ee4ea07e35ea75ee4ea06e95ea17e15ea05ee4ea36e95ead0e35ea4c0ca75ee4ea06e95ea94ea84eaf4ea4eaf4ea4ea45ea4ea25ea4ea25ea4eae5ea4eab4ea05ee4ead4ea38a16a00c1a45ea4e),([w119,w0,w2,w3,w1,w4,w5],0xa65ec4ee4eb4eac4e95eb4ed4ea55e05ee4ed4ea3bca3bca3bca156ec4e84ea105e15e84ea115ed4e84ea31c5e84eac4eb4ef4ea4ea65ee4ef4ea4ea85e45ed4ea4ea3bca115e25e84ea34c0ca032c65ea03785ea1a3c615e84ea8625ea4e),([w88,w0,w2,w3,w1,w4,w5],0xaa6ec4e05eb4eac4e95eb4ed4ea57e55e05ed4ea66ec4eb4e94ea75e05e35e94ea55e35ed4e94ea156ec4e84ea1f5e05e84eaf5e55ed4e84ea082e35e84eac4eb4ef4ea4ea81ef4ea4ea85e45ed4ea4ea45ec5e94ea4ea127ed5e84ea4c0cc4eb4ea1a0755ed4ea3835e94ea2c3cf5e84ea2c6f4ea4e),([w118,w8,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4ea3c4ea375ea3d4eab4ea5e84ea15e84ea15e84ea384eaf4e25eaf4e25ea45e25ea387e94ea284ea3e6ea375ea3d4eac5ea3d5ea37eac4eb4ea3a55ed4ea83ca15e84ea83ca2c),([w23,w34,w0,w2,w3,w4,w5],0xa1cc4ee4eb4ea1c2b5e94ea4275e94ea1cc4eb4e84ea05ee4e15e84ea9c2a2f4e45ea2f4e45ea2c5e94ea2c6e45ea1c25cc4ea4285e75ea7a52f5e85ea23c85ea0dc06eb4ea406e05ee4ea9c2a06e55e15e84ea7a23c85e),([w116,w12,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4ea2c4ea265ea2d4eab4ea5e84ea15e84ea15e84ea284ea2c4ea265ea285ea37ef4ea284ea0b3eb4ea2a55ed4eaac3a15e84ea25ea95ca2c3ca2d4ea94ea284ea2c3ca8)]
noncomputable def s14_G7x4:=[([w33,w8,w0,w2,w3,w1,w4,w5],0xac4eb4eac4eb4ea05ee4eac4eb4ea75ee4ea26e94ea5a5e84ea505ea5f7e84ea594eaf4e25eaf4e25ea45e25ea594ead5e84eae6eb4ea75ee4ea47e55ea5a16aa4ea5c4ea505ead4ea38a15ea45e25ea031),([w34,w20,w0,w2,w3,w4,w5],0xa465ee4ea266e94ea4294ea56ec4eb4e84ea405ee4ea8d2a277ea4ea4265ea225ea4ea225ea4ea706e55ea47e4ea387a706e55ea2745ea25c18ea4275ea7a52f5e85ea225ea4ea27d4e),([w33,w12,w0,w2,w3,w1,w4,w5],0xa4b4ea4b4ea36e55ea994ea494ea494ea984ea484ea484ea594ea5c4ea54a4f4ea594ead5e84eaec1ca5a36e55ea35e94ea16a4a95ca565ead4ea526ea4a03cf4ea01),([w63,w0,w2,w3,w1,w4,w5],0xa65ec4ee4eb4eac4e95eb4ed4ea55e05ee4ed4ea366e94ea396e94ea326e94ea56ec4eb4e84ea05ee4e15e84ea55e15ed4e84eaac3a2f4e25ea2f4e25ea245e25ea3c5e94ea245e25ea34c0ca00e375ea037a335ea0316a2a4e),([w78,w0,w2,w3,w1,w4,w5],0xa94b4ea94b4ea465ee4ea9c4eb4ea465ee4ea406ed4ea9c4eb4ea465ee4ea436ed4ea35e15e94e84ea9c4eb4ea465ee4ea485ed4eab6e45ec5e94eac6e45ed5e84ea4d9a0405ea0455ea3835e94ea1615e84ea4),([w247,w0,w2,w3,w1,w4,w5],0xa65ec4ee4eb4eac4e95eb4ed4ea55e05ee4ed4ea266e94ea296e94ea226e94ea56ec4eb4e84ea05ee4e15e84ea55e15ed4e84eaa2e2a238ea4ea01e265ea2b6ea4ea3c5e94ea4ea2e5ea4ea24c0ca282ca02785ea282ca21684ea3),([w62,w9,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4eae7ee4ed4eab4eb5e94ea35e94ea35e94eac4eb4eaf5e84eaf5e84ea35e94eaf4ea4eaf4ea4ea45ea4eac5e94ea84ea4e16ead6eb4ea57ee4ea85ed4eac5e94ead5ea25eac4eb4ea05ea55ea35e94ea16a45ea4ea041),([w112,w0,w2,w3,w1,w4,w5],0xa65ec4ee4eb4ea06e55ec4eb4ea85e55e05ee4ea366e94ea396e94ea326e94ea56ec4eb4e84ea05ee4e15e84ea85e55e15e84ea9c3a2f4e25ea2f4e25ea245e25ea3c5e94ea245e25ea34c0ca032c75eaed3a335ea0316a2a4e),([w122,w0,w2,w3,w1,w4,w5],0xa65ec4ee4eb4ea06e55ec4eb4ea85e55e05ee4ea266e94ea296e94ea226e94ea56ec4eb4e84ea05ee4e15e84ea85e55e15e84ea8d2a238ea4ea0265ea4ea0285ea4ea3c5e94ea4ea2e5ea4ea24c0ca022c75ea283ca287a21684ea3),([w0,w2,w3,w1,w50,w4,w5],0xa94b4eac2e9a82c05ee4ea94b4ea405ee4ea3a93c4e94ea4386e94ea4a4346e94ea9c4eb4ea405ee4ea1615e84ea0446e84ea0b2e15e94ea92c4ea4ea042f4ea03c25ea4ea4246e45eac5e94e25ea4ea225e84ea4e)]
noncomputable def s14_G7x5:=[([w34,w9,w0,w2,w3,w1,w4,w5],0xac4eb4eac4eb4ea05ee4ea2b5e94ea275ea2d7e94eac4eb4ea05ee4eaf5e84ea284eaf4ea4eaf4ea4ea45ea4eac5e94ea284ead6eb4ea05ee4ea06e55ea38a2a25ea2c4ea275ead4ea35ea16a45ea4ea031),([w164,w8,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea05ee4ea3c4ea375ea3d4eab4ea5e84ea15e84ea15e84ea384eaf4e25eaf4e25ea45e25ea387e94ea284ea3e6ea375ea3d4ea35ea3d5eaa4eac4eb4ea05ee4ea3a83cad5e84ea83caed),([w152,w0,w2,w11,w3,w1,w4,w5],0xac4eb4ea95ed4ea05ee4ea3b5e94ea328e94ea3d4ea3c4ea86ea346ea35eac4eb4ea05ee4ea55ed4ea3f5ea3f5eaf4ea4eaf4ea4ea45ea4ea3a4ea3a4ea25ea4ea6c9a82ca55ed4ea82ca6a3a25ea4e),([w8,w0,w2,w3,w24,w1,w4,w5],0xac4eb4ea95ed4eaf6e05ed4ea05cb4eae4ea55eac4eb4ea75e05ea06ed4ea38ab4ea5e84ea15e84ea15e84eab7e84ea15e84eaf4e25eaf4e25ea45e25ea45e25ea87e94e25ead5e84eae6eb4ea75e05ea85ed4ea037ac5ead5e84eaa4e),([w79,w0,w7,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4ea3b5e35ea375ea3d4ea1a5e15ea175ea1d4ea44e1a1c4ea175ea1d4ea94ea84eaf4ea4eaf4ea4ea45ea4ea3a4ea125ea1e5ea02db4ea1a55ed4ea86a86a2cae5ea4e),([w158,w0,w14,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4eac4eb4ea86ee4ea55ed4ea1a5e84ea108e84ea1d4ea196ea1c4ea05ea146ea196ea15eaf4ea4eaf4ea4ea45ea4ea25ea4ea184e16ea125ea6c9a2c6a55ed4ea1a2c6a8a25ea4e),([w0,w2,w3,w1,w4,w36],0xa0c2c3ca1c0cd4ea1c55ed4ea380c94ea9a6e65ea1c55ed4ea0c1684ea976e65ea1c55ed4ea040e9d35e15e84ea0c2c3ca95cf4ea1c5cf4ea5c37ef4ea5c27ef4e)]
noncomputable def s14_G7x6:=[([w0,w2,w133,w3,w1,w4,w5],0xa65ec4ee4eb4ea06e55ec4eb4ea06e55e05ee4ea71e326ec4eafc3afc3a34c0ca032c86ea386a1a156ec4e84ea105e15e84ea106e15e84ea3126e84ea376a2f4ea4ea2f4ea4ea245ea4ea23a4ea23a4ea2125e16e),([w119,w9,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea05ee4eac4eb4ea75ee4ea55ed4ea1c4ea105ea1d4ea1c5eaf4ea4eaf4ea4ea45ea4ea45ea4ea184e16ea1d6ea105ea1d4ea1c5ea15ea25eac4eb4ea65ee4ea85ed4ea1a3c6a3c6a8),([w88,w9,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4eab4eb5e94ea35e94ea35e94ea1c4ea105ea1d4ea194eaf4ea4eaf4ea4ea45ea4eac5e94ea184e16ea1d6ea105ea1d4ea1c5ead5ea27eac4eb4ea1a55ed4ea35e94ea3c6a3c6a2c),([w33,w0,w2,w133,w3,w1,w4,w5],0xac4eb4eac4eb4ea05ee4eac4eb4ea75ee4ea47e55eae6eb4ea86ee4ea76a1a1a5e84ea105ea1f7e84ea126ea76af4ea4eaf4ea4ea45ea4ea25ea4ea25ea4ea184e16ea1c4ea105ea06ea126ea8a15ea125e),([w0,w2,w339,w3,w1,w4,w5],0xa90ce4ea1c0cd4ea91ce4ea30c94ea9394ea1c394ea386a9365ea1c395ea0ca0c1d6e15ea905ee4ea1c55ed4ea3156e94ea34c6a20ca4ea92f4ea1c245ea23a4ea23a4ea225ea4e)]
noncomputable def s14_G7x7:=[([w114,w8,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea05ee4ea3c4ea375ea3d4eac4eb4ea05ee4ea55ed4ea3d5eaf4e25eaf4e25ea45e25ea387e94ea45e25ea3e6ea375ea3d4ea35ea3d5eaa4eac4eb4ea05ee4ea85ed4ea83ca3a83ca6),([w55,w12,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4eab4eb5e94ea35e94ea35e94ea5a5e84ea565ea5d4ea594ea5c4ea565ea585ea594ead5e84ea070eb4ea5a55ed4ea35e94ea8c1aa4ea95ca81ea054a05aca15ea20ea6),([w87,w12,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4eab4eb5e94ea35e94ea35e94ea5c4ea565ea5d4ea594ea5c4ea565ea585ea594ea27ef4ea043eb4ea5a55ed4ea35e94ea8c1aa4ea95ca2c3ca5d4ea594ea84ea2c3ca6),([w79,w0,w2,w3,w1,w4,w5],0xa65e75ec4eb4eac4e95eb4ed4ea01d75ed4ea366ec4e94ea375e35e94ea335ed4e94ea156ec4e84ea175e15e84ea115ed4e84ea115e94e84ea2c4ef4ea4ea265ef4ea4ea85e45ed4ea4ea594e25ea4ea225e84ea4ea021e0cb4ea1a0755ed4ea2c635e94ea82c15e84ea03ce5ea4e),([w0,w7,w2,w3,w1,w4,w5,w219],0xa1a75ee4ea65ee4ea55ed4ea95ed4ea05ee4ea86a3c4ea375ea3d4ea86a1c4ea105ea1d4ea54e1a4ca1c4ea175ea1d4ea66ea56eae5ea4eaf4ea4eaf4ea4ea45ea4ea3a4ea125ea1e5e),([w158,w0,w2,w3,w1,w4,w5],0xaa6ec4ee4eb4eac4e95eb4ed4ea55e05ee4ed4ea326e96ea5d3a326e96ea156ec4e84ea105e15e84ea115ed4e84ea3196e84ea2f4ea4ea2f4ea4ea245ea4ea23a4ea2125e16ea34c0ca32c6a037d4ea1a32c6a23a4e),([w8,w0,w14,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4eac4eb4ea86ee4ea55ed4ea5a5e84ea508e84ea5d4ea594ea5c4ea05ea546ea38a15eaf4e25eaf4e25ea45e25ea594ead5e84ea45e25eae6eb4ea86ee4ea55ed4ea5a16a031aa4e),([w12,w0,w7,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4ea2b5e35ea265ea2d4ea5a5e15ea565ea5d4ea58ca95ca265ea2d4ea94ea84ea2c4ea265ea285ea37ef4ea27ef4ea03cf4ea02db4ea2a55ed4ea38a16a01aa4e)]
noncomputable def s14_G7x8:=[([w0,w7,w2,w3,w1,w53,w4,w5],0xac4eb4ea02db4ea05ee4ea95ed4ea05ee4ea1a3b5e35ea375ea86a3d4ea1a5e15ea105ea86a1d4ea50e1a1c4ea175ea7a1d4ea94ea84eaf4ea4eaf4ea4eae5ea4ea45ea4ea3a4ea125ea1e5e),([w0,w2,w3,w1,w43,w4,w5],0xa65ec4ee4eb4ea4c0cc4eb4ea02c65ee4eac4e95eb4ed4eae3e05ee4ed4ea1a66ec4eb4e94ea75ee4e35e94ea3835e94ea06e35ed4e94ea156ec4e84ea1f5e05e84ea3c6f5e84ea1f5ed4e84ea0f3e35e84eac4eb4ef4ea4ea65ee4ef4ea4ea3c645ea4eabd45ea4ea45ec5e94ea4ea1c6ed5e84e),([w9,w0,w2,w3,w1,w43,w4,w5],0xac4eb4eac4eb4ea65ee4ea95ed4ea05ee4ea1ab4eb5e94ea35e94ea35e94ea35e94ea1c4ea105ea3c6a1d4ea194eaf4ea4eaf4ea4ea3c6a45ea4eac5e94ea184e16ea1d6ea105ea7a1d4ea1c5ead5eac6e),([w9,w0,w2,w3,w24,w1,w4,w5],0xac4eb4ea95ed4eaf6e05ed4ea05cb4eae4ea55eab4eb5e94ea35e94ea35e94ea96e94eac4eb4eaf5e84eaf5e84ea16a35e94eaf4ea4eaf4ea4ea45ea4ea45ea4eac5e94ea84ea4e16ead6eb4ea65e05ea85ed4ea071ac5e94ead5ea25e),([w0,w14,w2,w3,w1,w46,w4,w5],0xa4b4ea6c9a2c6a4b4ea76ee4ea1a994ea494ea35e94ea494ea984ea484ea2c6a484ea194ea1c4ea57ea7a41a196ea4a9a4ea4f4ea25ea4ea445ea25ea4ea184e16ea125e),([w0,w2,w3,w1,w139,w4,w5],0xa94b4ea92e9a3a94b4ea455ed4ea455ed4ea93c4e94ea4375e94ea4a43d4e94ea9c4eb4ea476e75ea1615e84ea455ed4ea0fd15e94ea92c4ea4ea4265ef4ea03c25ea4ea485ed4eac5e94e25ea4ea225e84ea4e)]
noncomputable def s14_G7x9:=[([w23,w0,w16,w2,w3,w4,w5],0xa1c4b4ea1cc4eb4ea475ee4ea1c515ea5405ea5f5e15ea1c7d6ea4757ea2785e94ea584ea1c545ea54f4ea5b6e45ea5c6e45ea73c85ea61e1ca405ee4ea47e55e35e94ea5f5e15eaa3e7a7),([w23,w33,w0,w2,w3,w4,w5],0xa1cc4ee4eb4ea1cc4eb4e94ea75ee4e35e94ea1c5a5e84ea5405e84ea57ca5f4e45ea5f4e45ea5b6e45ea5d5e84ea1c55cc4ea5485e05ea5226e85ea7a53c85ea0ec36eb4ea436e05ee4ea47e55e35e94ea57ca7a53c85e),([w241,w0,w2,w3,w1,w4,w5],0xa65ec4ee4eb4ea06e55ec4eb4ea06e55e05ee4ea366e94ea335e94ea335e94ea156e84ea115e84ea115e84ea3184ea2f4ea4ea2f4ea4ea245ea4ea53a4ea2184ea4c0c1a02c175ea50e1a326ea1f5ea21e5e),([w9,w0,w7,w3,w1,w4,w5],0xa65ec4ee4eb4eac4e95eb4ed4ea55e05ee4ed4ea207e35ea2bca2bca5c156ea1f5e84ea1f5e84ea6ac4eb4ef4ea4ea65ee4ef4ea4ea85e45ed4ea4ead2e45ea4ea13c84ea117e15ea0105e15ea0115ed4ea381a381a6),([w33,w20,w0,w2,w3,w4,w5],0xa465ee4ea66ec4eb4e94ea475ee4ea556e84ea5484ea53da577ea4ea5465ea525ea4ea525ea4ea736e55ea47e4ea747e55ea716a5745ea55c18ea5405ea5226e85ea7a525ea4ea57d4e),([w23,w0,w2,w18,w3,w4,w5],0xa1c4b4ea1c235ea4275ea1c7e6ea4786ea294ea1cc4eb4ea405ee4ea226e35ea5785e84ea1c245ea42f4ea2b6e45ea73c85ea2c6e45ea91e1ca405ee4ea226e35ea53e7a06e55e15e84ea7),([w242,w0,w2,w3,w1,w4,w5],0xa94b4ea94b4ea455ed4ea9c4eb4ea486ee4ea455ed4ea9184ea4184ea4184ea10e1a95a4ea54f4ea5445ea525ea4ea5184e16ea4c0c1a4105ea4146ea38126ea4a5125e),([w152,w0,w2,w3,w1,w4,w5],0xaa6ec4ee4eb4eac4e95eb4ed4ea55e05ee4ed4ea366ec4e94ea386e35e94ea335ed4e94ea1b7ef5ea6d1a1b7ef5ea31f5e94ea5f4ea4ea5f4ea4ea545ea4ea525ea4ea5125ea4c0c1a82c1a071d4ea2c16a3a5125e),([w33,w0,w7,w3,w1,w4,w5],0xa65ec4ee4ea5ea36e55ec4ea5ea36e55e05ee4ea07ec4e35ea5ea0fce4e35ea0fc55e35ea1c184ea4184ea7184ea6a5f4ea4ea5f4ea4ea545ea4ea525ea4ea5184e16ea117e15ea0105e15ea6a381a381a5125e)]
noncomputable def s14_G7x10:=[([w23,w0,w2,w134,w3,w1,w4,w5],0xac4eb4eac4eb4ea05ee4ea2c4ea275ea285ea1c5ca265ea73ca94eab4ea5e84ea15e84ea15e84ea284ea284eaf4e45eaf4e45ea285eab6e45ea73ca284ea091eb4ea05ee4ea2a9c3a8a15e84ea25e),([w160,w0,w7,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea05ee4ea3b5e35ea375ea3d4ea1a5e15ea105ea1d4ea24e1a1c4ea175ea1d4ea26eaf5eaf4ea4eaf4ea4ea45ea4ea3a4ea125ea1e5eac4eb4ea05ee4ea1a86a86a50ea45ea4e),([w0,w2,w134,w3,w1,w4,w5],0xa65ec4ee4eb4ea06e55ec4eb4ea85e55e05ee4ea307e35ea9c3a9c3a34c0ca032c65ea383ca394ea56ec4eb4e84ea05ee4e15e84ea85e55e15e84ea9c3a31684ea2f4e25ea2f4e25ea245e25ea23b6ea387a245e25e),([w63,w12,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea55ed4ea2b5e94ea265ea2d4eab4ea5e84ea15e84ea15e84ea284ea2c4ea265ea285eac5e94ea284ea030eb4ea2a55ed4eaac3a15e84ea25ea95cab1ea042a35ea028ca01ea8),([w78,w12,w0,w2,w3,w1,w4,w5],0xa4b4ea4b4ea46ed4ea994ea494ea494ea984ea484ea484ea15e84eac4eb4ea4f4ea4f4eac5e94ead5e84ea4d9ae4ea04a35e94ea15e84ea4a95caada55ea35e94ea15e84ea4a7),([w8,w0,w7,w2,w1,w4,w5],0xa65ec4ee4eb4eac4e95eb4ed4ea55e05ee4ed4ea517e15ea5cca5cca5c366ea396e94ea326e94ea8a2f4e25ea2f4e25ea245e25ea245e25ea33c94ea307e35ea0375e35ea0335ed4ea316a316a8),([w0,w7,w2,w11,w1,w4,w5],0xaa6ec4ee4eb5eac4e95eb5ed4ea55e05ee4ed4ea307e35ea8a0346e35ea17ec4eb5e15ea1d05ee4ea06d55e15ea316a6c93a32c94ea4394ea316a8a2f4ea4ea2f4ea4ea245ea4ea23a4ea225ea4ea23e5e),([w118,w0,w2,w3,w1,w4,w5],0xa76e75ec4eb4eac4e95eb4ed4ea86e55e75ed4ea366ec4e94ea396e75e94ea26e55ed4e94ea56ec4eb4e84ea86e75e15e84ea55e15ed4e84ea0f1e15e94ea2c4ef4e25eab1ef4e25ea85e45ed4e25ea37ec5e94e25ea245e25e84ea4c0cc4eb4ea3a0755ed4ea2c3c96e94ea1615e84ea82cf4e25e),([w116,w0,w2,w3,w1,w4,w5],0xa65ec4ee4eb4eac4e95eb4ed4ea55e05ee4ed4ea307e35eaac3aac3a56ec4eb4e84ea05ee4e15e84ea55e15ed4e84eaac3a2f4e25ea2f4e25ea245e25ea2337ea245e25ea34c0ca32c3ca037d4ea394ea31684ea382c)]
noncomputable def s14_G7x11:=[([w20,w0,w7,w2,w3,w1,w4,w5],0xac4eb4eac4eb4ea05ee4ea2b5e35ea275ea285ea5a5e15ea505ea585ea53da2c4ea275ea285ea94ea84ea2c4ea265ea285ea25ea4ea25ea4eae5ea4eac4eb4ea05ee4ea2a38a16a071a45e),([w23,w0,w7,w2,w3,w1,w4,w5],0xac4eb4eac4eb4ea05ee4ea2b5e35ea275ea285ea5a5e15ea505ea585ea57ca1c5ca275ea285ea94ea84eaf4e45eaf4e45ea285eab6e45eac6e45ea03c45ea02db4ea05ee4ea2a38a16a01aa4e),([w23,w0,w14,w2,w3,w1,w4,w5],0xa4b4ea4b4ea46e85ea994ea494ea494ea984ea484ea484ea594ea1c5ca05ea546ea596ea4a945ea4f4ea54a594ead5e84eac6e45ea83e9a76ee4ea5a35e94ea16a01a4),([w0,w125,w2,w3,w1,w4,w5],0xa65ec4ee4eb4ea06e55ec4eb4ea06e55e05ee4ea366ec4e94ea375e35e94ea347e35e94ea51e1f5ec4ea0d1a0d1a31f5e94ea4c0c1a02c105ea816a716a3a5f4ea4ea5f4ea4ea545ea4ea525ea4ea5125ea5125e),([w0,w71,w2,w3,w1,w4,w5],0xaa6ec4ee4eb4eac4e95eb4ed4ea55e05ee4ed4ea366e94ea335e94ea335e94ea156e84ea115e84ea115e84ea3184ea4c0c1a1d175ea07146ea396ea1f5ea2f4ea4ea2f4ea4ea245ea4ea53a4ea2184ea21e5e),([w0,w320,w2,w3,w1,w4,w5],0xa90ce4ea1c0cd4ea91ce4ea30ce6e35ea975ee4ea1c55ed4ea0c184ea9184ea1c184ea3166e84ea816a9105ea1c195ea4c16a0ca50ca4ea95f4ea1c545ea525ea4ea2184e16ea5125e),([w0,w319,w2,w3,w1,w4,w5],0xa40cb4ea0c7b4ea47e4ea0cc4eb4ea475ee4ea755e95ea0c184ea4184ea7184ead0e1a0c16a4105ea4c16a38166ea0ca50ca4ea54f4ea5745ea525ea4ea5184e16ea5125e)]
noncomputable def s14_G7x12:=[([w44,w0,w2,w3,w1,w4,w5],0xa65ec4ee4eb4eac4e95eb4ed4ea55e05ee4ed4ea66ec4eb4e94ea75ee4e35e94ea55e35ed4e94ea156e84ea115e84ea115e84ea115e84eac4eb4ef4ea4ea65ee4ef4ea4ea85e45ed4ea4ea35e94e25ea4ea115e84ea4c0c1a02c175ea071d4ea64e1a1d5ea1c3e),([w55,w0,w2,w3,w1,w4,w5],0xa65ec4ee4eb4eac4e95eb4ed4ea65e55ee4ed4ea66ec4eb4e94ea65ee4e35e94ea55e35ed4e94ea156e84ea1f5e84ea1f5e84ea8c1ac4eb4ef4ea4ea65ee4ef4ea4ea85e45ed4ea4ea45ec5e94ea4ea1d5e84ea4c0c1add105ea071a0381a115ea20e1),([w114,w0,w2,w3,w1,w4,w5],0xa65ec4ee4eb4eac4e95eb4ed4ea55e05ee4ed4ea366ec4e94ea375e35e94ea335ed4e94eacc1acc1acc1a3194ed5ea2c4ef4ea4ea265ef4ea4ea85e45ed4ea4ea35e94e25ea4eacc1a4c0c1a02c105ea07185ea13c6a3a816),([w87,w0,w2,w3,w1,w4,w5],0xa65ec4ee4eb4eac4e95eb4ed4ea65e55ee4ed4ea66ec4eb4e94ea65ee4e35e94ea55e35ed4e94ea117e15ea8c1a8c1a8c1a5f4ea4ea5f4ea4ea545ea4ea545ea4ea5127ea4c0c1a2c13ca071d4ea38194ea184ea2c16),([w69,w0,w2,w3,w1,w4,w5],0xa65ec4ee4eb4eac4e95eb4ed4ea55e05ee4ed4ea266e94ea235e94ea235e94ea556e84ea515e84ea515e84ea5284ea11e2c4ea0265ee5ea0285ee5ea5294ea5284ea24c0ca022c75ea027d4ea286a286a1),([w156,w0,w2,w3,w1,w4,w5],0xa65ec4ee4eb4eac4e95eb4ed4ea65e55ee4ed4ea66ec4eb4e94ea65ee4e35e94ea55e35ed4e94ea556e84ea5f5e84ea5f5e84ea32e5a577e25ea520e65ea5c6e25ea5e5e25ea1d5e25e84ea54c0ca52c6a05785ea53894ea52c6a1),([w0,w2,w3,w1,w53,w4,w5],0xa65ec4ee4eb4ea04c0cb4ea02c05ee4eac4e95eb4ed4ea46e05ee4ed4ea1a366ec4e94ea375e35e94ea8635e94ea335ed4e94ea156ec4e84ea105e15e84ea8615e84ea115ed4e84ea115e94e84ea2c4ef4ea4ea265ef4ea4ea03ce5ea4ea85e45ed4ea4ea594e25ea4ea225e84ea4e),([w12,w0,w14,w2,w3,w1,w5],0xa495eb4ed4ea9c4eb4e94ea55e35ed4e94ea95a5e84ea54d4e84ea58ca955cc4ea05446ea5296e65ea2ca70e5c4ea5485ef4ea537ef4ea5d5e84ea53c65ea070e76eb4ea455ee4ed4ea86ee4e35e94ea58ca53c65ea2c),([w34,w0,w7,w2,w1,w4,w5],0xa65ec4ee4eb5ea06e55ec4eb5ea06e55e05ee4ea17ec4eb5e15ea00de4e15ea00d55e15ea1c394ea4394ea3794ea8a2f4ea4ea2f4ea4ea245ea4ea225ea4ea23e5ea307e35ea0375e35ea8a316a316a23a4e),([w0,w7,w14,w3,w1,w4,w5],0xa76ec4ee4ea5eac4e95ea5ed4ea76e55ee4ed4ea07ec4e35ea5ea1d86ee4ea05d55e35ea117e15ea6a0146e15ea381a6c91a2c184ea4184ea6a381a5f4ea4ea5f4ea4ea545ea4ea525ea4ea5125ea5184e16e),([w0,w7,w2,w3,w24,w1,w4,w5],0xac4eb4ea95ed4eaf6e05ed4ea02db4eae4ea55eab4eb5e35ea75e05ea06ed4ea38ab4ea5e15ea76e05ea36ed4ea16a7d35ea6c1ca75e05ea06ed4ea071a94ea84eaf4ea4eaf4ea4ea45ea4ea45ea4ea25ea4ea25ea4eae5ea4e),([w0,w2,w3,w1,w46,w4,w5],0xa94b4ea52e9a2c676ee4ea94b4ea4c7e46ee4ea1a9c4eb4ea486ee4ea3835e94ea0446e94ea91c4e84ea4157e84ea4a4146e84ea0c1e35e84ea95c4ea4ea054f4ea03c25ea4ea5446e45ea594e25ea4ea1d5e25e84e)]
noncomputable def s14_G7x13:=[([w12,w0,w2,w3,w1,w41,w4,w5],0xa4b4ea95ca2c3ca4b4ea065e55ead4ea994ea494ea26e94ea494ea984ea484eaf5e84ea484ea15e84eac4eb4ea4f4ea2c3ca4f4eac5e94ead5e84ea03e9ae4ea7a04a35e94ea15e84ea4),([w165,w9,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4ea05ee4eab4eb5e94ea35e94ea35e94ea1c4ea105ea1d4ea194eaf4ea4eaf4ea4ea45ea4eac5e94ea184e16ea1d6ea105ea1d4ea1c5ea15ea25eac4eb4ea05ee4ea1ac5e94ea3c6a3c6abd),([w34,w12,w0,w2,w3,w1,w4,w5],0xa4b4ea4b4ea06e55ea994ea494ea494ea984ea484ea484ea284ea2c4ea42a4f4eac5e94ea284eadc1ca2a06e55ea38a15e84ea4a95ca265ead4ea4a2f5ea03cf4ea03),([w0,w2,w11,w3,w1,w50,w4,w5],0xa4b4ea6c9a82ca4b4ea05ee4ea3a994ea494ea82ca494ea3c4ea86ea7a43a4a984ea484ea15e84ea484ea384ea3f5ea9a4ea4f4ea25ea4ea445ea3a4ea3a4ea284e),([w12,w0,w2,w3,w1,w4,w36],0xa5ca94b4ea955ed4ea92c4e94ea0965e94ea955ed4ea95c4e84ea0965e84ea955ed4ea35e15e94e84ea92c3ca95ca95cf4ea5c37ef4ea5c27ef4ea5ca5ca955ed4ea09d35e94ea040e15e84ea9),([w0,w2,w338,w3,w1,w4,w5],0xa40cb4ea0c7b4ea47e4ea30c94ea4394ea3794ea380ca4375ea384ca0ca0cc4eb4ea405ee4ea755e95eaf0e3a31656ea20ca4ea42f4ea2745ea23a4ea23a4ea225ea4e),([w8,w0,w2,w3,w1,w40,w4,w5],0xac4eb4eac4eb4ea05ee4ea95ed4ea05ee4ea3a3c4ea375ea83ca3d4eab4ea5e84ea15e84ea15e84ea15e84ea384eaf4e25eaf4e25ea83ca45e25ea387e94ea284ea3e6ea375ea7a3d4eac5ea3d5eab6e)]
noncomputable def s14_G7x14:=[([w243,w0,w2,w3,w1,w4,w5],0xa1c4b4ea1c7b4ea47e4ea1cc4eb4ea475ee4ea755ed4ea1c1c4ea4105ea71d4ea7d1a1c5a4ea54f4ea5745ea525ea4ea5125ea4c0c1a4105ea2c16a38194ea7a5125e),([w0,w94,w2,w3,w1,w4,w5],0xa90ce4ea1c0c55ea91ce4ea0ce6eb4ea975ee4ea1c55e95ea0c115ea9105ea1c195eae0e1a0c16a9165ea4c16a38194ea0ca50ca4ea95f4ea1c545ea525ea4ea5125ea51c6e)]
noncomputable def s14_G7x15:=[([w111,w0,w2,w3,w1,w4,w5],0xa65ec4ee4eb4ea36e55ec4eb4ea85e55e05ee4ea66ec4eb4e94ea75ee4e35e94ea85e55e35e94ea156e84ea1f5e84ea1f5e84ea7c1ac4eb4ef4ea4ea65ee4ef4ea4ea85e55e45ea4ea45ec5e94ea4ea1d5e84ea4c0c1a02c105eabd1a0381a115ea3d1),([w9,w0,w2,w18,w3,w1,w4,w5],0xac4eb4eac4eb4ea05ee4ea2c4ea275ea267e35ea2e6ea286ead4ea94eac4eb4ea05ee4eaf5e84ea284ea16af4ea4eaf4ea4ea45ea4ea45ea4eab6ea4ea284ead6eb4ea05ee4ea06e55ea38a071a2a25e),([w62,w8,w0,w2,w3,w1,w4,w5],0xac4eb4ea95ed4eae7ee4ed4eac4eb4ea86ee4ea06ed4eab4ea5e84ea15e84ea15e84ea15e84eaf4e25eaf4e25ea45e25ea87e94e25ead5e84eae6eb4ea86ee4ea85ed4eac5ead5e84eaa4eac4eb4ea05ea55ea38a15e84ea45e25ea043),([w113,w0,w2,w3,w1,w4,w5],0xa465ee4ea736e55ea47e4ea66ec4eb4e94ea475ee4ea785e55ea3d1a41d5ea71d5ea3d1a5f4ea4ea54f4ea5745ea525ea4ea5125ea4c0c1a4105ea13c6a38194ea7a5125e),([w0,w126,w2,w3,w1,w4,w5],0xa65ec4ee4eb4ea36e55ec4eb4ea85e55e05ee4ea66ec4eb4e94ea75ee4e35e94ea85e55e35e94ea117e15ea7c1a7c1a7c1a4c0c1a02c165ea13c6a38194ea184ea5f4ea4ea5f4ea4ea545ea4ea545ea4ea51c6ea716),([w23,w0,w2,w3,w1,w140,w4,w5],0xa4b4ea1c5cae4ea4b4ea46e85ea73ca994ea494ea96e94ea494ea984ea484eaf5e84ea484ea15e84ea945ea4f4ea73ca445eac5e94ead5e84ea60e9a04a2cad4ea35e94ea15e84ea4),([w23,w0,w2,w3,w1,w4,w51],0xa1c4b4ea5ca91ce4ea1c2c4e94ea975ee4ea01c85e94ea1c5c4e84ea905ee4ea01c85e84ea35e15e94e84ea1c73ca95cf4ea1c5ca5cb6e45ea5cc6e45ea5ca905ee4ea5ca0cd35e94ea090e15e84ea1c),([w0,w7,w2,w3,w1,w4,w5,w42],0xac4ea05ee4ea65ee4ead4ea98e95eb4ea05ee4ea38ab4eb5e35ea75ee4ea06e95ea16ab4ea5e15ea05ee4ea36e95eae0e35ea00c1a4c0ca75ee4ea06e95ea94ea84ea45ea4eaf4ea4eaf4ea4ea45ea4ea25ea4ea25ea4eae5ea4e),([w257,w0,w2,w3,w1,w4,w5],0xa1c4b4ea1c7b4ea47e4ea1cc4eb4ea475ee4ea785e55ea1c584ea5484ea5784ea515e84ea1c5c4ea5465ea5785ea02e5c6e94ea515e84ea54c0ca5465ea53c6a53894ea1615e84ea7),([w90,w0,w2,w3,w1,w4,w5],0xa65ec4ee4eb4ea36e55ec4eb4ea85e55e05ee4ea66ec4eb4e94ea75ee4e35e94ea85e55e35e94ea556e84ea5f5e84ea5f5e84ea53da577e25ea0565e25ea0585e25ea5e5e25ea1d5e25e84ea54c0ca052c05ea53c6a53894ea576a1),([w248,w0,w2,w3,w1,w4,w5],0xa1c4b4ea1c7b4ea47e4ea1c294ea4294ea2794ea1cc4eb4ea405ee4ea785e55ea235e94ea1c2c4ea4265ea2785ea235e94ea72e2b6e84ea24c0ca4265ea283ca3835e94ea21684ea7),([w249,w0,w2,w3,w1,w4,w5],0xa1c4b4ea1c7b4ea47e4ea1c3c4e35ea475ee4ea747e55ea1c184ea4184ea7184ea3126e84ea1c5a4ea54f4ea5745ea525ea4ea2184e16ea4c0c1a4105ea816a31626ea7a5125e)]
noncomputable def s14_G7x16:=[([w23,w0,w126,w2,w3,w1,w4,w5],0xac4eb4eac4eb4ea05ee4eab4eb5e94ea35e94ea35e94ea5c4ea505ea585ea594ea1c5ca565ea73ca594ea84eaf4e45eaf4e45ea585ea594eac6e45ea73ca061eb4ea05ee4ea5a35e94ea7c1a6aa4e),([w0,w2,w3,w1,w140,w4,w5],0xa94b4ea4c0cc4eb4ea04e4ea94b4ea4f6e05ed4ea446ed4ea9c4eb4ea475e05ea3896e94ea406ed4ea9c4eb4ea476e05ea16f5e84ea436ed4ea35e15e94e84ea9c4eb4eaad4f4ea4a485ed4eab6e45ec5e94eac6e45ed5e84e),([w111,w23,w0,w2,w3,w1,w4,w5],0xac4eb4eac4eb4ea05ee4eab4eb5e94ea35e94ea35e94ea5a5e84ea505ea585ea594eaf4e45eaf4e45ea585ea594ead5e84ea0ecb4ea05ee4ea5a35e94ea7c1aa4ea1c5ca505eabda059ca15ea0a6),([w0,w2,w3,w1,w4,w51],0xa0c2cb4ea4c0c3ca91ce4ea380c94ea975ee4ea1c06e95ea0c1684ea905ee4ea1c36e95ea090ecd35e15e84ea0c73ca95cf4ea1c5c45ea5cb6e45ea5cc6e45e),([w23,w33,w0,w2,w3,w1,w4,w5],0xa4b4ea7b4ea7e4ea1c94ea494ea794ea1c84ea484ea784ea594ea1c45ea4f4ea57a594ead5e84ea1c5ca505ea85ea526ea7a03c45eaec1ca05ee4ea5a35e94ea16a7a16),([w240,w0,w2,w3,w1,w4,w5],0xa1c4b4ea1c7b4ea47f6ed4ea1cc4eb4ea475e05ea706ed4ea1cc4eb4ea476e05ea736ed4ea35e15e94e84ea1cc4eb4ea465e05ea785ed4eab6e45ec5e94eac6e45ed5e84ea4c0cc4eb4ea465e05ea785ed4ea38c5e94ea16d5e84ea7)]
noncomputable def s14_D7:=(BN (BN (BN (BN (BL s14_G7x0) (BN (BL s14_G7x1) (BL s14_G7x2))) (BL s14_G7x3)) (BN (BN (BL s14_G7x4) (BL s14_G7x5)) (BN (BL s14_G7x6) (BL s14_G7x7)))) (BN (BN (BN (BL s14_G7x8) (BL s14_G7x9)) (BN (BL s14_G7x10) (BL s14_G7x11))) (BN (BL s14_G7x12) (BN (BL s14_G7x13) (BN (BN (BL s14_G7x14) (BL s14_G7x15)) (BL s14_G7x16))))))
set_option maxHeartbeats 0 in theorem s14_C7x0 : K true s14_T s14_t 6 s14_D6 s14_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x1 : K true s14_T s14_t 6 s14_D6 s14_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x2 : K true s14_T s14_t 6 s14_D6 s14_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x3 : K true s14_T s14_t 6 s14_D6 s14_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x4 : K true s14_T s14_t 6 s14_D6 s14_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x5 : K true s14_T s14_t 6 s14_D6 s14_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x6 : K true s14_T s14_t 6 s14_D6 s14_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x7 : K true s14_T s14_t 6 s14_D6 s14_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x8 : K true s14_T s14_t 6 s14_D6 s14_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x9 : K true s14_T s14_t 6 s14_D6 s14_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x10 : K true s14_T s14_t 6 s14_D6 s14_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x11 : K true s14_T s14_t 6 s14_D6 s14_G7x11 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x12 : K true s14_T s14_t 6 s14_D6 s14_G7x12 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x13 : K true s14_T s14_t 6 s14_D6 s14_G7x13 = true := rfl
theorem s14_C7x14 : K true s14_T s14_t 6 s14_D6 s14_G7x14 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x15 : K true s14_T s14_t 6 s14_D6 s14_G7x15 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x16 : K true s14_T s14_t 6 s14_D6 s14_G7x16 = true := rfl
theorem s14_I7 : LevelNT true s14_T 7 s14_D7 := (LN (LN (LN (LN (LL s14_B s14_W s14_I6 s14_C7x0) (LN (LL s14_B s14_W s14_I6 s14_C7x1) (LL s14_B s14_W s14_I6 s14_C7x2))) (LL s14_B s14_W s14_I6 s14_C7x3)) (LN (LN (LL s14_B s14_W s14_I6 s14_C7x4) (LL s14_B s14_W s14_I6 s14_C7x5)) (LN (LL s14_B s14_W s14_I6 s14_C7x6) (LL s14_B s14_W s14_I6 s14_C7x7)))) (LN (LN (LN (LL s14_B s14_W s14_I6 s14_C7x8) (LL s14_B s14_W s14_I6 s14_C7x9)) (LN (LL s14_B s14_W s14_I6 s14_C7x10) (LL s14_B s14_W s14_I6 s14_C7x11))) (LN (LL s14_B s14_W s14_I6 s14_C7x12) (LN (LL s14_B s14_W s14_I6 s14_C7x13) (LN (LN (LL s14_B s14_W s14_I6 s14_C7x14) (LL s14_B s14_W s14_I6 s14_C7x15)) (LL s14_B s14_W s14_I6 s14_C7x16))))))
noncomputable def s14_G8x0:=[([w8,w0,w2,w3,w1,w4,w5],0xa5cc4eb4ea5cc4eb4ea000e05ee4ed4ea5c8b4ea896e94ea826e94ea5cc4eb4ea000ecce4e15e84ea0cc55e15e84ea0815e94ea3cf4e25ea3cf4e25ea3c45e25ea83ca3c45e25ea5ce6eb4ea000e375ee4ea03755ed4ea3ca0cc3d5e84ea8),([w12,w0,w2,w3,w1,w4,w5],0xa5c2cb4ea45c95eb4ea02c65ed4ea5cc4eb4ea02c65e94ea0ac455e35e94ea5cc4eb4ea02c65e84ea048c55e15e84ea0ac8c35e15e84ea5c3cc4ea2c3ca43c85ef4ea3c37ef4ea3c27ef4ea05cb4ea3ca0455ed4ea0ac35e94ea08c15e84ea2c),([w34,w0,w2,w3,w1,w4,w5],0xa91cc4ee4eb4ea1c06e55ec4eb4ea406e55e05ee4ea1c8b4e94ea48e4e94ea8755eadc1cc4eb4ea00d4e4e15e84ea00d755e15e84ea0815e94eadc2c4ef4ea4ea04265ef4ea4ea02745ea4ea8c5e94ea00d284ea4e16eadc1cc4eb4ea04375ee4ea8a7a00d3f5e84ea023c25ea4e),([w223,w0,w2,w3,w1,w4,w5],0xa4c0ca4c0ca6c1cd4ea84ca6c8e4ea1c855ea4c0ca6c05ee4ea1c55ed4ea807e66ea4c0ca6c5cf4ea1c5c45ea5c825ea5c25ea4ea8a6c0c75ea1c0cd4ea4ca00c684ea5c0ca4e),([w62,w0,w2,w3,w1,w4,w5],0xa6c2cb4ea6c4b4ea2c7d4ea6c9a2c86ee4ea406ed4ea6c9a2c57ee4ea436ed4ea0a0e10e35e15e84ea6c9a02ce4ef4ea485ed4ea0a0e4d94e25ea4ea010e4d84ea4e16ea6c4b4ea7a2ca04894ea04684ea043c45e),([w146,w0,w2,w3,w1,w4,w5],0xa4c0ca4c0ca6c7e4ea4c0ca6c75ee4ea706e95ea4c0ca6c05ee4ea736e95ea0f0ed0e35e15e84ea4c0ca6c5cf4ea5c745ea5c25ea4ea5c25ea4ea0cb4ea6c0ce4ea4ca080c94ea00c684ea5c0c45e),([w0,w2,w11,w3,w1,w4,w5],0xa6c2cb4ea6c495eb4ea2c05ee4ea6c8b4ea82ca4855e94ea6cc4eb4ea8a04346ed4ea2ca6cc4eb4ea2c05ee4ea06d455e15e84ea0815e94ea06d3f5e84ea6c2c4ef4ea022cf4ea04285e45ea4ea8c5e94ea023c25ea4ea06d284ea4e16e)]
noncomputable def s14_G8x1:=[([w222,w0,w2,w3,w1,w4,w5],0xa4c0ca4c0ca6c1cd4ea4c0ca6c75ee4ea1c55ed4ea4c6a6c6e4ea1c655ea617e56ea4c0ca6c5cf4ea1c5c45ea5c25ea4ea5c6a4ea6a6c0c05ea1c0cd4ea080c94ea4ca5c0c25e),([w0,w16,w2,w3,w1,w4,w5],0xa1c4b4ea1c7b4ea47e4ea1cc4eb4ea475ee4ea747e55ea1c615ea46e4ea7655ea6f5e15ea4c0c7d6ea4757ea6a08794ea7684ea1c5c4ea4ea5465ef4ea05745ea012e594e25ea4ea6f5e15ea073cc6e),([w33,w0,w2,w3,w1,w4,w5],0xa91cc4ee4eb4ea1c36e55ec4eb4ea436e55e05ee4eaec1cc4eb4ea0fc4e4e35e94ea0fc755e35e94ea1c6b4e84ea46e4e84ea7655ea0635e84eaec5c4ef4ea4ea05465ef4ea4ea05745ea4ea0fc594e25ea4ea6d5e84eaec1cc4eb4ea04105ee4ea6a0fc126e94ea7a053c25ea4e),([w0,w7,w2,w3,w1,w4,w5],0xa21e65ec4ee4eb4ea02dc4e95eb4ea01d05ee4ed4ea807e35ea08e4e35ea0855e35ea617e15ea06e4e15ea0655e15ea86a02d0c1c4eb4ea01d175ee4ea07155ed4ea6a8a11e2c4ef4ea4ea01d265ef4ea4ea0285e45ea4ea05825ea026a4ea023ce5ea4e),([w0,w14,w2,w3,w1,w4,w5],0xa6c2cb4ea6c495eb4ea2c76ee4ea6cc4eb4ea2c86ee4ea05d455e35e94ea6c6b4ea2c6a4655e84ea0635e84ea6cc4eb4ea6a04146ed4ea05d196e94ea2ca6c5c4ef4ea052cf4ea05485e45ea4ea05d594e25ea4ea6d5e84ea053c25ea4e),([w9,w0,w2,w3,w1,w4,w5],0xa5cc4eb4ea5cc4eb4ea0dd05ee4ed4ea5cc4eb4ea0ddbce4e35e94ea0bc55e35e94ea5c6b4ea6f5e84ea6f5e84ea0635e84ea3cf4ea4ea3cf4ea4ea3c45ea4ea3c45ea4ea3c6a5cd6eb4ea0dd105ee4ea07155ed4ea0bc1c5e94ea3ca6),([w0,w2,w18,w3,w1,w4,w5],0xa1c4b4ea1c7b4ea47e4ea1c835ea48e4ea8755ea4c0c7e6ea4786ea8a8794ea1cc4eb4ea405ee4ea706e55ea826e35ea07684ea1c2c4ea4ea4265ef4ea02745ea826e35ea073cb6ea062e284ea4e16e),([w0,w2,w3,w24,w1,w4,w5],0xa6c2cb4ea6c7b4ea2c7d4ea04c0c7a2c7e4ea2ca6c1ca2c75e05ea706ed4ea08796ea6c1ca2c76e05ea736ed4ea076b7ea0fd7d35e15e84ea6c1ca2c65e05ea785ed4ea073c45ea0fdad94e25ea4ea07dad84ea4e16e),([w0,w2,w3,w1,w4,w5,w42],0xa7a6c0c05ea4c0ca4ca4c0ca6c1ce4ea080c35ea4c0ca6c75ee4ea1c06e95ea00c615ea4c0ca6c05ee4ea1c36e95ea031ee0e35e15e84ea5c0ca4ea4c0ca6c5cf4ea1c5c45ea5c25ea4ea5c25ea4e),([w20,w0,w2,w3,w1,w4,w5],0xa45cb4ea5c7b4ea47e4ea5cc4eb4ea475ee4ea0785e94ea5cc4eb4ea405ee4ea0785e84ea08d3d35e15e84ea5c3cc4ea43c65ea73c85ea3c25ea4ea3c25ea4ea4c0c7b4ea47e4ea3ca087c5ea076d5ea73c45e),([w23,w0,w2,w3,w1,w4,w5],0xa5cc4eb4ea5cc4eb4ea446e85e05ee4ea5cc4eb4ea09c4e4e35e94ea09c735e94ea5cc4eb4ea047ce4e15e84ea07c715e84ea09c7c35e15e84ea3cf4e45ea3cf4e45ea73c85ea3cb6e45ea3cc6e45ea05cb4ea0405ee4ea3ca09c35e94ea07c15e84ea7)]
noncomputable def s14_D8:=(BN (BL s14_G8x0) (BL s14_G8x1))
set_option maxHeartbeats 0 in theorem s14_C8x0 : K true s14_T s14_t 7 s14_D7 s14_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C8x1 : K true s14_T s14_t 7 s14_D7 s14_G8x1 = true := rfl
theorem s14_I8 : LevelNT true s14_T 8 s14_D8 := (LN (LL s14_B s14_W s14_I7 s14_C8x0) (LL s14_B s14_W s14_I7 s14_C8x1))
noncomputable def s14_G9x0:=[([w0,w2,w3,w1,w4,w5],0xa6c4c65ec4eb4ea04cc4e95eb4ea02c05ee4ed4ea084c66eb4e94ea082ce4e35e94ea0855e35e94ea04c656eb4e84ea02c6e4e15e84ea0655e15e84ea08635e15e84ea5c3cc4ef4ea4ea02c3c65ef4ea4ea03c85e45ea4ea083c94e25ea4ea03c684ea4e16e)]
noncomputable def s14_D9:=(BL s14_G9x0)
theorem s14_C9x0 : K true s14_T s14_t 8 s14_D8 s14_G9x0 = true := rfl
theorem s14_I9 : LevelNT true s14_T 9 s14_D9 := (LL s14_B s14_W s14_I8 s14_C9x0)
theorem s14_L : LowN true s14_R s14_T 10 := lowSearchT s14_B s14_I9 47 (rfl)
def stop_T : Nat := 0xfca8eca0f8a8a8a0fca8cc80f8888880
def stop_R : List Nat := [0,1,2,3,4,5,6]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19),(5,10,42),(6,5,69)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xffffffffffffffff,10,[1,2,4,3,0,5])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s14_B s14_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def stop_t : Tabs := (1,0,stop_C.map (mkCut true stop_Z),RE,RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D9 : BTree StP := BL []
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := levelEmpty
noncomputable def stop_G10x0:=[([w0,w2,w3,w1,w4,w5,w6],0xa1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1)]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 53 (rfl)
def m1_T : Nat := 0xeaa8eaa8eaa8eaa8eaa8eaa8eaa8eaa8
def m1_R : List Nat := [0,1,2,3]
def m1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem m1_B : baseOK m1_T m1_R m1_E = true := rfl
def m1_Z : List SliceD := []
theorem m1_Y : ∀ s ∈ m1_Z, SliceN false m1_R m1_T s := by
  intro s hs; cases hs
def m1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m1_t : Tabs := (0,9,m1_C.map (mkCut false m1_Z),(RN (RN (RN (RN (RL (14,12)) (RL (3,10))) (RL (14,6))) (RN (RL (14,10)) (RL (5,4)))) (RN (RN (RL (3,1)) (RL (9,1))) (RN (RL (5,1)) (RL (3,2))))),(RN (RN (RN (RL (5,10,4,9,1,14)) (RL (3,12,10,5,1,14))) (RL (5,10,6,3,1,14))) (RN (RN (RL (3,12,2,9,1,14)) (RL (9,6,8,3,1,14))) (RL (3,12,6,5,1,14)))))
theorem m1_W : TabsP false m1_R m1_T m1_t := ⟨cutsGoodT m1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m1_D4 : BTree StP := BL []
theorem m1_I4 : LevelNT false m1_T 4 m1_D4 := levelEmpty
noncomputable def m1_G5x0:=[([w0,w2,w3,w1],0xa1c6543a0c6521a5c4321a4c695a3c1c4387a2c0c8217)]
noncomputable def m1_D5:=(BL m1_G5x0)
theorem m1_C5x0 : K false m1_T m1_t 4 m1_D4 m1_G5x0 = true := rfl
theorem m1_I5 : LevelNT false m1_T 5 m1_D5 := (LL m1_B m1_W m1_I4 m1_C5x0)
theorem m1_L : LowN false m1_R m1_T 6 := lowSearchT m1_B m1_I5 5 (rfl)
def m2_T : Nat := 0xeae8eaa8eae8eaa8eae8eaa8eae8eaa8
def m2_R : List Nat := [0,1,2,3,4]
def m2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,6,22)]
theorem m2_B : baseOK m2_T m2_R m2_E = true := rfl
def m2_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,6,[0,1,2,3])]
theorem m2_Y : ∀ s ∈ m2_Z, SliceN false m2_R m2_T s := by
  unfold m2_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m2_B m1_B m1_L rfl,by simp⟩
def m2_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m2_t : Tabs := (1,9,m2_C.map (mkCut false m2_Z),(RN (RN (RN (RN (RL (5,4)) (RL (9,1))) (RL (14,10))) (RN (RL (14,12)) (RL (14,6)))) (RN (RN (RL (3,2)) (RL (5,1))) (RN (RL (3,1)) (RL (3,10))))),(RN (RN (RN (RL (5,10,4,9,1,14)) (RL (3,12,10,5,1,14))) (RL (3,12,2,9,1,14))) (RN (RL (5,10,6,3,1,14)) (RL (3,12,6,5,1,14)))))
theorem m2_W : TabsP false m2_R m2_T m2_t := ⟨cutsGoodT m2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m2_D5 : BTree StP := BL []
theorem m2_I5 : LevelNT false m2_T 5 m2_D5 := levelEmpty
noncomputable def m2_G6x0:=[([w0,w2,w3,w1,w4],0xa1a1a1a1a1a1a1a5c0c98a4c3c7632a2c1c3542)]
noncomputable def m2_D6:=(BL m2_G6x0)
theorem m2_C6x0 : K false m2_T m2_t 5 m2_D5 m2_G6x0 = true := rfl
theorem m2_I6 : LevelNT false m2_T 6 m2_D6 := (LL m2_B m2_W m2_I5 m2_C6x0)
theorem m2_L : LowN false m2_R m2_T 7 := lowSearchT m2_B m2_I6 48 (rfl)
def m3_T : Nat := 0xeaa8c000eaa8c000eaa8c000eaa8c000
def m3_R : List Nat := [0,1,2,3,4]
def m3_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,10,14),(3,6,14),(4,3,19)]
theorem m3_B : baseOK m3_T m3_R m3_E = true := rfl
def m3_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3])]
theorem m3_Y : ∀ s ∈ m3_Z, SliceN false m3_R m3_T s := by
  unfold m3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) m3_B m1_B m1_L rfl,by simp⟩
def m3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m3_t : Tabs := (1,6,m3_C.map (mkCut false m3_Z),(RN (RN (RN (RL (21,20)) (RL (14,7))) (RL (14,13))) (RN (RN (RL (19,18)) (RL (19,26))) (RL (14,11)))),(RN (RN (RL (14,17,10,21,6,25)) (RL (14,17,12,19,10,21))) (RL (14,17,12,19,6,25))))
theorem m3_W : TabsP false m3_R m3_T m3_t := ⟨cutsGoodT m3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m3_D5 : BTree StP := BL []
theorem m3_I5 : LevelNT false m3_T 5 m3_D5 := levelEmpty
noncomputable def m3_G6x0:=[([w0,w2,w3,w1,w4],0xa1a1a1a1a1a1a1a0c76a9532a8342)]
noncomputable def m3_D6:=(BL m3_G6x0)
theorem m3_C6x0 : K false m3_T m3_t 5 m3_D5 m3_G6x0 = true := rfl
theorem m3_I6 : LevelNT false m3_T 6 m3_D6 := (LL m3_B m3_W m3_I5 m3_C6x0)
theorem m3_L : LowN false m3_R m3_T 7 := lowSearchT m3_B m3_I6 48 (rfl)
def m4_T : Nat := 0xeae8ea00eae8ea00eae8ea00eae8ea00
def m4_R : List Nat := [0,1,2,3,4]
def m4_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,3,19)]
theorem m4_B : baseOK m4_T m4_R m4_E = true := rfl
def m4_Z : List SliceD := []
theorem m4_Y : ∀ s ∈ m4_Z, SliceN false m4_R m4_T s := by
  intro s hs; cases hs
def m4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m4_t : Tabs := (0,14,m4_C.map (mkCut false m4_Z),(RN (RN (RN (RN (RL (14,12)) (RL (19,18))) (RN (RL (14,6)) (RL (21,5)))) (RN (RN (RL (14,10)) (RL (9,10))) (RL (22,6)))) (RN (RN (RN (RL (19,17)) (RL (19,3))) (RN (RL (9,1)) (RL (9,17)))) (RN (RN (RL (21,17)) (RL (9,12))) (RL (9,8))))),(RL (14,17,12,19,10,21)))
theorem m4_W : TabsP false m4_R m4_T m4_t := ⟨cutsGoodT m4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m4_D4 : BTree StP := BL []
theorem m4_I4 : LevelNT false m4_T 4 m4_D4 := levelEmpty
noncomputable def m4_G5x0:=[([w0,w2,w3,w1,w4],0xa5c4ca0c743a6543a3c721a6521a4321a0c798a6958a42c3a21c1)]
noncomputable def m4_D5:=(BL m4_G5x0)
theorem m4_C5x0 : K false m4_T m4_t 4 m4_D4 m4_G5x0 = true := rfl
theorem m4_I5 : LevelNT false m4_T 5 m4_D5 := (LL m4_B m4_W m4_I4 m4_C5x0)
theorem m4_L : LowN false m4_R m4_T 6 := lowSearchT m4_B m4_I5 48 (rfl)
def m5_T : Nat := 0xeee0eac0eee0eac0eee0eac0eee0eac0
def m5_R : List Nat := [0,1,2,3,4]
def m5_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21)]
theorem m5_B : baseOK m5_T m5_R m5_E = true := rfl
def m5_Z : List SliceD := []
theorem m5_Y : ∀ s ∈ m5_Z, SliceN false m5_R m5_T s := by
  intro s hs; cases hs
def m5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m5_t : Tabs := (0,16,m5_C.map (mkCut false m5_Z),(RN (RN (RN (RN (RL (26,10)) (RL (21,20))) (RN (RL (9,1)) (RL (6,3)))) (RN (RN (RL (6,4)) (RL (6,5))) (RN (RL (9,8)) (RL (6,10))))) (RN (RN (RN (RL (21,5)) (RL (21,17))) (RN (RL (26,24)) (RL (9,12)))) (RN (RN (RL (26,18)) (RL (9,10))) (RN (RL (6,2)) (RL (9,5)))))),(RN (RN (RL (21,10,20,9,17,6)) (RL (21,10,17,6,5,26))) (RN (RL (26,5,24,6,18,9)) (RL (21,10,20,9,5,26)))))
theorem m5_W : TabsP false m5_R m5_T m5_t := ⟨cutsGoodT m5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m5_D5 : BTree StP := BL []
theorem m5_I5 : LevelNT false m5_T 5 m5_D5 := levelEmpty
noncomputable def m5_G6x0:=[([w0,w2,w3,w1,w4],0xa7c2154a8c0c218aac6c5ca7c6213a7c6543aac60c83a8c2197a9c5497a8c4c3ca9c2c1c)]
noncomputable def m5_D6:=(BL m5_G6x0)
theorem m5_C6x0 : K false m5_T m5_t 5 m5_D5 m5_G6x0 = true := rfl
theorem m5_I6 : LevelNT false m5_T 6 m5_D6 := (LL m5_B m5_W m5_I5 m5_C6x0)
theorem m5_L : LowN false m5_R m5_T 7 := lowSearchT m5_B m5_I6 48 (rfl)
def m6_T : Nat := 0xa8808880a8808880a8808880a8808880
def m6_R : List Nat := [0,1,2,3,4]
def m6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,13,29)]
theorem m6_B : baseOK m6_T m6_R m6_E = true := rfl
def m6_Z : List SliceD := []
theorem m6_Y : ∀ s ∈ m6_Z, SliceN false m6_R m6_T s := by
  intro s hs; cases hs
def m6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m6_t : Tabs := (0,10,m6_C.map (mkCut false m6_Z),(RN (RN (RN (RN (RL (29,28)) (RL (7,6))) (RL (29,21))) (RN (RL (29,25)) (RL (11,10)))) (RN (RN (RN (RL (7,5)) (RL (7,21))) (RL (11,3))) (RN (RL (7,3)) (RL (11,9))))),(RN (RN (RL (7,25,5,11,3,29)) (RL (11,21,9,7,3,29))) (RL (7,25,21,11,3,29))))
theorem m6_W : TabsP false m6_R m6_T m6_t := ⟨cutsGoodT m6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m6_D4 : BTree StP := BL []
theorem m6_I4 : LevelNT false m6_T 4 m6_D4 := levelEmpty
noncomputable def m6_G5x0:=[([w0,w2,w3,w1,w4],0xa1c65a3c43a6543a2c0ca6582a4382a1c71a1c91a1c71a1c21)]
noncomputable def m6_D5:=(BL m6_G5x0)
theorem m6_C5x0 : K false m6_T m6_t 4 m6_D4 m6_G5x0 = true := rfl
theorem m6_I5 : LevelNT false m6_T 5 m6_D5 := (LL m6_B m6_W m6_I4 m6_C5x0)
theorem m6_L : LowN false m6_R m6_T 6 := lowSearchT m6_B m6_I5 48 (rfl)
def m7_T : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def m7_R : List Nat := [0,1,2,3]
def m7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem m7_B : baseOK m7_T m7_R m7_E = true := rfl
def m7_Z : List SliceD := []
theorem m7_Y : ∀ s ∈ m7_Z, SliceN false m7_R m7_T s := by
  intro s hs; cases hs
def m7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m7_t : Tabs := (0,7,m7_C.map (mkCut false m7_Z),(RN (RN (RN (RL (14,12)) (RL (5,4))) (RN (RL (14,10)) (RL (3,10)))) (RN (RN (RL (3,1)) (RL (3,2))) (RL (5,1)))),(RN (RL (3,12,10,5,1,14)) (RL (5,10,4,3,1,14))))
theorem m7_W : TabsP false m7_R m7_T m7_t := ⟨cutsGoodT m7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m7_D3 : BTree StP := BL []
theorem m7_I3 : LevelNT false m7_T 3 m7_D3 := levelEmpty
noncomputable def m7_G4x0:=[([w0,w2,w3,w1],0xa843a921a4321a87a4365a6215)]
noncomputable def m7_D4:=(BL m7_G4x0)
theorem m7_C4x0 : K false m7_T m7_t 3 m7_D3 m7_G4x0 = true := rfl
theorem m7_I4 : LevelNT false m7_T 4 m7_D4 := (LL m7_B m7_W m7_I3 m7_C4x0)
theorem m7_L : LowN false m7_R m7_T 5 := lowSearchT m7_B m7_I4 5 (rfl)
def m8_T : Nat := 0xeeeaeac8eeeaeac8eeeaeac8eeeaeac8
def m8_R : List Nat := [0,1,2,3,4]
def m8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem m8_B : baseOK m8_T m8_R m8_E = true := rfl
def m8_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,1,3,4])]
theorem m8_Y : ∀ s ∈ m8_Z, SliceN false m8_R m8_T s := by
  unfold m8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m8_B m1_B m1_L rfl,by simp⟩
def m8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m8_t : Tabs := (1,4,m8_C.map (mkCut false m8_Z),(RN (RN (RL (6,4)) (RL (3,1))) (RN (RL (9,8)) (RL (3,2)))),(RN (RL (9,18,8,17,1,26)) (RL (9,18,10,3,1,26))))
theorem m8_W : TabsP false m8_R m8_T m8_t := ⟨cutsGoodT m8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m8_D5 : BTree StP := BL []
theorem m8_I5 : LevelNT false m8_T 5 m8_D5 := levelEmpty
noncomputable def m8_G6x0:=[([w0,w2,w3,w1,w4],0xa1a1a1a1a1a1a1a1a1a765432)]
noncomputable def m8_D6:=(BL m8_G6x0)
theorem m8_C6x0 : K false m8_T m8_t 5 m8_D5 m8_G6x0 = true := rfl
theorem m8_I6 : LevelNT false m8_T 6 m8_D6 := (LL m8_B m8_W m8_I5 m8_C6x0)
theorem m8_L : LowN false m8_R m8_T 7 := lowSearchT m8_B m8_I6 48 (rfl)
def m9_T : Nat := 0xeae8ea00eaa8c000eae8ea00eaa8c000
def m9_R : List Nat := [0,1,2,3,4,5]
def m9_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,10,14),(3,6,14),(4,3,19),(5,9,41)]
theorem m9_B : baseOK m9_T m9_R m9_E = true := rfl
def m9_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,7,[0,1,2,3,5]),(0xffffffff00000000ffffffff,7,[0,1,2,3,4]),(0xffffffff00000000ffffffff00000000,6,[0,1,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[0,1,3,4,5]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[4,0,1,2,5]),(0xcccccccccccccccccccccccccccccccc,7,[0,2,3,4,5]),(0xff000000ff000000ff000000ff0000,5,[0,1,2,5]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[4,3,5,1,2]),(0xaaaaaaaa00000000aaaaaaaa,6,[4,1,2,3]),(0xffff000000000000ffff0000,6,[0,1,2,3])]
theorem m9_Y : ∀ s ∈ m9_Z, SliceN false m9_R m9_T s := by
  unfold m9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) m9_B m2_B m2_L rfl,mkSlice (w:=0) m9_B m3_B m3_L rfl,mkSlice (w:=32) m9_B m4_B m4_L rfl,mkSlice (w:=4) m9_B m5_B m5_L rfl,mkSlice (w:=0) m9_B m6_B m6_L rfl,mkSlice (w:=2) m9_B m5_B m5_L rfl,mkSlice (w:=16) m9_B m7_B m7_L rfl,mkSlice (w:=1) m9_B m8_B m8_L rfl,mkSlice (w:=1) m9_B m1_B m1_L rfl,mkSlice (w:=16) m9_B m1_B m1_L rfl,by simp⟩
def m9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (6,[])) (RL (1,[(0,0,4)]))) (RL (0,[]))) (RN (RN (RL (2,[])) (RL (8,[]))) (RL (1,[])))) (RN (RN (RN (RL (4,[])) (RL (0,[(1,0,4)]))) (RL (5,[]))) (RN (RN (RL (3,[])) (RL (9,[]))) (RL (7,[])))))
def m9_t : Tabs := (12,49,m9_C.map (mkCut false m9_Z),(RN (RN (RN (RN (RN (RN (RL (41,9)) (RL (19,22))) (RN (RL (19,26)) (RL (21,7)))) (RN (RN (RL (54,38)) (RL (41,39))) (RL (25,9)))) (RN (RN (RN (RL (14,10)) (RL (41,42))) (RL (14,44))) (RN (RN (RL (19,18)) (RL (54,39))) (RL (21,22))))) (RN (RN (RN (RN (RL (21,20)) (RL (19,50))) (RL (14,11))) (RN (RN (RL (21,17)) (RL (21,28))) (RL (14,22)))) (RN (RN (RN (RL (19,3)) (RL (41,13))) (RL (19,7))) (RN (RN (RL (14,7)) (RL (21,52))) (RL (19,49)))))) (RN (RN (RN (RN (RN (RL (54,22)) (RL (41,37))) (RL (14,13))) (RN (RN (RL (19,17)) (RL (25,49))) (RL (54,50)))) (RN (RN (RN (RL (41,40)) (RL (21,37))) (RL (14,42))) (RN (RN (RL (14,38)) (RL (41,58))) (RL (19,35))))) (RN (RN (RN (RN (RL (14,12)) (RL (41,44))) (RL (19,11))) (RN (RN (RL (14,6)) (RL (41,56))) (RL (41,35)))) (RN (RN (RN (RL (25,17)) (RL (41,11))) (RL (54,52))) (RN (RN (RL (21,5)) (RL (41,60))) (RL (21,49))))))),(RN (RN (RN (RN (RN (RL (25,7,17,14,9,19)) (RL (41,22,35,14,9,54))) (RL (25,35,49,41,9,19))) (RN (RL (14,17,10,21,6,25)) (RL (21,42,52,41,17,14)))) (RN (RN (RL (21,11,17,14,5,19)) (RL (41,22,33,14,9,54))) (RN (RL (19,13,17,14,3,21)) (RL (14,17,10,21,7,25))))) (RN (RN (RN (RN (RL (41,22,40,21,9,54)) (RL (41,22,17,14,9,54))) (RL (19,52,50,21,17,54))) (RN (RL (41,22,40,19,9,54)) (RL (25,22,24,19,17,14)))) (RN (RN (RL (14,17,12,19,10,21)) (RL (54,9,38,25,22,41))) (RN (RL (14,17,12,19,6,25)) (RL (41,22,37,14,9,54)))))))
theorem m9_W : TabsP false m9_R m9_T m9_t := ⟨cutsGoodT m9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m9_D5 : BTree StP := BL []
theorem m9_I5 : LevelNT false m9_T 5 m9_D5 := levelEmpty
noncomputable def m9_G6x0:=[([w0,w2,w3,w75,w4,w5],0xa4cbc3c9ca734c3ca56deca8d4c3cacd9d7ca4cdac7ca7d4c3cabdcc9c6ca6accc6ca41ecc6ca4c8cfc3cabc8cfc9ca23deca30e5da8cfc4d),([w0,w2,w3,w49,w4,w5],0xa2d4cbc3ca34c3ceca26dbceca8d4c3ca6ddcbc7ca4acdc7ca7d4c3caad2dbc6ca2adac6ca51edc6ca4c8c3c5ca2dbc8c5ca23dec5ca3d5d5ca3d4d5c)]
noncomputable def m9_D6:=(BL m9_G6x0)
theorem m9_C6x0 : K false m9_T m9_t 5 m9_D5 m9_G6x0 = true := rfl
theorem m9_I6 : LevelNT false m9_T 6 m9_D6 := (LL m9_B m9_W m9_I5 m9_C6x0)
noncomputable def m9_G7x0:=[([w0,w2,w3,w1,w41,w4,w5],0xa16da734c3ca1bca1c0ea1acbcaa8d4c3ca16da91ecd7caf1e17ca7d4c3ca1bda61e6ad6caf1e16cadccc7c6ca4c8c3d3ca1bca1a1acad0e3d5da8c3d4d),([w63,w0,w2,w3,w1,w4,w5],0xa4cbc3c9ca0d4c3ca6daceca8d4c3cacd9d7cacdacec7ca7d4c3cabdcc9c6caacccec6ca41ecc6ca4c8cfc3cabc8cfc9ca3d1da30e5da8cfc4da41e73aa091e2aa41e66ca),([w12,w0,w2,w11,w3,w1,w5],0xa10d3ca8d4c3ca1acec7ca94cbc3caa1eddaa7d4c3caacccec6ca41ecc6ca71eadbc6ca41e4c3ca18c1da60e5da821ebca70e4dab1e00ea6dacecab1e47ca84bc9cabdcc9c6ca),([w0,w2,w3,w1,w4,w85],0xa19ca53a16da33ca19ca2eca33ca12da2eca51edccc7c6ca34ca1bca21da91e61e5dfc5ca61efc4d5c),([w0,w2,w3,w1,w4,w36],0xa83a23a0cbca33cab1e00edcbc7cad1eacdcec7ca33ca81e80eccbc6ca02eacccec6ca52edccc7c6ca53a71e00e50ebc8ca71e50e8c1dab1e11e8c5da81e50e8c4d),([w0,w2,w101,w3,w1,w4,w5],0xa33caa1e3aca0d6daca33cad1e9daa1e0ddca33ca71e5bc9ca740dacaa33ca2dcc9c6ca0daccc6cac1ecc6cac1e6ccaa1e35cabc8c9c5ca0dac3daa1efc5ca71e8d0eafc4d5c),([w0,w2,w3,w1,w50,w4,w5],0xa19ca51e73a19caa1e13ca16daa8d4c3ca19ca1a1dda7d4c3ca1bda61e6cc6ca1dda51ecc6ca4c8c3c5caa1e18caa1e8fca41e13da5dfc5cafc4d5c),([w0,w2,w3,w1,w40,w4,w5],0xa4cbc3c9ca734c3ca91e59ca40e4c3c1da91e6daa8d4c3cacd9d7ca41e4cd7cacd40e7ca7d4c3ca2dcc9c6ca41e6cc6ca40ecc1d6ca91ecc6ca4c8cfc3cabc8cfc9ca243da3d1da30e5da8cfc4d)]
noncomputable def m9_G7x1:=[([w44,w0,w2,w3,w1,w4,w5],0xa4cbc3c9ca0d4c3ca6daceca8d4c3cadc9d7caacdcec7ca7d4c3ca2dcc9c6caacccec6cadccc7c6ca4c8c3c5cabc8c9c5ca3d1da5dfc5cafc4d5ca71e33ca71e9da71e1daaa),([w55,w0,w2,w3,w1,w4,w5],0xa2d4cbc3ca0d4c3cabdacbceca8d4c3cabddcbc7caacdcec7ca7d4c3caad2dbc6caadacec6ca51edc6ca4c8c3c5ca2dbc8c5ca8c1d5ca8c5d5cafd4da81e33caa061e81e2a81e47caa),([w0,w94,w2,w3,w1,w4,w5],0xa33ca61e3aca0d6daca33cadc9d7ca0dacdc7ca33ca02e2d9ca61e0dccac1ecc7ca33ca71e5bc9ca670dacac1e4dcaa61e35cabc8c9c5ca0dac3da5dfc5ca61efc5ca71e83d),([w9,w0,w7,w3,w1,w4,w5],0xa4cbc3c9ca0d4c3ca6daceca20e4c3ca41edc9ca51edceca7d4c3caad9d6caadacec6caa4c8c3c5cabc8c9c5ca8c1d5ca41e8c5cafd4da10ea0ea51ebc9ca51e1da41e4cca41e46ca),([w0,w2,w3,w1,w53,w4,w5],0xa4cbc3c9ca71e73a71e59ca0d4c3cadd6daa8d4c3cadc9d7ca64dc7cab0edc7ca7d4c3ca2dcc9c6ca64cc6cab0ecc6cadccc7c6ca4c8c3c5cabc8c9c5ca71e85ca3d1da5dfc5cafc4d5c),([w8,w0,w7,w2,w1,w4,w5],0xa4cbc3c9ca0d4c3ca6daceca10e4c3ca91e2d9ca91ecceca8d4c3cacd9d7cacdacec7caa4c8cfc3cabc8cfc9ca3d1da41e8cfca30e5da90e20ea41edc9ca91e1da41e6cca41e67ca),([w0,w7,w2,w11,w1,w4,w5],0xa00e4c3ca0d4c3ca6daceca20e4c3caa51edda10e4c3ca51ebd9ca51ecceca41e6cca8d4c3ca59d7ca1acec7ca65dc7caa4c8c3c5ca41e8c5ca3d1da41efc5ca41efc5cafd5d),([w12,w0,w2,w3,w1,w4,w36],0xa71e85a1ac3ceca0cbcadc4c3c7cab1ebc7caacdcec7cacc4c3c6ca81ebc6caacccec6cadccc7c6ca0caf0ee0ea71e1da60e5da70e4daaa71eacecab1edc7ca81ecc6ca),([w12,w0,w14,w2,w3,w1,w5],0xa10d3ca8d4c3caacdcec7ca7d4c3ca1acec6cae1edc6ca94cbc3ca61edda71ecdbc7caa81e4c3ca18c1da60e5da70e4da801ebca81e80ea1bdacecabd2ddc7ca81e66ca862dbca),([w0,w2,w3,w1,w43,w4,w5],0xa4cbc3c9ca71e34c3ca51ebc9caed4c3c1da51e6daa8d4c3cadc9d7ca41e4dc7caeddc1d7ca7d4c3caad2d9c6ca41e2ad6caaded6ca51edc6ca4c8c3c5cabc8c9c5ca61e25ca3d1da3d5d5ca3d4d5c),([w0,w7,w14,w3,w1,w4,w5],0xa80e4c3ca0d4c3cabd2daceca20e4c3ca51ebddca51edceca10e4c3caa51edda51e4cca7d4c3ca531e6ca1acec6caa54cc6ca4c8c3c5cae1e8c5ca3d1da91edcfca51ecc5cafd4d),([w0,w2,w3,w1,w46,w4,w5],0xa12da61e73a12da61e13ca16daa8d4c3ca16da51e4dca1dda7d4c3ca12da1a1dda51edc6ca4c8c3c5ca61e18ca61e85ca61e3da5dfc5cafc4d5c),([w0,w71,w2,w3,w1,w4,w5],0xa00e4c3ca0d4c3ca6daceca8d4c3cadc9d7caacdcec7ca7d4c3ca2dcc9c6caacccec6cadccc7c6ca734c3caa71eddaaa4c8c3c5ca71e8c5ca3d1da5dfc5cafc4d5ca71e85c)]
noncomputable def m9_D7:=(BN (BL m9_G7x0) (BL m9_G7x1))
set_option maxHeartbeats 0 in theorem m9_C7x0 : K false m9_T m9_t 6 m9_D6 m9_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem m9_C7x1 : K false m9_T m9_t 6 m9_D6 m9_G7x1 = true := rfl
theorem m9_I7 : LevelNT false m9_T 7 m9_D7 := (LN (LL m9_B m9_W m9_I6 m9_C7x0) (LL m9_B m9_W m9_I6 m9_C7x1))
noncomputable def m9_G8x0:=[([w0,w16,w2,w3,w1,w4,w5],0xa19ca2eda2acad1e8d4c3ca19ca240ea6cca12da6a6cca23a0ea52aa24aa61e4c8c3c5ca1bca2aca91e61e5dfc5ca6ada82),([w0,w7,w2,w3,w1,w4,w5],0xa12e4cbc3c9cac1e41e0d4c3ca51e6daceca4dca049ca4dca6cca062da6cca6a41e734c3ca051e59da051e2acecaaa41e4c8c3c5cae1ebc8c9c5caf1e3d1da04fca065ca041e8fd),([w0,w14,w2,w3,w1,w4,w5],0xa52da02e10d3ca52da12e8d4c3ca5bda51eacdcec7ca66ca5a16aca06dca81e734c3caa051e2dda051e4cd7caa81e4c8c3c5ca058ca22e13d1dae1e5dfc5ca66ca081e8fc5c),([w8,w0,w2,w3,w1,w4,w5],0xab1e4cbc3c9caa1e0d4c3ca91e6daceca47ca47ca4cda41e7d4c3ca91e2dcc9c6ca91eacccec6ca04cca41e4c8cfc3cab1ebc8cfc9caa1e3d1da4a41e8cfc4da41e7390ea091e59da091e21daa041e64da),([w12,w0,w2,w3,w1,w4,w5],0xa953ca71e10d3ca5bcab1e8d4c3ca057ca32e1acec7ca81e7d4c3ca056ca42e1acec6cae1edccc7c6ca984ca5a81eca88ca88ca071e733caa071e2aceca0b1e4dc7ca081e6cc6ca),([w9,w0,w2,w3,w1,w4,w5],0xa81e4cbc3c9ca61e0d4c3ca51e6daceca41e8d4c3ca51edc9d7ca51eacdcec7ca81e7d4c3ca81ead2d9c6ca61eadacec6ca041edc7c6ca81e4c8c3c5ca81ebc8c9c5ca61e8c1d5ca41e8c5d5ca81efd4da81e73a0ea081e5bc9ca061e21da041e45daa),([w0,w2,w18,w3,w1,w4,w5],0xa19ca2eda2aca4dca19ca4a2390ea52aaac1e7d4c3ca12da2eda4dca62aa1e4c8c3c5ca1bca2aca4cda82aa1e51efc4d5c),([w0,w2,w3,w24,w1,w4,w5],0xa59ca20da5a023aaaa1e8d4c3ca59ca2eca24a61e7d4c3ca52da2eca62a51edccc7c6ca71e4c8c3c5ca5bca21da82a91e61e5dfc5ca61efc4d5c),([w0,w2,w3,w1,w4,w5,w42],0xaa2c9ca73aa7a1c0e0d6da03dca73ad1e19d7caa1eed0ddc7ca03cca73a02e12d9c6ca61eedcc6cac1edccc7c6ca1c5ca73a71ebc8c9c5ca71eed0d3daa1e5dfc5ca61efc4d5c),([w0,w2,w11,w3,w1,w4,w5],0xa59cad1e10d3ca59ca47ca5a14aca41e734c3caa051e2ddaa41e7d4c3ca5bda51eacccec6ca04cca041e6ad6ca41e4c8c3c5ca058ca41e13d1da47ca041e8fc5ca41efc4d5c),([w20,w0,w2,w3,w1,w4,w5],0xa19ca20da16daa1e8d4c3ca19ca2eca61e7d4c3ca12da2ecaf1edccc7c6ca71e50e4c3ca1bca21daa1e5dfc5ca61efc4d5ca233ca52aa24a62a)]
noncomputable def m9_D8:=(BL m9_G8x0)
set_option maxHeartbeats 0 in theorem m9_C8x0 : K false m9_T m9_t 7 m9_D7 m9_G8x0 = true := rfl
theorem m9_I8 : LevelNT false m9_T 8 m9_D8 := (LL m9_B m9_W m9_I7 m9_C8x0)
noncomputable def m9_G9x0:=[([w0,w2,w3,w1,w4,w5],0xa75bc3ca070d4c3ca056deca748d3ca059d7ca04acdc7ca677d3ca052d9c6ca06accc6ca06dccc6ca874c8ca08bc8c5ca083deca045dfca064d5c)]
noncomputable def m9_D9:=(BL m9_G9x0)
theorem m9_C9x0 : K false m9_T m9_t 8 m9_D8 m9_G9x0 = true := rfl
theorem m9_I9 : LevelNT false m9_T 9 m9_D9 := (LL m9_B m9_W m9_I8 m9_C9x0)
theorem m9_L : LowN false m9_R m9_T 10 := lowSearchT m9_B m9_I9 47 (rfl)
def m10_T : Nat := 0xeaa8c888eaa8c888eaa8c888eaa8c888
def m10_R : List Nat := [0,1,2,3,4]
def m10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21)]
theorem m10_B : baseOK m10_T m10_R m10_E = true := rfl
def m10_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3])]
theorem m10_Y : ∀ s ∈ m10_Z, SliceN false m10_R m10_T s := by
  unfold m10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) m10_B m1_B m1_L rfl,by simp⟩
def m10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m10_t : Tabs := (1,9,m10_C.map (mkCut false m10_Z),(RN (RN (RN (RN (RL (21,20)) (RL (25,17))) (RL (14,10))) (RN (RL (14,12)) (RL (14,6)))) (RN (RN (RL (3,2)) (RL (21,17))) (RN (RL (3,1)) (RL (3,10))))),(RN (RN (RL (14,17,10,21,6,25)) (RL (3,28,6,21,1,14))) (RN (RL (3,28,2,25,1,14)) (RL (3,28,10,21,1,14)))))
theorem m10_W : TabsP false m10_R m10_T m10_t := ⟨cutsGoodT m10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m10_D5 : BTree StP := BL []
theorem m10_I5 : LevelNT false m10_T 5 m10_D5 := levelEmpty
noncomputable def m10_G6x0:=[([w0,w2,w3,w1,w4],0xa1a1a1a1a1a1a1a4c0c98a3c2c7632a1c3524)]
noncomputable def m10_D6:=(BL m10_G6x0)
theorem m10_C6x0 : K false m10_T m10_t 5 m10_D5 m10_G6x0 = true := rfl
theorem m10_I6 : LevelNT false m10_T 6 m10_D6 := (LL m10_B m10_W m10_I5 m10_C6x0)
theorem m10_L : LowN false m10_R m10_T 7 := lowSearchT m10_B m10_I6 48 (rfl)
def m11_T : Nat := 0xeee0eac0ece0c8c0eee0eac0ece0c8c0
def m11_R : List Nat := [0,1,2,3,4,5]
def m11_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,5,21),(5,9,41)]
theorem m11_B : baseOK m11_T m11_R m11_E = true := rfl
def m11_Z : List SliceD := [(0xffffffff00000000ffffffff00000000,7,[0,1,2,3,4]),(0xffffffff00000000ffffffff,7,[1,2,0,4,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,7,[1,0,5,2,4])]
theorem m11_Y : ∀ s ∈ m11_Z, SliceN false m11_R m11_T s := by
  unfold m11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=32) m11_B m5_B m5_L rfl,mkSlice (w:=0) m11_B m10_B m10_L rfl,mkSlice (w:=8) m11_B m8_B m8_L rfl,by simp⟩
def m11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def m11_t : Tabs := (3,39,m11_C.map (mkCut false m11_Z),(RN (RN (RN (RN (RN (RN (RL (26,18)) (RL (11,13))) (RL (21,37))) (RN (RL (6,2)) (RL (21,25)))) (RN (RN (RN (RL (11,25)) (RL (21,3))) (RL (6,18))) (RN (RL (6,5)) (RL (21,13))))) (RN (RN (RN (RN (RL (21,20)) (RL (6,35))) (RL (6,34))) (RN (RL (6,4)) (RL (11,10)))) (RN (RN (RN (RL (11,3)) (RL (21,49))) (RL (6,20))) (RN (RL (41,25)) (RL (6,37)))))) (RN (RN (RN (RN (RN (RL (41,42)) (RL (21,19))) (RL (6,10))) (RN (RL (21,17)) (RL (41,44)))) (RN (RN (RN (RL (26,10)) (RL (26,56))) (RL (41,56))) (RN (RL (41,13)) (RL (26,42))))) (RN (RN (RN (RN (RL (21,5)) (RL (6,50))) (RL (6,36))) (RN (RL (6,3)) (RL (41,9)))) (RN (RN (RL (41,33)) (RL (26,24))) (RN (RL (41,37)) (RL (6,52))))))),(RN (RN (RN (RN (RN (RL (11,37,13,6,3,41)) (RL (21,10,20,11,19,6))) (RL (6,25,4,26,2,21))) (RN (RL (26,37,56,6,18,41)) (RL (6,25,20,11,18,21)))) (RN (RN (RL (11,56,10,41,9,26)) (RL (21,10,17,6,5,26))) (RN (RL (21,42,20,41,5,26)) (RL (6,25,4,11,3,21))))) (RN (RN (RN (RL (6,25,4,11,2,21)) (RL (6,25,5,11,2,21))) (RN (RL (21,10,20,41,17,6)) (RL (21,10,20,41,3,6)))) (RN (RN (RL (6,25,20,11,2,21)) (RL (11,28,10,21,9,26))) (RN (RL (11,44,10,41,9,6)) (RL (21,42,20,41,17,6)))))))
theorem m11_W : TabsP false m11_R m11_T m11_t := ⟨cutsGoodT m11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m11_D5 : BTree StP := BL []
theorem m11_I5 : LevelNT false m11_T 5 m11_D5 := levelEmpty
noncomputable def m11_G6x0:=[([w0,w2,w80,w1,w4,w5],0xa8cacaa0e1c4a970c4a17c2ca3c972ca9cbcab0e8da897a1c86c4a3c86c2ca10e4d5afc97aa0e0c4a10e5ca56c),([w2,w95,w3,w1,w4,w5],0xa8caca30e1c4a970c4acd7ca3c975ca2d9ca10e21a9576a30c46a10e56a50e8da897a1c86c4a3c86c5ca1d56c),([w2,w98,w3,w1,w4,w5],0xa8caca20e1c4a6d0c4a7ccca10e72ca9cbca20e21a20e56a20e36a55c6a60edca40e8a1c844ca3c82c4ca56c),([w0,w2,w3,w1,w109,w5],0xa218ca30e1c4a370c4add7ca30e97a2d9ca70e9da897a0d1c84a0dec3c8ac0e5d6a9576a50c46aec3c56a1d85),([w0,w2,w131,w3,w1,w5],0xa20e1c4a7ccca9cbca18c7a970c4a3c972cab0edca1c844ca3c82c4ca897a20e4d5a20e0c4a3d5ca20e57a56c),([w0,w2,w3,w45,w1,w5],0xa80e1c4a10e21a370c4a7ccca9cbcaec97a70edca1c844ca0d97abd84ca10e56a50c46a9576a55c6a56c),([w0,w2,w3,w1,w65,w5],0xa8caca20e1c4a1c974a7ccca975ca9cbcae0edca8974ca1c844caed84ca20e56a9576a50c46a55c6a56c),([w0,w2,w96,w3,w4,w5],0xa8caca7ccca3c972ca20e14a970c4a9cbca60edca897a3c82c4ca1c844ca20e56a9576a55c6a50c46a56c),([w0,w2,w3,w104,w4,w5],0xa8caca20e21a36d4a7ccca10e72ca2d9ca50edca40e8a1c844ca3c82c4ca20e5d6a20efca3fc0c6afc5c6a10e6c6),([w0,w2,w99,w1,w4,w5],0xa7d8ca30e1c4a30e0c4a30e21a30e3c2ca30e32ca60e9da40e8a0d1c84a0d3c82ca40e56a40e56a50c46a55c6a1d85),([w0,w73,w2,w3,w1,w4,w5],0xaaca1c4a0c4a7caeca9ca50ea8a1c4aec8a21a30e7a30caec3caa56a56a0c6a56a5a10e),([w0,w2,w132,w3,w1,w4,w5],0xa8ca1c4a0c4acca3c2cabca21a20e9a31ca30e2ca50ea8a1c4a82caa4d5afca0c4a5ca5a5)]
noncomputable def m11_D6:=(BL m11_G6x0)
set_option maxHeartbeats 0 in theorem m11_C6x0 : K false m11_T m11_t 5 m11_D5 m11_G6x0 = true := rfl
theorem m11_I6 : LevelNT false m11_T 6 m11_D6 := (LL m11_B m11_W m11_I5 m11_C6x0)
noncomputable def m11_G7x0:=[([w0,w2,w3,w1,w4,w54,w5],0xa20e21a8cacaa20e1c4a020e3a6d0c4a7ccca10e5ca10e72ca9cbca50edca01e6ca40e8a1c844ca3c82c4ca20e5d6aa20efcafc0c46afc5c6a10e6c6),([w0,w7,w2,w3,w1,w4,w5],0xa8caca30e1c4a970c4a00e7ca30e97a2d9ca70efda897a30e1c4abdada30e21a030e7a30e34aaac0e5d6a9576a50c46a30e3c5a1d85a030e10e6),([w0,w14,w2,w3,w1,w4,w5],0xa8caca20e1c4a6d0c4a7ccca10e72ca9cbca60edca40e8a1c844ca3c82c4ca20e21aa20e30ca10eecaa20e56a20e56a50c46a55c6a56ca020e6),([w8,w0,w2,w3,w1,w4,w5],0xa8caca80e1c4a970c4a7cccaec97a9cbca50edca897a1c844ca30e82ca10e4d5afc97a80e0c4a3d5ca56ca217ca10e97a20e9caa10e6ca),([w12,w0,w2,w3,w1,w4,w5],0xa7d8ca20e1c4a20e0c4a7ccca10e3c2ca9cbca50edca20e94ca1c844ca3c82c4ca20e4d5a20efca20e0c4a3d5ca56ca218caa20e34a10e3c2ca020e8a),([w0,w2,w3,w1,w4,w47,w5],0xa218ca7d8caa40e1c4a20e31c4a40e0c4a7ccca040e30e2cad0e3c92ca9cbca60e9daa40e8a0d1c84a0d3c82ca40e56a10e20e5a40e56a50c46a55c6a1d85),([w0,w2,w3,w60,w1,w4,w5],0xa8cacaf0e1c4a970c4a10e21a10e97a10e20e0c4acd7ca3c975ca2d9caa50edca897a1c844ca70e1d4ca3c85c4ca10e5d6a3d976a3d0c46aa3d5ca10e6c6),([w9,w0,w2,w3,w1,w4,w5],0xa8caca90e1c4a970c4a7ccca3c972ca9cbca60edca1d974ca1d1c44ca1d3c2c4ca90e56a9576a50c46a55c6a56ca90e15da090e7a90e0c4a10e5caa),([w0,w2,w64,w3,w1,w4,w5],0xa8cacaa0e1c4a970c4a7ccca3c972ca9cbca10e21a010e7a010e20e4a010e2cab0e8da897a1c86c4a3c86c2caa10e4d5a10e57aa0e0c4a10e5caa56c),([w0,w2,w3,w35,w1,w4,w5],0xa8caca70e1c4a970c4a217ca010e7ab0e31c4a7cccaec97a9cbcaa70edca0d97aad1c44caabdada10e56a9576a50c46a10e5a55c6a56c),([w0,w2,w11,w3,w1,w4,w5],0xa7d8ca80e1c4a10e90ca7ccca10eeca9cbca10e21aa10e34aa50edca10e94ca1c844ca30e82ca11e0da10e56a10e56a50c46a55c6a10e56a56c),([w0,w2,w3,w1,w4,w27,w5],0xa217ca8cacaa80e1c4a20e30c4a6d0c4add7caa10eeca2d9ca50edca020e8ad0e8a1c844caec3c84ca10e56a10e56a10e56a50c46aec3c56a56c)]
noncomputable def m11_D7:=(BL m11_G7x0)
set_option maxHeartbeats 0 in theorem m11_C7x0 : K false m11_T m11_t 6 m11_D6 m11_G7x0 = true := rfl
theorem m11_I7 : LevelNT false m11_T 7 m11_D7 := (LL m11_B m11_W m11_I6 m11_C7x0)
noncomputable def m11_G8x0:=[([w0,w2,w3,w1,w4,w5],0xa21a32a30ca21a03c972ca34a21a0897a31ca03c82c4ca21a09576a34a055c6a056c)]
noncomputable def m11_D8:=(BL m11_G8x0)
theorem m11_C8x0 : K false m11_T m11_t 7 m11_D7 m11_G8x0 = true := rfl
theorem m11_I8 : LevelNT false m11_T 8 m11_D8 := (LL m11_B m11_W m11_I7 m11_C8x0)
theorem m11_L : LowN false m11_R m11_T 9 := lowSearchT m11_B m11_I8 47 (rfl)
def m12_T : Nat := 0xeaa8c888eaa8c000eaa8c888eaa8c000
def m12_R : List Nat := [0,1,2,3,4,5]
def m12_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,10,14),(3,6,14),(4,3,19),(5,3,35)]
theorem m12_B : baseOK m12_T m12_R m12_E = true := rfl
def m12_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[4,1,5,2,3]),(0xffffffff00000000ffffffff,7,[0,1,2,3,4]),(0xffff000000000000ffff000000000000,6,[0,1,2,3])]
theorem m12_Y : ∀ s ∈ m12_Z, SliceN false m12_R m12_T s := by
  unfold m12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) m12_B m8_B m8_L rfl,mkSlice (w:=0) m12_B m3_B m3_L rfl,mkSlice (w:=48) m12_B m1_B m1_L rfl,by simp⟩
def m12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (1,[]))) (RL (2,[])))
def m12_t : Tabs := (3,34,m12_C.map (mkCut false m12_Z),(RN (RN (RN (RN (RN (RN (RL (21,20)) (RL (25,24))) (RL (35,11))) (RN (RL (25,17)) (RL (14,11)))) (RN (RN (RL (19,3)) (RL (21,49))) (RN (RL (35,7)) (RL (14,22))))) (RN (RN (RN (RL (19,17)) (RL (35,41))) (RN (RL (21,5)) (RL (14,42)))) (RN (RN (RL (14,10)) (RL (14,7))) (RN (RL (19,26)) (RL (21,13)))))) (RN (RN (RN (RN (RN (RL (14,12)) (RL (25,9))) (RL (14,38))) (RN (RL (14,6)) (RL (14,28)))) (RN (RN (RL (19,18)) (RL (19,7))) (RN (RL (21,37)) (RL (21,28))))) (RN (RN (RN (RL (21,17)) (RL (19,11))) (RN (RL (35,3)) (RL (25,49)))) (RN (RN (RL (35,34)) (RL (14,26))) (RN (RL (35,37)) (RL (19,22))))))),(RN (RN (RN (RN (RL (19,37,17,35,3,21)) (RL (21,26,20,19,17,14))) (RL (14,17,12,19,10,21))) (RN (RL (25,7,17,14,9,19)) (RL (19,13,17,14,3,21)))) (RN (RN (RN (RL (35,28,34,21,37,14)) (RL (35,28,34,21,41,14))) (RL (25,22,24,19,17,14))) (RN (RL (21,11,17,14,5,19)) (RL (14,17,28,19,26,21))))))
theorem m12_W : TabsP false m12_R m12_T m12_t := ⟨cutsGoodT m12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m12_D5 : BTree StP := BL []
theorem m12_I5 : LevelNT false m12_T 5 m12_D5 := levelEmpty
noncomputable def m12_G6x0:=[([w0,w2,w18,w17,w4,w5],0xadd7caec6cadd87acdbca8d1daa20e5c5a4c865add765acd60cacd1c4acd1c4acd94a7d0da6945)]
noncomputable def m12_D6:=(BL m12_G6x0)
theorem m12_C6x0 : K false m12_T m12_t 5 m12_D5 m12_G6x0 = true := rfl
theorem m12_I6 : LevelNT false m12_T 6 m12_D6 := (LL m12_B m12_W m12_I5 m12_C6x0)
noncomputable def m12_G7x0:=[([w0,w2,w3,w1,w17,w4,w5],0xadd7ca236cadd28aacbca6ddcaa4d6ca1dfcaa0cda20e5c5a4c865addcd65acd3c6acd60cacd1c4acd1c4acd19a8c0da2d94a6945),([w0,w16,w2,w3,w1,w4,w5],0xa40e7ca5dacacd82caec6cafc70cacd70cafd5c6a4c9c86afdcca9c70cacdaca30edcaacd70caacd1c4acd1c4acd8ca790c4acd94a00e18c),([w0,w2,w3,w1,w26,w4,w5],0xa40e7cafd35cadd00e4c8aacbca6ddcaaec6cafc70cadd70ca50e70cafd5c5a3d4c8aafdccacc70c5afd1c4afd1c4afd14a8c0da790c4acc945),([w0,w7,w2,w3,w1,w4,w5],0xa10e7caacbcadc2c3caec6caed87acd3c7aed5c6a4c9c86acc2c3caed9cacd6ca30efcacd2c3caaacd1c4acd1c4a8c0dacd94acd94a00e19d),([w0,w2,w18,w3,w1,w4,w5],0xadd7ca5dacacd82caec6cadd87a0cdacd23a00e28daaa20e5c5a4c865a50e2c65add765aedcd65acd1c4acd1c4acd8cacd94a00e17da6945),([w0,w2,w3,w35,w1,w4,w5],0xa10e7caacbcadc2c3caed35ca10ebd8add2c3ca4d6ca1dfcadd2c0caaed5c5a3d4c8a9c2c3c5aaed9caed1c4aed1c4a8c0daed1ada2d94a9c945)]
noncomputable def m12_D7:=(BL m12_G7x0)
set_option maxHeartbeats 0 in theorem m12_C7x0 : K false m12_T m12_t 6 m12_D6 m12_G7x0 = true := rfl
theorem m12_I7 : LevelNT false m12_T 7 m12_D7 := (LL m12_B m12_W m12_I6 m12_C7x0)
noncomputable def m12_G8x0:=[([w0,w2,w3,w1,w4,w5],0xa27ca23a28a23a28a02c3c70ca23a24ca02c3c65a0760c5a14a11ca14a19a14)]
noncomputable def m12_D8:=(BL m12_G8x0)
theorem m12_C8x0 : K false m12_T m12_t 7 m12_D7 m12_G8x0 = true := rfl
theorem m12_I8 : LevelNT false m12_T 8 m12_D8 := (LL m12_B m12_W m12_I7 m12_C8x0)
theorem m12_L : LowN false m12_R m12_T 9 := lowSearchT m12_B m12_I8 47 (rfl)
def m13_T : Nat := 0xeeeaece8eeeaeca8eeeaece8eeeaeca8
def m13_R : List Nat := [0,1,2,3,4,5]
def m13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17),(5,6,38)]
theorem m13_B : baseOK m13_T m13_R m13_E = true := rfl
def m13_Z : List SliceD := [(0xffffffff00000000ffffffff,7,[0,1,3,2,4])]
theorem m13_Y : ∀ s ∈ m13_Z, SliceN false m13_R m13_T s := by
  unfold m13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m13_B m8_B m8_L rfl,by simp⟩
def m13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m13_t : Tabs := (1,6,m13_C.map (mkCut false m13_Z),(RN (RN (RN (RL (5,4)) (RL (22,18))) (RL (10,8))) (RN (RN (RL (3,2)) (RL (5,1))) (RL (3,1)))),(RN (RN (RL (5,18,4,17,1,22)) (RL (3,20,2,17,1,22))) (RN (RL (5,18,6,3,1,22)) (RL (3,12,6,5,1,10)))))
theorem m13_W : TabsP false m13_R m13_T m13_t := ⟨cutsGoodT m13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m13_D6 : BTree StP := BL []
theorem m13_I6 : LevelNT false m13_T 6 m13_D6 := levelEmpty
noncomputable def m13_G7x0:=[([w0,w2,w3,w1,w4,w5],0xa1a1a1a1a1a1a1a1a1a1a1a1a1a1c0c7632a983542)]
noncomputable def m13_D7:=(BL m13_G7x0)
theorem m13_C7x0 : K false m13_T m13_t 6 m13_D6 m13_G7x0 = true := rfl
theorem m13_I7 : LevelNT false m13_T 7 m13_D7 := (LL m13_B m13_W m13_I6 m13_C7x0)
theorem m13_L : LowN false m13_R m13_T 8 := lowSearchT m13_B m13_I7 47 (rfl)
def m14_T : Nat := 0xeeeaeaeaeee0eac0eeeaeaeaeee0eac0
def m14_R : List Nat := [0,1,2,3,4,5]
def m14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21),(5,1,33)]
theorem m14_B : baseOK m14_T m14_R m14_E = true := rfl
def m14_Z : List SliceD := [(0xffffffff00000000ffffffff,7,[0,1,2,3,4])]
theorem m14_Y : ∀ s ∈ m14_Z, SliceN false m14_R m14_T s := by
  unfold m14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m14_B m5_B m5_L rfl,by simp⟩
def m14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m14_t : Tabs := (1,10,m14_C.map (mkCut false m14_Z),(RN (RN (RN (RN (RL (9,8)) (RL (26,10))) (RL (6,3))) (RN (RL (6,5)) (RL (26,18)))) (RN (RN (RN (RL (21,20)) (RL (21,5))) (RL (9,12))) (RN (RL (9,10)) (RL (9,1))))),(RN (RN (RL (26,5,24,6,18,9)) (RL (21,10,17,6,5,26))) (RL (9,50,10,33,1,26))))
theorem m14_W : TabsP false m14_R m14_T m14_t := ⟨cutsGoodT m14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m14_D6 : BTree StP := BL []
theorem m14_I6 : LevelNT false m14_T 6 m14_D6 := levelEmpty
noncomputable def m14_G7x0:=[([w0,w2,w3,w1,w4,w5],0xa1a1a1a1a1a1a1a1a1a1a1a2c1c0c32a4c9832a2c76a3c54)]
noncomputable def m14_D7:=(BL m14_G7x0)
theorem m14_C7x0 : K false m14_T m14_t 6 m14_D6 m14_G7x0 = true := rfl
theorem m14_I7 : LevelNT false m14_T 7 m14_D7 := (LL m14_B m14_W m14_I6 m14_C7x0)
theorem m14_L : LowN false m14_R m14_T 8 := lowSearchT m14_B m14_I7 47 (rfl)
def m15_T : Nat := 0xeee0eae0eee0eac0eee0eae0eee0eac0
def m15_R : List Nat := [0,1,2,3,4,5]
def m15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21),(5,5,37)]
theorem m15_B : baseOK m15_T m15_R m15_E = true := rfl
def m15_Z : List SliceD := [(0xffffffff00000000ffffffff,7,[0,1,2,3,4])]
theorem m15_Y : ∀ s ∈ m15_Z, SliceN false m15_R m15_T s := by
  unfold m15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m15_B m5_B m5_L rfl,by simp⟩
def m15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m15_t : Tabs := (1,10,m15_C.map (mkCut false m15_Z),(RN (RN (RN (RN (RL (9,8)) (RL (26,10))) (RL (6,3))) (RN (RL (6,5)) (RL (26,18)))) (RN (RN (RN (RL (21,20)) (RL (21,5))) (RL (9,12))) (RN (RL (9,10)) (RL (9,1))))),(RN (RL (21,10,17,6,5,26)) (RL (26,5,24,6,18,9))))
theorem m15_W : TabsP false m15_R m15_T m15_t := ⟨cutsGoodT m15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m15_D6 : BTree StP := BL []
theorem m15_I6 : LevelNT false m15_T 6 m15_D6 := levelEmpty
noncomputable def m15_G7x0:=[([w0,w2,w3,w1,w4,w5],0xa1a1a1a1a1a1a1a1a1a1a1a3c1c0c32a2c9832a3c76a2c54)]
noncomputable def m15_D7:=(BL m15_G7x0)
theorem m15_C7x0 : K false m15_T m15_t 6 m15_D6 m15_G7x0 = true := rfl
theorem m15_I7 : LevelNT false m15_T 7 m15_D7 := (LL m15_B m15_W m15_I6 m15_C7x0)
theorem m15_L : LowN false m15_R m15_T 8 := lowSearchT m15_B m15_I7 47 (rfl)
def m16_T : Nat := 0xeee0eac0eee0aa80eee0eac0eee0aa80
def m16_R : List Nat := [0,1,2,3,4,5]
def m16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,5,21),(5,6,38)]
theorem m16_B : baseOK m16_T m16_R m16_E = true := rfl
def m16_Z : List SliceD := [(0xffffffff00000000ffffffff00000000,7,[0,1,2,3,4])]
theorem m16_Y : ∀ s ∈ m16_Z, SliceN false m16_R m16_T s := by
  unfold m16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=32) m16_B m5_B m5_L rfl,by simp⟩
def m16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m16_t : Tabs := (1,11,m16_C.map (mkCut false m16_Z),(RN (RN (RN (RN (RL (9,8)) (RL (22,6))) (RL (22,18))) (RN (RN (RL (22,20)) (RL (21,5))) (RL (26,18)))) (RN (RN (RN (RL (7,6)) (RL (9,24))) (RL (7,3))) (RN (RL (7,5)) (RL (9,1))))),(RN (RN (RL (22,5,20,7,6,21)) (RL (7,42,6,9,3,38))) (RN (RL (21,10,20,9,5,26)) (RL (26,5,24,7,18,9)))))
theorem m16_W : TabsP false m16_R m16_T m16_t := ⟨cutsGoodT m16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m16_D6 : BTree StP := BL []
theorem m16_I6 : LevelNT false m16_T 6 m16_D6 := levelEmpty
noncomputable def m16_G7x0:=[([w0,w2,w3,w1,w4,w5],0xa1a1a1a1a1a1a1a1a1a1a1a6c2c1c0ca3c9832a3c7632a5c4c3542)]
noncomputable def m16_D7:=(BL m16_G7x0)
theorem m16_C7x0 : K false m16_T m16_t 6 m16_D6 m16_G7x0 = true := rfl
theorem m16_I7 : LevelNT false m16_T 7 m16_D7 := (LL m16_B m16_W m16_I6 m16_C7x0)
theorem m16_L : LowN false m16_R m16_T 8 := lowSearchT m16_B m16_I7 47 (rfl)
def m17_T : Nat := 0xa888a880a888a080a888a880a888a080
def m17_R : List Nat := [0,1,2,3,4,5]
def m17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19),(5,11,43)]
theorem m17_B : baseOK m17_T m17_R m17_E = true := rfl
def m17_Z : List SliceD := []
theorem m17_Y : ∀ s ∈ m17_Z, SliceN false m17_R m17_T s := by
  intro s hs; cases hs
def m17_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m17_t : Tabs := (0,17,m17_C.map (mkCut false m17_Z),(RN (RN (RN (RN (RN (RL (7,5)) (RL (7,38))) (RL (19,11))) (RN (RL (43,35)) (RL (43,11)))) (RN (RN (RL (19,18)) (RL (7,35))) (RN (RL (7,3)) (RL (19,25))))) (RN (RN (RN (RL (13,12)) (RL (13,21))) (RN (RL (13,9)) (RL (19,3)))) (RN (RN (RL (13,5)) (RL (13,25))) (RN (RL (19,35)) (RL (19,17)))))),(RN (RN (RL (7,25,5,19,3,13)) (RL (7,41,5,43,3,13))) (RL (43,5,41,7,35,13))))
theorem m17_W : TabsP false m17_R m17_T m17_t := ⟨cutsGoodT m17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m17_D5 : BTree StP := BL []
theorem m17_I5 : LevelNT false m17_T 5 m17_D5 := levelEmpty
noncomputable def m17_G6x0:=[([w0,w2,w3,w1,w4,w5],0xa8c8a8c54a90ca9c1ca9c2ca5476a8c3c1aac4c1a55c4a76c61a8c7ca8c32a8c32a8c32a8c12)]
noncomputable def m17_D6:=(BL m17_G6x0)
theorem m17_C6x0 : K false m17_T m17_t 5 m17_D5 m17_G6x0 = true := rfl
theorem m17_I6 : LevelNT false m17_T 6 m17_D6 := (LL m17_B m17_W m17_I5 m17_C6x0)
theorem m17_L : LowN false m17_R m17_T 7 := lowSearchT m17_B m17_I6 47 (rfl)
def m18_T : Nat := 0xa888a880a888a880a888a880a888a880
def m18_R : List Nat := [0,1,2,3,4]
def m18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem m18_B : baseOK m18_T m18_R m18_E = true := rfl
def m18_Z : List SliceD := []
theorem m18_Y : ∀ s ∈ m18_Z, SliceN false m18_R m18_T s := by
  intro s hs; cases hs
def m18_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m18_t : Tabs := (0,13,m18_C.map (mkCut false m18_Z),(RN (RN (RN (RN (RL (7,5)) (RL (7,6))) (RN (RL (7,3)) (RL (13,21)))) (RN (RN (RL (11,9)) (RL (19,3))) (RL (11,3)))) (RN (RN (RN (RL (13,12)) (RL (7,22))) (RL (13,5))) (RN (RN (RL (13,9)) (RL (13,25))) (RL (11,10))))),(RN (RL (7,9,5,11,3,13)) (RL (11,5,9,7,3,13))))
theorem m18_W : TabsP false m18_R m18_T m18_t := ⟨cutsGoodT m18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m18_D4 : BTree StP := BL []
theorem m18_I4 : LevelNT false m18_T 4 m18_D4 := levelEmpty
noncomputable def m18_G5x0:=[([w0,w2,w3,w1,w4],0xa4c3ca5c2ca7654a4c1c1a7631a5431a4c0ca4c92a4c82a4c12)]
noncomputable def m18_D5:=(BL m18_G5x0)
theorem m18_C5x0 : K false m18_T m18_t 4 m18_D4 m18_G5x0 = true := rfl
theorem m18_I5 : LevelNT false m18_T 5 m18_D5 := (LL m18_B m18_W m18_I4 m18_C5x0)
theorem m18_L : LowN false m18_R m18_T 6 := lowSearchT m18_B m18_I5 48 (rfl)
def m19_T : Nat := 0xeaaac080c888c080eaaac080c888c080
def m19_R : List Nat := [0,1,2,3,4,5]
def m19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,3,19),(5,17,49)]
theorem m19_B : baseOK m19_T m19_R m19_E = true := rfl
def m19_Z : List SliceD := []
theorem m19_Y : ∀ s ∈ m19_Z, SliceN false m19_R m19_T s := by
  intro s hs; cases hs
def m19_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m19_t : Tabs := (0,20,m19_C.map (mkCut false m19_Z),(RN (RN (RN (RN (RN (RL (49,48)) (RL (14,22))) (RL (7,5))) (RN (RL (49,33)) (RL (14,26)))) (RN (RN (RN (RL (14,12)) (RL (14,38))) (RL (19,26))) (RN (RL (7,3)) (RL (7,35))))) (RN (RN (RN (RN (RL (7,6)) (RL (19,11))) (RL (14,6))) (RN (RL (19,17)) (RL (49,37)))) (RN (RN (RN (RL (19,3)) (RL (49,25))) (RL (7,37))) (RN (RL (14,10)) (RL (49,21)))))),(RN (RL (19,37,17,7,3,49)) (RL (7,26,6,19,3,14))))
theorem m19_W : TabsP false m19_R m19_T m19_t := ⟨cutsGoodT m19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m19_D5 : BTree StP := BL []
theorem m19_I5 : LevelNT false m19_T 5 m19_D5 := levelEmpty
noncomputable def m19_G6x0:=[([w0,w2,w3,w1,w4,w5],0xacc45aac9ca8c7ca6c5ca4c3cabc78acc2ca4563abc0c9acc63abc21abc21abc1ca7821a2913)]
noncomputable def m19_D6:=(BL m19_G6x0)
theorem m19_C6x0 : K false m19_T m19_t 5 m19_D5 m19_G6x0 = true := rfl
theorem m19_I6 : LevelNT false m19_T 6 m19_D6 := (LL m19_B m19_W m19_I5 m19_C6x0)
theorem m19_L : LowN false m19_R m19_T 7 := lowSearchT m19_B m19_I6 47 (rfl)
def m20_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def m20_R : List Nat := [0,1,2,3]
def m20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem m20_B : baseOK m20_T m20_R m20_E = true := rfl
def m20_Z : List SliceD := []
theorem m20_Y : ∀ s ∈ m20_Z, SliceN false m20_R m20_T s := by
  intro s hs; cases hs
def m20_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m20_t : Tabs := (0,9,m20_C.map (mkCut false m20_Z),(RN (RN (RN (RN (RL (5,4)) (RL (6,10))) (RL (6,2))) (RN (RL (3,1)) (RL (9,1)))) (RN (RN (RL (6,4)) (RL (5,1))) (RN (RL (3,2)) (RL (6,12))))),(RN (RL (3,4,2,5,1,6)) (RL (5,2,4,3,1,6))))
theorem m20_W : TabsP false m20_R m20_T m20_t := ⟨cutsGoodT m20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m20_D3 : BTree StP := BL []
theorem m20_I3 : LevelNT false m20_T 3 m20_D3 := levelEmpty
noncomputable def m20_G4x0:=[([w0,w2,w3,w1],0xa0c9a1c8a6532a0c71a6541a4321)]
noncomputable def m20_D4:=(BL m20_G4x0)
theorem m20_C4x0 : K false m20_T m20_t 3 m20_D3 m20_G4x0 = true := rfl
theorem m20_I4 : LevelNT false m20_T 4 m20_D4 := (LL m20_B m20_W m20_I3 m20_C4x0)
theorem m20_L : LowN false m20_R m20_T 5 := lowSearchT m20_B m20_I4 5 (rfl)
def mtop_T : Nat := 0xfca8eca0f8a8a8a0fca8cc80f8888880
def mtop_R : List Nat := [0,1,2,3,4,5,6]
def mtop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19),(5,10,42),(6,5,69)]
theorem mtop_B : baseOK mtop_T mtop_R mtop_E = true := rfl
def mtop_Z : List SliceD := [(0xffffffffffffffff,10,[1,2,4,3,0,5]),(0xffffffffffffffff0000000000000000,9,[3,0,2,1,4,5]),(0xffffffff00000000ffffffff,9,[0,2,3,4,1,6]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[1,2,4,6,3,5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,8,[0,3,4,1,5,6]),(0xcccccccccccccccc,7,[0,3,5,2,4]),(0xffff0000ffff0000ffff0000ffff0000,8,[0,3,2,1,5,6]),(0xffffffff000000000000000000000000,7,[0,3,1,2,4]),(0xffffffff00000000ffffffff00000000,8,[1,2,0,3,4,6]),(0xff00ff00ff00ff00ff00ff00ff00ff,7,[0,2,1,4,6,5]),(0xff00ff0000000000ff00ff00000000,6,[0,2,1,4,6]),(0xffff0000ffff0000ffff0000ffff,7,[0,1,3,5,2,6]),(0xaa00aa0000000000aa00aa00000000,5,[2,1,4,6]),(0xaaaaaaaa00000000aaaaaaaa,7,[1,2,6,3,4]),(0xcccccccc,6,[0,2,3,4]),(0xff00ff00ff00ff,6,[0,1,2,4,5]),(0xcccccccccccccccc0000000000000000,7,[0,3,5,2,4])]
theorem mtop_Y : ∀ s ∈ mtop_Z, SliceN false mtop_R mtop_T s := by
  unfold mtop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) mtop_B m9_B m9_L rfl,mkSlice (w:=64) mtop_B m11_B m11_L rfl,mkSlice (w:=0) mtop_B m12_B m12_L rfl,mkSlice (w:=1) mtop_B m13_B m13_L rfl,mkSlice (w:=4) mtop_B m14_B m14_L rfl,mkSlice (w:=2) mtop_B m8_B m8_L rfl,mkSlice (w:=16) mtop_B m15_B m15_L rfl,mkSlice (w:=96) mtop_B m5_B m5_L rfl,mkSlice (w:=32) mtop_B m16_B m16_L rfl,mkSlice (w:=0) mtop_B m17_B m17_L rfl,mkSlice (w:=32) mtop_B m18_B m18_L rfl,mkSlice (w:=0) mtop_B m19_B m19_L rfl,mkSlice (w:=33) mtop_B m20_B m20_L rfl,mkSlice (w:=1) mtop_B m8_B m8_L rfl,mkSlice (w:=2) mtop_B m1_B m1_L rfl,mkSlice (w:=0) mtop_B m6_B m6_L rfl,mkSlice (w:=66) mtop_B m8_B m8_L rfl,by simp⟩
def mtop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (12,[])) (RL (0,[(0,2,4)]))) (RL (0,[(0,0,1),(0,3,6)]))) (RN (RL (0,[(0,0,4),(0,2,6)])) (RL (0,[(0,1,4),(1,2,6)])))) (RN (RN (RN (RL (4,[(1,3,5)])) (RL (2,[(0,0,4),(1,4,5)]))) (RL (1,[(1,0,4),(0,3,6)]))) (RN (RL (0,[(1,3,4),(0,0,6)])) (RL (2,[(1,4,5),(0,1,6)]))))) (RN (RN (RN (RN (RL (9,[])) (RL (0,[(1,1,5),(0,2,6)]))) (RL (0,[(0,1,2),(1,3,6)]))) (RN (RL (0,[(1,2,4),(0,1,6)])) (RL (1,[(0,1,2),(1,0,6)])))) (RN (RN (RL (0,[(0,0,4),(0,1,4)])) (RL (0,[(1,2,3),(0,0,6)]))) (RN (RL (0,[(0,0,4),(0,2,6),(1,3,7)])) (RL (1,[(1,0,3)])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (2,[(1,1,4),(0,0,6)]))) (RL (1,[(1,1,4),(0,2,6)]))) (RN (RL (2,[(1,4,5)])) (RL (0,[(0,1,4),(0,3,6)])))) (RN (RN (RN (RL (16,[])) (RL (0,[(1,4,5),(0,2,6)]))) (RL (2,[(1,0,4)]))) (RN (RL (0,[(1,3,4)])) (RL (0,[(0,0,2)]))))) (RN (RN (RN (RN (RL (15,[])) (RL (1,[(1,2,3)]))) (RL (2,[(0,1,2)]))) (RN (RL (0,[(0,3,4),(1,5,6)])) (RL (0,[(1,1,4)])))) (RN (RN (RL (2,[(1,2,3)])) (RL (0,[(1,2,3),(0,4,6)]))) (RN (RL (3,[(1,0,5)])) (RL (0,[(0,1,4),(1,5,6)]))))))) (RN (RN (RN (RN (RN (RN (RL (11,[])) (RL (0,[(0,3,4),(0,2,6)]))) (RL (1,[(1,2,4)]))) (RN (RL (2,[(0,1,3)])) (RL (0,[(0,0,4),(0,0,3)])))) (RN (RN (RN (RL (6,[(1,3,5)])) (RL (0,[(1,4,5)]))) (RL (2,[(0,2,3)]))) (RN (RL (1,[(1,0,1)])) (RL (0,[(0,0,1),(0,1,2)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (2,[(0,3,4)]))) (RL (0,[(0,1,4),(0,1,2)]))) (RN (RL (0,[(0,0,1),(0,2,6)])) (RL (2,[(0,1,4)])))) (RN (RN (RL (1,[(0,2,4)])) (RL (0,[(0,0,4)]))) (RN (RL (0,[(0,0,2),(1,3,6)])) (RL (0,[(1,3,5),(0,2,6)])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (2,[(1,1,4),(0,3,6)]))) (RL (1,[(0,0,4)]))) (RN (RL (1,[(0,0,1)])) (RL (0,[(0,2,3)])))) (RN (RN (RN (RL (1,[(0,1,2)])) (RL (2,[(0,0,1)]))) (RL (0,[(1,1,3),(0,0,6)]))) (RN (RL (2,[(1,1,3)])) (RL (0,[(0,0,3)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (0,[(1,2,4)]))) (RL (1,[(1,1,4)]))) (RN (RL (0,[(0,1,4),(1,3,6),(0,1,7)])) (RL (0,[(1,2,5)])))) (RN (RN (RL (1,[(0,2,3)])) (RL (0,[(1,1,2),(0,4,6)]))) (RN (RL (0,[(0,0,4),(0,3,6)])) (RL (2,[(1,2,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(0,2,4),(0,2,3)]))) (RL (0,[(0,1,4),(0,2,6)]))) (RN (RL (1,[(0,1,4)])) (RL (0,[(0,2,4),(0,1,2)])))) (RN (RN (RN (RL (0,[])) (RL (0,[(1,4,5),(0,0,6)]))) (RL (0,[(0,1,4),(0,1,3)]))) (RN (RL (0,[(0,0,4),(1,3,6)])) (RL (0,[(0,1,4),(1,2,6),(0,1,2)]))))) (RN (RN (RN (RN (RL (13,[])) (RL (0,[(1,1,5)]))) (RL (0,[(1,1,3)]))) (RN (RL (0,[(0,1,2)])) (RL (0,[(1,1,3),(0,2,6)])))) (RN (RN (RL (1,[(1,0,1),(0,2,6)])) (RL (0,[(1,2,3),(0,1,6)]))) (RN (RL (0,[(1,3,4),(0,2,6)])) (RL (0,[(0,1,3)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(1,3,5),(0,4,6)]))) (RL (0,[(1,1,2)]))) (RN (RL (1,[(1,0,1),(0,4,6)])) (RL (0,[(0,1,4),(0,0,6),(1,5,7)])))) (RN (RN (RN (RL (5,[(1,0,2)])) (RL (0,[(0,0,3),(0,2,6)]))) (RL (0,[(1,1,3),(0,4,6)]))) (RN (RL (1,[(0,0,2)])) (RL (0,[(1,2,5),(0,1,6)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(0,1,4),(1,3,6),(0,5,7)]))) (RL (1,[(1,1,2)]))) (RN (RL (0,[(0,1,4),(1,3,6)])) (RL (1,[(1,2,3),(0,1,6)])))) (RN (RN (RL (2,[(1,1,2)])) (RL (0,[(1,1,2),(0,0,6)]))) (RN (RL (0,[(0,0,4),(1,5,6)])) (RL (0,[(1,4,5),(0,1,6)]))))))) (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (0,[(1,2,5),(0,4,6)]))) (RL (2,[(1,4,5),(0,0,6)]))) (RN (RL (1,[(1,0,1),(0,3,6)])) (RL (2,[(0,0,4),(1,5,6)])))) (RN (RN (RN (RL (0,[(0,0,4),(0,1,6),(1,3,7)])) (RL (0,[(1,4,5),(0,3,6)]))) (RL (0,[(0,0,1)]))) (RN (RL (1,[(1,0,2)])) (RL (0,[(0,1,4)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (2,[(1,3,4)]))) (RL (0,[(0,1,4),(0,0,6),(1,2,7)]))) (RN (RL (0,[(0,0,1),(1,3,6)])) (RL (2,[(0,0,4),(0,0,1)])))) (RN (RN (RL (1,[(0,1,3)])) (RL (0,[(1,1,4),(0,2,6)]))) (RN (RL (0,[(0,2,4),(1,3,6)])) (RL (0,[(0,1,4),(0,3,6),(1,5,7)])))))) (RN (RN (RN (RN (RN (RL (14,[])) (RL (2,[(1,1,4)]))) (RL (1,[(1,0,4)]))) (RN (RL (0,[(0,0,4),(0,2,4)])) (RL (0,[(1,3,5)])))) (RN (RN (RL (0,[(0,0,4),(0,1,6)])) (RL (0,[(0,1,2),(1,2,3)]))) (RN (RL (0,[(1,2,3)])) (RL (0,[(1,3,5),(0,1,6)]))))) (RN (RN (RN (RN (RL (3,[(1,0,3)])) (RL (0,[(1,2,4),(0,3,6)]))) (RL (1,[(0,0,3)]))) (RN (RL (0,[(0,3,4)])) (RL (0,[(1,3,4),(0,1,6)])))) (RN (RN (RL (2,[(0,0,4)])) (RL (0,[(0,0,2),(0,1,2)]))) (RN (RL (1,[(0,3,4)])) (RL (0,[(1,2,4),(0,0,6)])))))))))
def mtop_t : Tabs := (151,97,mtop_C.map (mkCut false mtop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (42,10)) (RL (42,35))) (RN (RL (19,67)) (RL (28,108)))) (RN (RN (RL (11,73)) (RL (19,113))) (RL (28,86)))) (RN (RN (RN (RL (7,14)) (RL (19,89))) (RL (28,76))) (RN (RN (RL (19,50)) (RL (11,89))) (RL (7,54))))) (RN (RN (RN (RN (RL (28,24)) (RL (42,45))) (RL (42,50))) (RN (RN (RL (28,21)) (RL (42,114))) (RL (42,26)))) (RN (RN (RN (RL (11,10)) (RL (7,21))) (RL (69,3))) (RN (RN (RL (28,13)) (RL (42,98))) (RL (7,3)))))) (RN (RN (RN (RN (RN (RL (53,52)) (RL (28,44))) (RL (19,81))) (RN (RN (RL (69,21)) (RL (69,78))) (RL (53,54)))) (RN (RN (RN (RL (7,13)) (RL (28,89))) (RL (42,56))) (RN (RN (RL (42,108)) (RL (42,57))) (RL (28,56))))) (RN (RN (RN (RN (RL (28,12)) (RL (42,54))) (RL (42,38))) (RN (RN (RL (69,65)) (RL (42,105))) (RL (19,49)))) (RN (RN (RN (RL (28,26)) (RL (19,82))) (RL (42,78))) (RN (RN (RL (42,74)) (RL (28,78))) (RL (42,41))))))) (RN (RN (RN (RN (RN (RN (RL (53,21)) (RL (11,26))) (RL (42,34))) (RN (RN (RL (69,13)) (RL (42,120))) (RL (19,21)))) (RN (RN (RN (RL (19,3)) (RL (28,88))) (RL (28,84))) (RN (RN (RL (69,76)) (RL (69,113))) (RL (19,54))))) (RN (RN (RN (RN (RL (42,40)) (RL (19,25))) (RL (69,67))) (RN (RN (RL (11,35)) (RL (69,89))) (RL (19,26)))) (RN (RN (RN (RL (53,49)) (RL (11,99))) (RL (69,73))) (RN (RN (RL (28,14)) (RL (19,114))) (RL (28,52)))))) (RN (RN (RN (RN (RN (RL (28,20)) (RL (11,74))) (RL (11,67))) (RN (RN (RL (28,25)) (RL (53,57))) (RL (69,81)))) (RN (RN (RN (RL (69,5)) (RL (11,78))) (RL (7,78))) (RN (RN (RL (19,35)) (RL (19,99))) (RL (53,45))))) (RN (RN (RN (RN (RL (11,3)) (RL (69,45))) (RL (42,104))) (RN (RN (RL (69,37)) (RL (42,102))) (RL (7,45)))) (RN (RN (RN (RL (19,17)) (RL (42,3))) (RL (7,35))) (RN (RN (RL (53,37)) (RL (69,84))) (RL (69,108)))))))),(RN (RN (RN (RN (RN (RN (RL (11,21,9,19,3,28)) (RL (53,76,52,69,37,28))) (RN (RL (19,14,18,11,3,28)) (RL (11,108,26,69,25,42)))) (RN (RN (RL (11,108,10,69,9,42)) (RL (53,76,52,69,45,28))) (RL (11,108,10,69,73,42)))) (RN (RN (RN (RL (42,21,38,28,10,53)) (RL (11,50,10,19,35,42))) (RL (19,44,17,42,3,28))) (RN (RN (RL (53,3,49,7,37,19)) (RL (7,105,37,11,3,69))) (RL (19,108,50,69,81,42))))) (RN (RN (RN (RN (RL (28,3,20,11,12,19)) (RL (7,56,45,42,3,28))) (RL (19,13,3,28,21,7))) (RN (RN (RL (53,14,37,28,21,42)) (RL (19,76,50,69,3,28))) (RL (19,14,3,28,26,11)))) (RN (RN (RN (RL (28,67,24,69,20,11)) (RL (42,21,54,28,10,53))) (RL (19,13,17,11,3,28))) (RN (RN (RL (11,22,10,19,3,28)) (RL (28,3,52,11,12,19))) (RL (7,25,5,19,3,28)))))) (RN (RN (RN (RN (RN (RL (7,108,14,69,13,42)) (RL (42,21,40,7,10,53))) (RN (RL (11,21,25,19,3,28)) (RL (11,22,26,7,3,28)))) (RN (RN (RL (7,26,14,11,3,28)) (RL (7,25,21,11,3,28))) (RL (7,25,13,11,3,28)))) (RN (RN (RN (RL (19,13,17,7,3,28)) (RL (7,52,21,19,3,53))) (RL (11,50,10,19,3,42))) (RN (RN (RL (11,52,78,53,3,28)) (RL (28,3,24,7,52,11))) (RL (19,76,86,69,3,28))))) (RN (RN (RN (RN (RL (19,14,18,7,3,28)) (RL (19,13,25,7,3,28))) (RL (53,26,49,28,21,42))) (RN (RN (RL (7,108,38,69,37,42)) (RL (53,108,52,69,37,28))) (RL (7,108,22,69,21,42)))) (RN (RN (RN (RL (28,67,24,69,12,19)) (RL (53,10,52,11,21,42))) (RL (7,81,5,19,3,69))) (RN (RN (RL (42,21,50,28,10,53)) (RL (19,44,49,42,3,28))) (RL (7,90,78,11,3,28))))))))
theorem mtop_W : TabsP false mtop_R mtop_T mtop_t := ⟨cutsGoodT mtop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def mtop_D5 : BTree StP := BL []
theorem mtop_I5 : LevelNT false mtop_T 5 mtop_D5 := levelEmpty
noncomputable def mtop_G6x0:=[([w12,w13,w2,w136,w1,w5],0xa38ef6ee6eab7ef6ee6e27eab7e17e57e27eae7ef6ee6e37ea09e17e57e37ea3dec7ea5de6aea08e17ea7e57ea08ea9ea7e27ea08ee7ea7e37eaf6ee6e77e07ea2ee28ea77e18e07ea09e77e07e37ea577ea7e07e),([w0,w2,w3,w1,w76,w57],0xa1c5e6e47eaf6ee6e17e57ea447e17e57eab7ef6ee6e27ea3de77e27eab7e17e57e27ea1def6e37ea809e47e37ea09e17e57e37ea88ec7ea1dee6e07ea3de147ea9ee17e57e07ea68e18e07ea68ee7e07e37e),([w13,w2,w3,w1,w30,w57],0xa2cf6ee6e47ea28ef6ee6e57ea28e47e57e07eab7ef6ee6e27eaa9e77e27e07ea28eb7e57e27ea6def6e37ea09e77e07e37ea28e09e57e37ea88ec7eaa3de77e07ea5bedbea3dea9e27ea16aee7e37e),([w0,w2,w3,w1,w76,w218],0xa1c5e6e47ea38ef6ee6ea447e17e57eab7ef6ee6e27eafce77e27eab7e17e57e27ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eaf6ee6ea7e07ea147ea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37e),([w0,w2,w3,w106,w76,w5],0xa98ef6ee6ea38ef6ee6ea577e47e57eab7ef6ee6e27eafce77e27eab7e17e57e27ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37e),([w13,w2,w22,w1,w4,w57],0xaf6ee6e77e47ea28ef6ee6e57ea28e77e47e57ea2cf6ee6e27eaa9e77e47e07ea28e57e27e07ea6def6e37ea09e77e47e37ea28e09e57e37ea88ec7eaa68e58e77e47ea5bedbea68e58ea9e07ea168ee7e37e),([w0,w2,w136,w1,w4,w57],0xa5de5e6eaf6ee6e17e57eaede77e17e57ea1cf6ee6e27ea3de77e27ea417e57e27ea5def6e37ea5de77e37ea09e17e57e37ea3de837ea5dee6e07ea5de6aea2ee57e07ea168e27e07ea68ee7e07e37e),([w0,w52,w11,w19,w1,w5],0xa29ef6ee6e17eac9e58ea79e87eab7ef6ee6e27ea29eb7e17e27ea569e87eaf6ee6e77e37ea29e77e17e37ea9de88eaf9ec7eaf6ee6e67e07ea28e67ea9de87e07ea18e67e07ea77e67e37e),([w0,w2,w137,w81,w1,w5],0xa38ef6ee6ea2cf6ee6e27ea77e17e57e27eac9e58ea79ef7ea69e08eae7ef6ee6e37eaf9e17e57e37eaf9e77e27e37eaa9e88eaf6ee6ea7e07ea17ea7e57e07ea18ea7e07eafce99e07eae7ea7e07e37e)]
noncomputable def mtop_D6:=(BL mtop_G6x0)
set_option maxHeartbeats 0 in theorem mtop_C6x0 : K false mtop_T mtop_t 5 mtop_D5 mtop_G6x0 = true := rfl
theorem mtop_I6 : LevelNT false mtop_T 6 mtop_D6 := (LL mtop_B mtop_W mtop_I5 mtop_C6x0)
noncomputable def mtop_G7x0:=[([w0,w2,w186,w38,w1,w4,w5],0xa98ef6ee6ea38ef6ee6eaa8e77e17e57eab7ef6ee6e27eafce77e27eab7e17e57e27eafce0c1afce577ea79ef7eaad7ef6ee6e37eaa8ed7e77e37ead7e17e57e37eaf9ec7eafcefd37eaf6ee6ea7e07eaa8ea7e07ea17ea7e57e07ea18ea7e07eafce707ead7ea7e07e37e),([w0,w2,w11,w19,w1,w216,w5],0xa98ef6ee6ea38ef6ee6ea7de17e57ea7cec9eaa3ce79eab7ef6ee6e27eaab7e17e57e27ea69e08ead7ef6ee6e37ea7cd7e77e37ead7e17e57e37eacde88eaf9ec7eaf6ee6e67e07eafcea7e07ea17e67e57eafce67e07ea18e67e07ead7e67e07e37e),([w0,w2,w19,w3,w1,w76,w5],0xa82cf6ee6ea38ef6ee6ea77e47e17e57eab7ef6ee6e27eafce77e27eab7e17e57e27eafcec9eafce547ea5ee79eaad7ef6ee6e37ea2d7e47e37ead7e17e57e37ea88ec7ea22e08e88eaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07ea22e0ae08ead7ea7e07e37e),([w0,w2,w186,w3,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea77e47e17e57eab7ef6ee6e27eafce77e27eab7e17e57e27eafce1c4cafce53a79ef7eaad7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eafce8c37eaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07ea7ac0aead7ea7e07e37e),([w0,w2,w38,w19,w1,w4,w5],0xa98ef6ee6ea38ef6ee6eaa8e77e17e57ea0c1c9eafce577ea79ef7ea2cf6ee6e27ea7ca8e77e27eab7e17e57e27eab1ead7ef6ee6e37eaa8ed7e77e37ead7e17e57e37eafd88e97ea2f9e27eaf6ee6ea7e07eaa8ea7e07ea17ea7e57e07eafce707ea18ea7e07ead7ea7e07e37e),([w0,w21,w341,w3,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea77e47e17e57eab7ef6ee6e27eafce77e27eab7e17e57e27ea0c1c9ea69e08ea79ef7eaa2cd7ef6ee6ead7e77e47e37ead7e17e57e37ea88ec7ea70e88e97eaf6ee6e67e07ea77e47e67e07ea17e67e57ea18ea7e07eafce707ead7e67e07e37e),([w0,w21,w19,w3,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea77e47e17e57eab7ef6ee6e27eafce77e27eab7e17e57e27ea0c1c9ea69e08ea79ef7eaa2cd7ef6ee6ead7e77e47e37ea217e57e37ea88ec7ea1de88eaf6ee6e67e07ea77e47e67e07ea17e67e57ea18ea7e07eafce707ea2d7e67e07e),([w12,w13,w2,w11,w3,w1,w5],0xa38ef6ee6ead9ef6ee6eab9e17e57ea0bef6ee6eabde47e17e57eaae7ef6ee6e37ea09e17e57e37eaa9e88ea3deb8ea3de58ea17e67e57ea3dea7e67ea3de08eae7e97e67e37eaf6ee6e77e07ea7ee28ea1ae77e07ea6c77e47e07ea09e77e07e37ea5377e07e),([w0,w29,w3,w195,w1,w4,w5,w6],0xa58ea08eaf6e77eaf7ea38ea17e57ea82ca0c1cafce77ea457eaaae97ea48ef6ea1aea17e57ea39eabeeaadef6eaabea17e57eaa39ea97e07ea68ea78e07ea57e07ea87a68e07ea68e07e),([w12,w0,w2,w11,w19,w1,w5],0xa38ef6ee6eac9e58ea79ef7eab7ef6ee6e27eab7e17e57e27ea5369ead7ef6ee6e37ead7e17e57e37eaa9e88eaf9ec7ea6aef6ee6ea17e67e57eafcea7e67ea6ae18ea78ed7e67e37ea98ef6ee6ea7de28eafce08ea7c77e18ea7de77e37ea),([w0,w2,w3,w45,w1,w28,w6],0xac8ef7ea79ef7ea38ef6ee6e17ea2c08e47ea1c3f6e47ea938e47e17ea2dec7e97ea6b9ee6ea48e38ec7e17ea48ec7e77e47ea2dee7ea2f6e87ea38e17e87eaf9e77e47e37eac7e87e37ea2de97e07eaf6ee6e67e07ea38e17e67ea0c47e67e07ea68e48ec7e07ea67e87e07e37e),([w0,w2,w184,w22,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea28e77e47e57eab7ef6ee6e27eafce77e27ea28eb7e57e27ea0c1c9ea69e08eafcef7eaad7ef6ee6e37ead7e77e47e37ea28ed7e57e37ea88ec7ea50e88e97ea68ef6ee6ea68e77e47e67eaf8e67e57ea18ea7e67eafce7a7ea78ed7e67e37e),([w0,w2,w11,w19,w1,w15,w5],0xa7dee6e77ea29ef6ee6e17eaac9e58ea7de577ea79ef7eab7ef6ee6e27eaa29eb7e17e27ea5369ead7ef6ee6e37ea09de7de37ea29ed7e17e37eaa9e88eaf9ec7eaf6ee6e67e07ea3de77e67ea28e67eaede67e07ea18e67e07ead7e67e07e37e),([w0,w2,w100,w19,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea77e47e17e57eac9e58ea569e97ea79ef7ea82cf6ee6ea7c77e47e27eab7e17e57e27ea5c597e27ead7ef6ee6e37ead7e77e47e37ead7e17e57e37eaa9e88ea288e27eaf6ee6e67e07ea77e47e67e07ea17e67e57eafce67e07ea18e67ead7e67e07e37e)]
noncomputable def mtop_G7x1:=[([w13,w2,w3,w1,w40,w4,w5],0xa98ef6ee6ea2dea1e2ca3de77e47e07ea2def6ee6ea4ee28e77e47eaa8aef6ee6eab9e77e47e27ea2de6c07ea2deb9eae7ef6ee6e37ea09e77e47e37ea209e07e37ea2de09e37ea88ec7ea9de167ea08e77e47ea6de68e67e07ea9ee28e67eab9ea7e67e27ea1e7e67e37e),([w32,w21,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57ea1de97e27ead9ef6ee6ea39e77e47e27ea39e17e57e27ea1de59eaf6ee6e87e37ea89e77e47ea217e57e37ea6c7e37ea1de99ea0c1f6ee6ea77e47e67e07ea17e67e57ea739e27e07ea7267e87e),([w32,w2,w38,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6eaa8e77e17e57ea1ee297ead9ef6ee6ea6a8e77e27ea39e17e57e27ea5de59eaf6ee6e87e37eaa8e89e77ea17e87e57ea287e27e37ea5de97e07ea0c1f6ee6ea5a8ea7ea117ea7e57ea7639e07ea7a7e87e37e),([w48,w2,w3,w1,w4,w25,w6],0xac8e58ea69e08ea5d8e47ea7ea19ef7eaf6e17ea7e57ead8e47e17e57eaade97e27ea6b7ea7e27eaade1aeab7e17e57e27ea3de59eaadef6e37eab8e4ae37ea5ae17e57ea88ec7ea3de2c07ea1c78ef6ea7eaa8e78e07ea28e78ea68e18e07ea68e5ae07e37e),([w0,w2,w3,w1,w397,w4,w5],0xa98ef6ee6ea1c4cf6ee6ea5369eabaef6ee6ea2ee77e17ea2def7eab7ef6ee6e27eab9e77e47e27eafce6c7ea2deb7e27ea59ed7ef6ee6eae7ed7e77e47ea8ce7ed7e97eae9ee7ed7ea88ec7eaf6ee6e67e07ea77e47e67e07ea3ee767e07ea28e67ea18ea7e07ea59ed7e67e07e),([w13,w2,w3,w1,w30,w4,w5],0xa8def6ee6eaa1e2cf6ee6eaa38ef6ee6ea8de28e57ea8de28e07eab7ef6ee6e27ea3dea9e27ea3dea9e07ea28eb7e57e27eae7ef6ee6e37ea3de09e37ea209e07e37ea28e09e57e37ea88ec7ea3de0c1a3de08ea3de08eaf8e67e57eaa9ea7e67e27ea7e7e67e37e),([w13,w2,w3,w1,w41,w4,w5],0xa9aef6ee6e47ea8dea1e2ca8de6c07ea8def6ee6ea8de9aeaab7ef6ee6e27ea7eea9e27ea2dea9e27e07ea7eeb7e27eae7ef6ee6e37eab8e09e37ea8de207ea8de09e37ea88ec7ea2ee167ea2ee08ea90e67e07ea8de28e67eaa9ea7e67e27ea1e7e67e37e),([w0,w2,w137,w74,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea77e47e17e57ea2cf6ee6e27ea01defce27eaf8eb7e57e27eac9e58ea69e08ea79ef7eaaf9ef6ee6e37ea89e77e47eaf9e17e57e37ea88ec7eaa9e88ea99ef6ee6e07ea99e77e47e07ea99e17e57ea1de27e07ea1de99e07eacae99e07e),([w0,w2,w3,w1,w4,w457,w6],0xa5c8c5bea69e08ea4a479ea429ea417ea0de97e27ea6b7ee6e27ea0de48e27ea417eaede59ea4cf6e87e37eab8e4ae37ea429eac7e87e37ea1fe99ea4ce6e67e07eaa8e67e07ea428ea68e18e07ea67e87e07e37e)]
noncomputable def mtop_G7x2:=[([w63,w13,w2,w3,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea77e47e17e57ead9ef6ee6eaa9e77e47e27eaa9e17e57e27eae7ef6ee6e37ea09e77e47e37ea09e17e57e37ea88ec7ea1de58ea08e77e47ea17e67e57eaa9ea7e67e27eae7e97e67e37eaa1e2cf6ee6eaa2de28eaa1de237ea5c08e07e),([w32,w2,w22,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea28e77e47e57ea2de297ead9ef6ee6ea39e77e47e27ea628e57e27ea2de59eaf6ee6e87e37ea89e77e47ea28e87e57ea287e27e37ea2de97e67ea0c1f6ee6ea68e77e47e67eaf8e67e57ea7639e67ea767e87e37e),([w13,w0,w2,w3,w106,w4,w5],0xa98ef6ee6ea82cf6ee6ea77e47e17e57eab7ef6ee6e27eab9e77e47e27eab7e17e57e27eae7ef6ee6e37ea09e77e47e37ea209e17e37ea88ec7ea1dee6e07ea3de47e07ea9ee17e57e07eaf3e18e07ea0aee7e37ea1de5bea0eef7e77e47ea3eef7e17e57eaacb9ef7eaaca),([w70,w13,w2,w3,w1,w4,w5],0xa98ef6ee6eaf8ef6ee6e17eaf8e77e47e17ea8aef6ee6eab9e77e47e27eaf8eb9e17eae7ef6ee6e37ea09e77e47e37eaf8e09e17e37ea88ec7ea3de1e6ea08e77e47eaeaef7ea6b9e68e27ea168ee7e37ea82cf6ee6ea1dea8e07eaf3e28e07ea6c18e07ea2e7e07e37ea5c668e07e),([w48,w13,w2,w3,w1,w4,w5],0xad8ef6ee6e47ea38ef6ee6ead8e47e17e57eab7ef6ee6e27ea3de1aeab7e17e57e27eae7ef6ee6e37eab8e09e37ea09e17e57e37ea88ec7ea3de58ea3de5a7ea97e17ea7e57ea61aea7e27eae7e97ea7e37ea82cf6ee6ea6ca8e07ea9de28ea6c18e07ea209e07e37ea5c5a7e07e),([w58,w0,w2,w3,w1,w76,w5],0xa98ef6ee6ea38ef6ee6ea77e47e17e57eab7ef6ee6e27eafce77e27eab7e17e57e27ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37ea0fcee6eaa05ee57eaa22ea),([w0,w2,w3,w195,w1,w4,w5,w6],0xa58ea08eaf6e77eaf7ea38ea17e57ea5c8ca1c4ca65a957eaaae97ea48ef6ea1aea17e57ea65abeeaadef6eaabea17e57ea73a39ea97e07ea68ea78e07ea57e07ea72a68e07ea68e07e),([w13,w0,w2,w3,w403,w4,w5],0xad8ef6ee6e47ea82cf6ee6ead8e47e17e57eab7ef6ee6e27ea3dea9e27eab7e17e57e27eae7ef6ee6e37eab8e09e37ea9de217ea88ec7ea5dee6e07ea5de47e07ea8de17e57e07ea3de27e07ea0aee7e37ea5de58ea5de08eaf7e17e57eacdea9e27eaf0ea),([w294,w0,w2,w3,w1,w4,w5],0xa98ef6ee6eaf8ef6ee6e17eaf8e77e47e17eab7ef6ee6e27eab9e77e47e27eaf8eb7e17e27ead7ef6ee6e37ead7e77e47e37eaf8ed7e17e37ea88ec7ea68ef6ee6ea3de47e07ea3ae28ea68e18e07ea68ed7e07e37ea3ee1c4ca3ee53a3eef7ea6acb9e27ea8ce7e97e37ea),([w296,w0,w2,w3,w1,w4,w5],0xad8ef6ee6e47ea38ef6ee6ead8e47e17e57eab7ef6ee6e27eacde1aeab7e17e57e27eae7ef6ee6e37eab8e09e37ea09e17e57e37ea88ec7eaf6ee6ea7e07eaa8ea7e07ea17ea7e57e07ea18ea7e07eae7ea7e07e37eacde1c4cacde53acdef7ea6ac1ae27ea8c09e97e37ea),([w0,w2,w3,w1,w428,w4,w6],0xae8e08ea5c8c58ea53d8e47ea479ea417ea449ea3ee97e27ea48e77e47e27ea4a417ea6de59ead7e77e47e37ea4cd7ef6e37ea449ea88ec7ea3ee97e07ea78e77e47e07ea4c68ee6e07ea428ea68e18e07ea68ed7e07e37e),([w68,w13,w2,w3,w1,w4,w5],0xa9aef6ee6e47eaf8ef6ee6e17ea9aef8e17eab7ef6ee6e27ea3dea9e27eaf8eb7e17e27eae7ef6ee6e37eab8e09e37eaf8e09e17e37ea88ec7ea3de167ea3de567eaeae67ea3de67e27ea1e7e67e37ea82cf6ee6ea6ca8e07ea8de28e07ea1de18e07ea2e7e07e37ea5c567e07e),([w0,w52,w19,w3,w1,w4,w5],0xad8ef6ee6e47ea29ef6ee6e17ea29ed8e47eab7ef6ee6e27ea07de27ea29eb7e17e27eac9e58ea569e87ea79e87eaa82cf6ee6ea2b8ed7ea229e17e37ea88ec7ea9de88eaf6ee6e67e07eaa8e67e07ea28e67ea18ea7e07ea9de87e07ead7e67e37e)]
noncomputable def mtop_G7x3:=[([w0,w2,w3,w1,w424,w4,w5],0xa98ef6ee6ea1c4cc9ea5369e77ea38ef6ee6ea69e79e77e57ea79ef7e57eab7ef6ee6e27ea3ce69e77ea5c6b7e27ea79eb7e57e27ead7ef6ee6e37ea69ed7e77e37ea2688ea79ed7e57e37ea88ec7eaf6ee6e67e07ea69e77e67e07eafce67e07ea79e67e57ea18ea7e07ead7e67e07e37e),([w8,w13,w2,w11,w1,w4,w5],0xa98ef6ee6ea38ef6ee6eaede77e17e57ea8aef6ee6eaabde17e57e27eae7ef6ee6e37eadde77e37ea09e17e57e37ea4fec7ea3de58ea3de77ea7ea97e17ea7e57ea8be08eae7e97ea7e37eaa9ef6ee6e07eadde77e07ea28eb9ea6ca9e27e07ea2bea9ea6a9ea7e07e),([w58,w0,w2,w11,w1,w4,w5],0xa98ef6ee6ea38ef6ee6eaede77e17e57eab7ef6ee6e27eaab7e17e57e27ead7ef6ee6e37eacde77e37ead7e17e57e37eaf9ec7eaf6ee6ea7e07eafcea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37eafce58eafce53afcef7eafce53afcea9ea),([w13,w2,w22,w3,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea28e77e47e57ea2def6ee6ea3de77e47ea2de28e57eaa1e2cf6ee6ea3de77e07eaf3e28e57e07eaae7ef6ee6e37ea09e77e47e37ea28e09e57e37ea2de88ea288e07ea3de0c1a08e77e47eaf8e67e57eaceefdea7e67ea3de67e07ea7e7e67e37e),([w0,w2,w19,w3,w1,w30,w5],0xa2cf6ee6e47ea38ef6ee6ea28e77e47e57eab7ef6ee6e27eafce77e27ea28eb7e57e27ea0c1c9ea69e08ea49ef7eaad7ef6ee6e37ea2d7e47e37ea28ed7e57e37ea88ec7ea01e88e97ea6aef6ee6ea3ae77e47e67eaf8e67e57ea18ea7e67eafce7a7ea78ed7e67e37e),([w0,w38,w197,w1,w4,w5,w10],0xa58ef6ee6eaa8e08e77ea98ef6ee6ea17e87e57ea38ef6ee6eaa8e77e17e57ea1eefd87ea1eee7ee6ea1eee7e77ea1ee09e57eaf9ec7ead9ef6ee6eaa8ea9ec7e77eaa9ec7e17e57eaa2bea7e07eaf6ee6ea7e07eaa8ea7e07ea17ea7e57e07ea1ee59e07eaa9ec7ea7e07e),([w32,w2,w3,w1,w30,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea28e77e47e57ea0de97e27ead9ef6ee6ea639e77e27ea28e39e57e27ea6de59eaf6ee6e87e37ea289e47ea28e87e57eac7e87e37ea6de99ea0c1f6ee6ea33ae77e47eaf8e67e57ea739e67e27ea767e87e37e),([w0,w2,w184,w3,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea77e47e17e57eab7ef6ee6e27eafce77e27eab7e17e57e27ea1c4cc9ea5369eafcef7eaad7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7ea8c88e97eaf6ee6e67e07ea77e47e67e07ea17e67e57ea18ea7e07ea7ac67e07ead7e67e07e37e),([w0,w2,w22,w19,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea28e77e47e57ea0c1c9ea69e08ea49ef7ea2cf6ee6e27eafce77e27ea28eb7e57e27ea0dad7ef6ee6e37ead7e77e47e37ea28ed7e57e37ea50e88e97ea288e27ea68ef6ee6ea68e77e47e67eaf8e67e57eafce7a7ea18ea7e67ea78ed7e67e37e),([w32,w2,w3,w1,w398,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea28e77e47e57ea0de97e27ead9ef6ee6ea639e77e27ea28e39e57e27ea6de59eaf6ee6e87e37ea289e47ea28e87e57eac7e87e37ea6de99ea6aef6ee6ea33ae77e47eaf8e67e57ea39ea7e67e27ea78e67e87e37e)]
noncomputable def mtop_G7x4:=[([w0,w2,w3,w396,w4,w5,w6],0xa1e6eae8e08ea1e6ea5c8cf7eafce14ca5377e47eafce97e27ea1e6ea48e77e47e27ea1a1dee7eafce187ead7e77e47e37ea2d7e17e37eac7e87e37ea167ea168ea167ea168ea1a7ea178e),([w8,w68,w2,w11,w1,w5,w6],0xac8e58ea79ef7eaf8ef6ee6e17ea69e08ea1f6ee6e27ea1f8e17e27ea3dee7eaf6ee6e87e37eaf8e17e87eaf9ec7eae8ef7ea98ef6ee6ea28e77ea7ea17ae27ea0dea7e87ea3de99ead9ef6ee6ea28e67ea1567e27ea48e67e87e37ea65a7e67e),([w48,w29,w3,w1,w4,w5,w6],0xafce58ea69e08eafcef6e47ea19ef7eaade38ead8e47e17e57eafce97e27eafcef6e27eafce1aeab7e17e57e27eabeee7eaadef6e87e37ea0ee547e37ea17e87e57eaade627eafce82cafce0c1ca7a8e07ea28e78ea718e07ea887e07e37e),([w48,w0,w2,w3,w1,w108,w5,w6],0xa58ea69ea5d8eaf7eae6e57ea547ea97e27eab7e27ea61aea57e27eae7ea87e37ea4aea87ea87e37ea97ea7eaadeaa8eaf8e57ea18ea87e37ea2c77ea1c77eaa8ea0dea13a87e37ea),([w58,w0,w2,w3,w1,w4,w218],0xa98ef6ee6ea38ef6ee6ea77e47e17e57eab7ef6ee6e27eafce77e27eab7e17e57e27ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37eaa0fce47eafce5beaac3ea),([w8,w13,w2,w3,w1,w4,w57],0xaf6ee6e77e47eaf6ee6e17e57ea77e47e17e57ea8aef6ee6ea3de77e27eabde17e57e27ea1def6e37ea09e77e47e37ea09e17e57e37ea88ec7eaa68e58e77e47ea5be17e57ea8be68e58ea168ee7e37ea1de2ce6ea1de47e07ea9de28eaa2be0aea2c68e58e07e),([w12,w13,w2,w3,w1,w4,w57],0xa0bef6ee6eaf6ee6e17e57eabde47e17e57eab7ef6ee6e27ea3dea9e27eab7e17e57e27ea5def6e37eab8e09e37ea09e17e57e37ea88ec7eaa5de6aea5be17e57ea3dea9e27ea16aee7e37ea5de2ce6eaa2ee28ea1de18e07ea0ae09e37ea5de2c07e),([w58,w0,w2,w3,w1,w4,w57],0xaf6ee6e77e47eaf6ee6e17e57ea77e47e17e57eab7ef6ee6e27ea3de77e27eab7e17e57e27ea1def6e37ea09e77e47e37ea09e17e57e37ea88ec7ea1dee6e07ea3de47e07ea9ee17e57e07ea68e18e07ea68ee7e07e37eaa03de47ea1de5beaa1de837ea)]
noncomputable def mtop_G7x5:=[([w12,w13,w2,w3,w1,w143,w5],0xa0bef6ee6ea38ef6ee6eabdef8e47e57eab7ef6ee6e27ea03de27eab7e17e57e27eae7ef6ee6e37eab8ee7e37ea09e17e57e37ea88ec7ea5de6aeaafae08e17e57eafae08ea9e27eafae08ee7e37eaf6ee6e77e07eaa2ee28ea77e18e07ea09e77e07e37ea08e77e07e),([w0,w2,w102,w1,w65,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea19ef7ea38ef6ee6ead8ef8e47e57ea0ee97e27eab7ef6ee6e27eafce6548ea77e17e57e27ea5de59eaf9ef6ee6e37ea389e47eaf9e17e57e37ea88e77e27ea0ee97e07ea78ef6ee6e07ea378e47e07ea78e17e57eafae18e07ea0aecae),([w13,w2,w22,w1,w4,w5],0xa8de98ef6ee6ea2de38ef6ee6ea8de28e77e47e57ea2de2cf6ee6e27ea3dea9e77e47e07ea2de28e57e27e07ea2dee7ef6ee6e37ea3de09e77e47e37ea2de28e09e57e37ea2de288e07ea06de0c1e6ea3de08e77e47ea2de0d1f8ea3dea9ea7e67e07ea6c),([w0,w2,w3,w1,w399,w4,w5],0xa98ef6ee6ea1c4c2aea53d8e77ea38ef6ee6ea9ae29eaf8ef7e57eab7ef6ee6e27ead8ea9e77e27ea4ee6b7e27ea49eb7e27eae7ef6ee6e37ead8e09e77e37ea72e7e37eabde09e37ea88ec7ea3aef6ee6e07eabdefaea75c3ae07ea3aef8e57ea3ae18e07ea0aee7e37e)]
noncomputable def mtop_G7x6:=[([w0,w2,w3,w39,w56,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1dee7ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eafce97e07eaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37e),([w0,w2,w3,w39,w4,w5,w144],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eaacab7ef6ee6e27ea48e77e47e27eab7e17e57e27eaacad7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eaacaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37e),([w0,w2,w3,w39,w4,w5,w37],0xac8e58ea08e77e47ea98ef6ee6ea2cf7e17ea2cf6ee6e57ea77e47e17e57eaaca9e97eab7ef6ee6e27eaa9e77e47e27eab7e17e57e27eaacae7ef6ee6e37ea09e77e47e37ea09e17e57e37ea88ec7eaaca99ef6ee6e07ea99e77e47e07ea99e17e57e07ea1be18e07eae7e99e07e37e),([w0,w2,w3,w49,w4,w5,w37],0xac8e58ea69e08ead8ef6ee6e47ea5cf7e17ea2cf6ee6e57ead8e47e17e57ea7dea9e97e27eab7ef6ee6e27eacdea9e27eab7e17e57e27eaf0eae7ef6ee6e37eab8e89eaeee217ea88ec7eaf0ea99ef6ee6e07eaa8e99e07ea99e17e57ea1be18e07eae7e99e07e37e),([w0,w2,w3,w393,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea5c8cf7ea1c4cf6ee6ea53d8e47ea0de97e27eab7ef6ee6e27ea0de48e27ea6b7e57e27ea5dee7eaf6ee6e87e37eab8e89ea0de917eac7e87e37ea5de99eaf6ee6e67e07eaa8e67e07ea717e67e07ea18ea7e07ea67e87e07e37e),([w13,w2,w3,w1,w30,w5],0xa8de2cf6ee6e47ea6de38ef6ee6ea8de28e47e57e07ea9eeb7ef6ee6e27ea3dea9e77e27e07eabde3de28eb7e57e27ea6dee7ef6ee6e37ea3de209e07e37ea6de28e09e57e37ea3de88ec7ea06de0c1e6ea3de08e77e07ea6def8e67e57ea3dea9ea7e67e27ea6c),([w0,w29,w3,w367,w1,w5,w6],0xafce58ea19ef7eaade38ea82c08eafce0c1ca447e17e57eafceaae97eafce48ef6eab9e17e57eafce77e47ea1dee7ea1de87e37ea17e87e57ea3f9e77e47ea639e37eafce97e07eafce68ea78e17e57ea778e47e07eafce68e07ea68e87e07e37e),([w0,w2,w3,w39,w4,w5,w61],0xac8e58eae8e08ea98ef6ee6ea5cf7e57ea82cf6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27eaace7e97ead7ef6ee6e37ead7e77e47e37ea2d7e17e37ea88ec7eaac97e67e07eaf6ee6e67e07ea77e47e67e07ea17e67e57e07ea18ea7e07ead7e67e07e37e),([w0,w316,w3,w1,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea79ef7eabaef6ee6ea0ded8e17ea0de97e27eab7ef6ee6e27ea0de48e27ea0deb7e27ea9de5c8ca1c4cf6ee6ea53b8ea0de917e37ea6c7e37ea9de99eaf6ee6e67e07eaa8e67e07ea28e67ea18ea7e07ea767e07e37e),([w13,w0,w52,w3,w1,w4,w5],0xad8ef6ee6e47ea29ef6ee6e17ea29ed8e47eab7ef6ee6e27ea9dea9e27ea29eb7e17e27ea82cf6ee6ea2b8e09ea229e17e37ea88ec7ea8def6ee6e07ea8dea8e07ea8de28e07ea9de27e07ea0aee7e37ea9de58ea9de587ea9de87ea9de87e27ea8dee7e87e37ea),([w0,w2,w3,w39,w4,w5,w10],0xa58ef6ee6ea08e77e47ea98ef6ee6eaf7e17e57ea38ef6ee6ea77e47e17e57eafcec7e97eab7ef6ee6e27eaa9e77e47e27eab7e17e57e27eaa59ee7ef6ee6ea09ee7e77e47ea09ee7e17e57ea88ec7eaac97e67eaf6ee6e67e07ea77e47e67e07ea17e67e57e07ea18ea7e07ea59ee7e67e07e),([w0,w2,w3,w1,w56,w77,w6],0xac8e58eae8e08ea598ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1dee7ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eafce97e07eaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37e),([w0,w2,w3,w1,w56,w25,w6],0xac8e58ea2c08e47ea1c5e6e47ea19ef7eaf6ee6e17e57ea77e47e17e57ea1de97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1de59ea1def6e37ea4ae77e47e37ea4ae17e57e37ea88ec7ea1de97e07ea78ef6ee6e07ea78e77e47e07ea78e17e57ea68e18e07ea4ae68e07e37e),([w0,w2,w3,w49,w4,w5,w10],0xa58ef6ee6ea69e08ead8ef6ee6e47ea5cf7e17ea2cf6ee6e57ead8e47e17e57ea7dec7e97eab7ef6ee6e27eacdea9e27eab7e17e57e27eaa59ee7ef6ee6ea6beb8ee7ea8de217ea88ec7eaf0e97e67eaf6ee6e67e07eaa8e67e07ea17e67e57ea18ea7e07ea59ee7e67e07e),([w0,w2,w102,w1,w4,w25,w6],0xac8e58ea69e08ea3d8ef6e47ea19ef7eaf6ee6e17e57ead8e47e17e57eaade2c27ea61ce6e27eaade48e27ea417e57e27ea5de59ea5def6e37eab8e89ea5ae17e57ea88ec7ea5de97e07ea78ef6ee6e07eaa8e78e07ea78e17e57eaade27e07ea0ae5ae37e),([w0,w2,w3,w1,w4,w449,w6],0xa4de5c8cae8e08ea1c598ea79ef7ea4c938e17ea38e77e47e17ea4de97e27ea6e6e18ea48e77e47e27ea38eb7e17e27ea2de09ea1c34aead7e77e47e87ea38e17e87ead7ec7e87ea4de99ea4ce6e67e07ea77e47e67e07ea38e17e67ea68e18e07ea89e67e87e07e),([w0,w21,w3,w39,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea0c1f6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea48e77e47e27ea1b7e57e27ea1dee7eaf6ee6e87e37ead7e77e47e37ea1d7e17e37eac7e87e37eafce99eaf6ee6e67e07ea77e47e67e07ea717e67e07ea18ea7e07ea67e87e07e37e),([w0,w21,w3,w49,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea19ef7ea0c1f6ee6ea1d8e47e57ea0de97e27eab7ef6ee6e27ea0de48e27eab7e17e57e27ea5dee7eaf6ee6e87e37eab8e89ea117e87eac7e87e37ea5de99eaf6ee6e67e07eaa8e67e07ea717e67ea18ea7e07ea67e87e07e37e),([w0,w176,w3,w1,w4,w5,w10],0xa58ef6ee6ea69e08ead8ef6ee6e47ea79e87eabaef6ee6ea8ded8e17ea7dec7e87eab7ef6ee6e27ea9dea9e27ea9deb7e27eaa2ce7ef6ee6eab8e09ee7ea8de2e7ea88ec7ea9de87e07eaf6ee6e67e07eaa8e67e07ea28e67ea18ea7e07ea59ee7e67e)]
noncomputable def mtop_G7x7:=[([w0,w2,w19,w3,w106,w4,w5],0xa98ef6ee6ea82cf6ee6ea77e47e17e57eab7ef6ee6e27eafce77e27eab7e17e57e27ea5bec9eafce69eafcef7e57eaad7ef6ee6e37ead7e77e47e37ea2d7e17e37ea88ec7eaacf7e88eaf6ee6e67e07ea77e47e67e07ea17e67e57e07ea18ea7e07eaacf7e67e07ead7e67e07e37e),([w0,w2,w3,w39,w4,w77,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1dee7ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eafce97e07eaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37e),([w0,w2,w3,w39,w4,w25,w6],0xac8e58eae8e08eaf6ee6e77e47ea2cf7e57ea1cf6ee6e17ea77e47e17e57ea1de97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1de59ea1def6e37ea4ae77e47e37ea4ae17e57e37ea88ec7ea1de97e07ea78ef6ee6e07ea78e77e47e07ea78e17e57ea68e18e07ea68e5ae07e37e),([w0,w2,w3,w49,w4,w25,w6],0xac8e58ea69e08ea3d8ef6e47ea2cf7e57ea1cf6ee6e17ea4d8e47e57eaade97e27eab7ef6ee6e27eaade48e27eab7e17e57e27ea5de59ea5def6e37eab8e89ea45ae17ea88ec7ea5de97e07ea78ef6ee6e07eaa8e78e07ea478e17eaade27e07ea0ae5ae37e),([w0,w2,w3,w1,w4,w143,w57],0xa81c5e6ea5de5e6eaaf6ee6e17e57ea5bedbeaede77e17e57eab7ef6ee6e27ea03de27ea3de77e27eab7e17e57e27ea5def6e37ea81e7e37ea5de77e37ea09e17e57e37ea88ec7ea5dee6e07ea5de12ca5de6aea2ee57e07ea68e18e07ea68ee7e07e37e),([w13,w2,w3,w1,w31,w4,w57],0xaf6ee6e77e47ea6dea1e2ca03de6de07ea28ef6ee6e57ea28e77e47e57eaab7ef6ee6e27eaa9e77e47e27ea03de6de07ea28eb7e57e27ea6def6e37ea09e77e47e37ea6de07e37ea28e09e57e37ea88ec7eaa2ee77e47eaa5bedbea9ee58ea9e27ea6de1e7e),([w0,w2,w3,w1,w56,w5,w144],0xac8e58ea5e8e97ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1dee7ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eafce97e07eaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37e),([w0,w2,w3,w1,w56,w5,w37],0xac8e58ea2c597e47ea2cf6ee6e47eaf7e17e57ea38ef6ee6ea77e47e17e57eafcea9e97e27eab7ef6ee6e27eaa9e77e47e27eab7e17e57e27ea9ce7e97e37eae7ef6ee6e37ea09e77e47e37ea09e17e57e37ea88ec7ea1de97e07ea78ef6ee6e07ea78e77e47e07ea78e17e57ea1be18e07ea1bee7e07e37e),([w0,w2,w192,w1,w4,w5,w37],0xa4c8e97ea08e77e47ea98ef6ee6ea79ef7eaf8ef6ee6e17eaf8e77e47e17ea3ee5c627ea2cf6ee6e27eaa9e77e47e27eaf8eb7e17e27ea7c59e97ea09ef6ee6e37ea09e77e47e37eaf8e09e17e37ea288e27ea6de99e07ea99ef6ee6e07ea99e77e47e07ea28e99eacbe18e07ea09e99e07e37e),([w0,w2,w3,w1,w212,w5,w37],0xa4c8e97ea5c597e47ea2cf6ee6e47ea79ef7eaf8ef6ee6e17eaf8e77e47e17ea3eea9e97e27eab7ef6ee6e27eaa9e77e47e27eaf8eb7e17e27ea9c59e97ea09ef6ee6e37ea209e47e37eaf8e09e17e37ea88ec7ea6de99e07ea99ef6ee6e07ea99e77e47e07ea28e99eacbe18e07ea09e99e07e37e),([w0,w2,w102,w1,w4,w5,w37],0xac8e58ea69e08ead8ef6ee6e47eaf7e17e57ea38ef6ee6ead8e47e17e57ea7de5c627ea2cf6ee6e27eacdea9e27eab7e17e57e27ea7ce7e97e37eae7ef6ee6e37eab8e89eaeee17e37ea288e27ea5de99e07ea99ef6ee6e07eaa8e99e07ea99e17e57ea1be18e07eae7e99e07e37e),([w0,w2,w22,w45,w1,w5,w6],0xac8e58ea19ef7ea38ef6ee6eae8e08ea0c1f6ee6ea128e47e57eafce297ead9ef6ee6ea628ec7e57ea3c7e77e47ea2dee7eaf6ee6e87e37ea28e87e57eaf9e77e47e37eac7e87e37eafce99ea68ef6ee6eaf8e67e57ea768e47e67ea648ea7e67ea78e67e87e37e),([w0,w2,w22,w362,w1,w5,w6],0xac8e58ea19ef7ea38ef6ee6eae8e08ea0c1f6ee6ea128e47e57eafce297ead9ef6ee6ea28e48ec7e57ea3c7e77e47ea2dee7eaf6ee6e87e37ea28e87e57eaf9e77e47e37eac7e87e37eafce99ea68ef6ee6eaf8e67e57ea768e47e67ea48ec7ea7e67ea78e67e87e37e),([w0,w2,w3,w1,w56,w5,w61],0xac8e58ea5c597e47ea82cf6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea9ce7e97ead7ef6ee6e37ea2d7e47e37ead7e17e57e37ea88ec7ea22e78e97e07eaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37e),([w0,w2,w3,w49,w65,w5,w6],0xac8e58ea69e08ead8ef6ee6e47eae8ef7ea38ef6ee6ea5d8ef8e47eaaee97e27eab7ef6ee6e27ea7de48e47e27eab7e17e57e27ea5de59ea3bef6ee6e37ea389e47eaabe17e57e37ea88ec7ea5de97e07ea78ef6ee6e07ea378e47e07ea78e17e57ea3ae18e07ea0aecae),([w13,w0,w2,w3,w350,w1,w5],0xa38ef6ee6ea82cf6ee6ea77e47e17e57ead9ef6ee6eab9e17e57ea1ae77e47eae7ef6ee6e37ea09e17e57e37ea209e47e37eaa9e88ea1dee6e07ea9de57e07ea3de47e07ea1de8bea0aee7e37ea1de58eaf7e17e57ea08e77e47eafce68bea1dee7e37ea),([w0,w52,w11,w3,w1,w5,w10],0xa58ef6ee6ea79e87ea29ef6ee6e17ea09de87ead9ef6ee6ea29eb9e17ea69e08ead8ef6ee6e47ea29ed8e47e17eaaa59ef6ee6e77ea29ee7e77e17ea9de88eaedeb8ea9de87e07eaf6ee6e67e07ea28e67ea9dea7e07eaa8e67e07ea59e77e67e)]
noncomputable def mtop_G7x8:=[([w0,w2,w3,w81,w1,w25,w6],0xac8e58ea19ef7eaf6ee6e17e57ea2c08e47ea1c3f6e47ea77e47e17e57ea1deaae97ea639ee6eab9e17e57eaade77e47ea1de59ea1def6e37ea5ae17e57eaade77e37ea39e88ea1de97e07ea78ef6ee6e07ea78e17e57ea78e77e47e07ea1de7aea0ae5ae37e),([w0,w14,w2,w11,w19,w1,w5],0xa38ef6ee6eac9e58ea79ef7ea8b7ef6ee6eab7e17e57e27ea25327eae7ef6ee6e37ea7de17e37eaa9e88ea7de237ea2ae98ea7de29ea7de7c3a7c277e27eaaf6ee6e67e07ea17e67e57eacde97e67e07ea18e67e07eae7e67e07e37ea7de77e07e),([w32,w2,w3,w1,w4,w28,w6],0xac8ef7eae8e08ea98ef6ee6ea79ef7ea38ef6ee6e17ea38e77e47e17ea2de97e27ea6e6e18ea39e77e47e27ea39e38e17e27ea2de59ea2f6e87ea89e77e47ea38e17e87eac7e87e37ea2de97e07ea1cf6ee6e67ea77e47e67e07ea38e17e67ea0c39e27e07ea0c67e87e37e),([w32,w2,w3,w1,w4,w468,w6],0xac8ef7eae8e08ea98ef6ee6ea79ef7ea838ef6e17ea38e77e47e17ea2de97e27ea6d9ee6ea39e77e47e27ea39e38e17e27ea2de59ea2f6e87ea89e77e47ea38e17e87eac7e87e37ea2de97e07ea81ce6e67ea77e47e67e07ea38e17e67ea139e27e07ea167e87e37e),([w0,w2,w3,w371,w1,w4,w6],0xae8e08ea79ef7ea38e77e47e17ea5c8cf7ea5398ea4c938e17ea4de97e27ea48e77e47e27ea48e38e17e27ea61cd9ea2de88ead7e77e47e87ea38e17e87ea21c87ead7ec7e87ea4de99ea77e47e67e07ea38e17e67ea4ce6e67e07ea68e18e07ea88e67e87e07e)]
noncomputable def mtop_G7x9:=[([w12,w13,w2,w3,w24,w1,w5],0xa38ef6ee6ea2ae0beaab7ef6ee6e27ea49eb7e27eabdeb7e47eae7ef6ee6e37eabde09e37eab8e89ea88ec7eabde167eaf8e67e57eabdefaeaa9ea7e67e27ea1e7e67e37eaf6ee6e77e07ea8de9aeabde6c07ea77e18e07ea09e77e07e37ea5377e07e),([w0,w2,w3,w81,w1,w5,w37],0xac8e58eaf7e17e57ea38ef6ee6ea5c08e47ea2cf6ee6e47ea77e47e17e57ea01de6ad9ef6ee6eab9e17e57eacde77e47ea1dee7e37eae7ef6ee6e37ea1ee17e57e37eacde237eaa9e88ea1de99e07ea99ef6ee6e07ea99e17e57ea99e77e47e07ea1de1be07eae7e99e07e37e),([w9,w8,w2,w81,w1,w5,w6],0xac8e58ea19ef7ea38ef6ee6eae8e08ea98ef6ee6ea77e17e57e27ea1de59eafcef6ee6e37ea1ee17e57e37ea4fe77e27e37ea1de97e07ea48ef6ee6e07ea28e78eaa8e48e07ea2be39ea1de1bea1de7aea7ae17ea7e57ea7ae77ea7e27eaa639ea7e),([w0,w21,w3,w45,w1,w5,w6],0xac8e58ea19ef7ea38ef6ee6eae8e08ea0c1f6ee6ea147e17e57eafcec7e97ead9ef6ee6ea48ec7e17e57ea48ec7e77e47ea1dee7eaf6ee6e87e37ea217e57e37ea3f9e77e47ea6c7e37eafce99eaf6ee6e67e07ea17e67e57ea747e67e07ea48ec7ea7e07ea267e87e07e),([w0,w21,w3,w365,w1,w5,w6],0xac8e58ea19ef7ea38ef6ee6eae8e08ea0c1f6ee6ea147e17e57eafcec7e97ead9ef6ee6ea48ec7e17e57ea48ec7e77e47ea1dee7eaf6ee6e87e37ea17e87e57ea3f9e77e47ea6c7e37eafce99eaf6ee6e67e07ea17e67e57ea747e67e07ea48ec7ea7e07ea67e87e07e37e),([w13,w0,w2,w3,w1,w76,w5],0xa82cf6ee6ea38ef6ee6ea77e47e17e57eab7ef6ee6e27ea3de77e27eab7e17e57e27eae7ef6ee6e37ea209e47e37ea09e17e57e37ea88ec7ea1dee6e07ea3de47e07ea9ee17e57e07ea1de27e07ea0aee7e37ea01dee6eacde577e47ea9ee08e17e57ea22e1ae08e27ea22e08ee7e37ea),([w0,w2,w129,w11,w1,w5,w6],0xac8e58ea19ef7ea38ef6ee6ea69e08ea8aef6ee6ead8e17e57e27eafce97e77ea98ef6ee6ea28eb9eafcec7eaddee7eaf6ee6e87e37ea17e87e57eaf9ec7ea577e87e37eafce97ea7ea68ef6ee6ea68e17ea7e57ea0ae18ea7ea6368ea7ea0ae87e37e),([w0,w2,w38,w45,w1,w5,w6],0xac8e58ea19ef7ea38ef6ee6eae8e08ea0c1f6ee6ea1a8e17e57eafce297ead9ef6ee6ea48ec7e17e57ea65a8ec7eacdee7eaf6ee6e87e37ea17e87e57ea5f9e77e37eac7e87e37eafce97e07eaf6ee6ea7e07ea17ea7e57e07eaa8ea7e07ea63a7e07eaa7e87e07e37e),([w58,w0,w2,w3,w106,w4,w5],0xa98ef6ee6ea38ef6ee6ea77e47e17e57eab7ef6ee6e27eafce77e27eab7e17e57e27ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37eafce5bea0fce47eaaaaca),([w0,w2,w22,w39,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea0c1f6ee6ea28e77e47e57eafce97e27eab7ef6ee6e27ea48e77e47e27ea1b7e57e27ea2dee7eaf6ee6e87e37ead7e77e47e37ea128ed7e37eac7e87e37eafce99ea68ef6ee6ea68e77e47e67ea7f8e68e67ea18ea7e67ea78e67e87e37e),([w8,w13,w2,w18,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea29e77e47ea8aec9eabde77e27eaae7ef6ee6e37ea09e77e47e37eafde09e37ea88ec7eabde1a7ea08e77e47ea1f8ea7e57ea8bef7ea1e7ea7e37eaa9ef6ee6e07eaa8ea9e07eafdeb9ea2de6c27ea2bea9ea6a9ea7e07e),([w48,w2,w3,w1,w4,w28,w6],0xac8ef7ea69e08ea5a8ea7ea79ef7ea38ef6e17ea7ead8e38e47e17ea0de97e27ea618ea7ea0de1aea38eb7e17e27ea3dee7eaf6ea7e87eab8ed7e37ea38e17e87eac7e87e37ea3de2c07ea1cf6ea7e67ea0ca8e07ea28e67ea0c18e07ea67e87e07e37e),([w48,w91,w2,w3,w1,w4,w5,w6],0xa58ea08ead8e47eaf7eae6e57ea17e57ea97e27eab7e27ea1aea57e27ea59ea5aea4ae37ea17e37eac7ea58eaadea5a7ea17e57ea627eaa7e37eabc2a0c1caa8ea78ea18ea237ea5a7e),([w13,w0,w2,w136,w1,w4,w5],0xa98ef6ee6ea38ef6ee6eaede77e17e57ea82cf6ee6ea3de77e27eab7e17e57e27eae7ef6ee6e37ea5de77e37ea09e17e57e37ea3de237ea5dee6e07ea05de07ea2ee57e07eadde18e07ea0aee7e37ea05dee6ea5de08ea2ee17e57eafce08ea9e27ea5dee7e37ea),([w0,w29,w3,w1,w447,w5,w6],0xafce58ea82c08eafce0c1ca19ef7ea5ee38ea447e17e57eafce97e27eafcef6e27ea48e77e47e27eab7e17e57e27ea1dee7ea1def6e37ea577e47e37ead7e17e57e37ea39e88eafce97e07eafce68ea778e47e07ea78e17e57ea68e18e07ea68ed7e07e37e),([w0,w29,w369,w1,w4,w5,w6],0xafce58ea69e08eafcef6e47ea19ef7eaade38ead8e47e17e57eafce82cafce0c1cafce48e27ea417e57e27ea5dee7ea5de87e37ea0ee89e47ea17e87e57ea639e37eafce97e07eafce68eaa8e78e07ea78e17e57eafce727ea68e87e07e37e),([w13,w0,w2,w3,w1,w445,w5],0xa82cf6ee6eaf8ef6ee6e17eaf8e77e47e17eab7ef6ee6e27eaa9e77e47e27eaf8eb7e17e27eae7ef6ee6e37ea2e7e47e37eaf8e09e17e37ea88ec7ea2def6ee6e07ea3de47e07ea6de28ea3de27e07ea0aee7e37ea6de4e6ea597e77e47eaeaef7ea3eea9e97e27ea3c1e7e37ea)]
noncomputable def mtop_D7:=(BN (BN (BN (BL mtop_G7x0) (BL mtop_G7x1)) (BN (BN (BL mtop_G7x2) (BL mtop_G7x3)) (BL mtop_G7x4))) (BN (BN (BN (BL mtop_G7x5) (BL mtop_G7x6)) (BL mtop_G7x7)) (BN (BL mtop_G7x8) (BL mtop_G7x9))))
set_option maxHeartbeats 0 in theorem mtop_C7x0 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x1 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x2 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x3 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x4 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x5 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x6 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x7 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x8 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x9 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x9 = true := rfl
theorem mtop_I7 : LevelNT false mtop_T 7 mtop_D7 := (LN (LN (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x0) (LL mtop_B mtop_W mtop_I6 mtop_C7x1)) (LN (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x2) (LL mtop_B mtop_W mtop_I6 mtop_C7x3)) (LL mtop_B mtop_W mtop_I6 mtop_C7x4))) (LN (LN (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x5) (LL mtop_B mtop_W mtop_I6 mtop_C7x6)) (LL mtop_B mtop_W mtop_I6 mtop_C7x7)) (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x8) (LL mtop_B mtop_W mtop_I6 mtop_C7x9))))
noncomputable def mtop_G8x0:=[([w0,w2,w331,w3,w1,w4,w5,w6],0xa1e6ea69e08ea1e6ea179ea1e6e17ea117ea8ee97e27ea1e6eaede48e27ea117ea5c8cf7ea8ee1c4ca1a128eafce618ea8dee7ea1f6eab8ed7e87ea129ead7ec7e87ea2587ea167ea1f6e67ea167ea167ea1a7ea7567ea178e),([w0,w2,w129,w3,w1,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea19ef7ea38ef6ee6ead8e47e17e57eafce97e27ea8aef6ee6ea0fce27ea9de57e27eafce5c8ca1c4cf6ee6ea53a8ea0de28ea76c7eaddee7eaf6ee6e87e37eab8e89ea17e87e57eac7e87e37ea2587e37eafce97ea7ea68ef6ee6eaa8e68ea7ea68e17ea7e57ea0ae18ea7ea7668ea7ea0ae87e37e),([w20,w0,w2,w19,w3,w1,w4,w5],0xa98ef6ee6eaf8ef6ee6e17eaf8e77e47e17eab7ef6ee6e27ea3de77e27eaf8eb7e17e27ea0c4c9ea69e08ea79ef7eaad7ef6ee6e37ead7e77e47e37eaf8ed7e17e37ea88ec7ea60e88e97eaf6ee6e67e07ea77e47e67e07ea28e67ea68e18e07ea5ee707ead7e67e07e37ea2de2ce6ea3dea8eaafce7c18ea2def7ea2de237ea),([w32,w2,w3,w1,w31,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea0de297ea0deb5ee6ea00de47ea19ef7ea38ef6ee6ea28e77e47e57eaa0de97e27ead9ef6ee6ea39e77e47e27ea00de6a28e39e57e27ea6de59eaf6ee6e87e37ea89e77e47ea00de1de2a28e87e57eac7e87e37ea6de99ea0c4f6ee6ea3ae77e47e67eaa28e67ea739e67e27ea767e87e37e),([w0,w2,w3,w1,w400,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea5c8c08ea0ee1c4ca0ee75a19ef7ea38ef6ee6eab8e28e77e57ea0ee557ea0ee97e27eab7ef6ee6e27eab8e48e77e27eafce648e27ea28eb7e57e27ea8de09ea4aef6ee6eab8e89ea0ee73a28e89ed7e57eaf9ec7ea0ee99eadaef6ee6ea3aeb8e77e67ea7578e67ea28e67ea18ea7e67ea89e78ed7e67e),([w0,w2,w334,w22,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea0de28e57eafceaae97ead9ef6ee6eafce1aea28eb9e57ea0d50e08ea0c1f6ee6eaa4de128e57eaa3dee7eaf6ee6e87e37ea0de77e37ea28e87e57ea39e87e37ea2def9eafce99ea68ef6ee6eafce77e67eaf8e67e57eafcea7e67eafce767ea78e67e87e37e),([w0,w2,w181,w3,w1,w4,w5,w6],0xac8e58ea69e08ea0bef6ee6ea19ef7ea38ef6ee6ea7de17e57eafce97e27eab7ef6ee6e27eafce48e27eab7e17e57e27ea5c8c08ea1c4cf6ee6ea75b8ea0de28ea2618ea5dee7ead7ef6ee6e37eab8ed7e37ead7e17e57e37ea88ec7ea63d7e37eafce99ea0aef6ee6e67eaa8e0ae67ea17e67e57ea18ea7e67ea75a7e67ea78ed7e67e37e),([w0,w2,w38,w3,w1,w4,w5,w10],0xa0c1f6ee6ea5a8e97e77ea98ef6ee6eaf7e17e57ea38ef6ee6eaa8e77e17e57ea0fceb1eacdef6ee6ea9c77eabde3de17e57ea0fceb1eabd2cf6ee6ea9c77eabde2de17e57eaaa59ee7ef6ee6eaa8e09ee7e77ea09ee7e17e57eacde88ea1ee1de2e7ea6c07eaf6ee6ea7e07eaa8ea7e07ea17ea7e57e07ea6ca7ea6ca7ea59ee7ea7e07e),([w0,w2,w3,w45,w1,w210,w5,w6],0xac8e58ea0def7ea0de8e6ea79ef7ea29ef6ee6e17eaa369ea39aeaa3a0dec7e97ead9ef6ee6eafce648ec7ea29e48ec7e17ea347ea8dee7eaf6ee6e87e37ea8de87ea29e17e87ea3b8eac7e87e37ea8de97e07eaf6ee6e67e07ea0de67ea28e67ea3a8ea48ec7ea7e07ea67e87e07e37e),([w0,w2,w3,w45,w1,w15,w5,w6],0xac8e58ea0def7ea0de8e6ea79ef7ea29ef6ee6e17eaa369ea43aa347ea0dec7e97ead9ef6ee6eafce648ec7ea29e48ec7e17ea347ea8dee7eaf6ee6e87e37ea8de87ea29e17e87ea3b8eac7e87e37ea8de97e07eaf6ee6e67e07ea0de67ea28e67ea13a48ec7ea7e07ea67e87e07e37e),([w0,w2,w3,w370,w1,w4,w5,w6],0xac8e58ea69e08ea9aef6ee6e47ea79ef7ea29ef6ee6e17ea9ae29ea5c8cf7ea0de1c4ca0de65a0de63a0dec7e97ead9ef6ee6ea0de48e47ea29e48ec7e17ea6548ec7ea8de88ea88ef6ee6e87eab8ef9e87ea29e17e87ea2587ea88ec7ea8de97e07eaf6ee6e67e07eaa8e67e07ea28e67ea0de67ea48ec7ea7e07ea88e67e87e07e),([w0,w2,w3,w364,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea79ef7eabaef6ee6ea4beb8e77ea5c8c08ea2de1c4ca65b8e77ea2de39a2dec7e97ead9ef6ee6eab8e48ec7e77ea4be48ec7ea6548ec7ea2de09ea5aef6ee6eab8ed7e87eae9e87ea4de3f9ead7ec7e87ea2de97e07eaf6ee6e67e07eab8e77e67e07ea28e67ea4de67ea48ec7ea7e07ea6ee87e07e),([w0,w2,w3,w1,w404,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea5c8cf7eafce1c4cafce75a19ef7ea38ef6ee6ea28e77e47e57eaafce97e27eab7ef6ee6e27ea48e77e47e27eafce648ea28eb7e57e27ea6dee7eaf6ee6e87e37ead7e77e47e37eafce72a28e87e57eac7e87e37eafce99eadaef6ee6ea3ae77e47e67ea7578ea28e67ea18ea7e67ea78e67e87e37e),([w9,w8,w2,w11,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6eaede77e17e57ea7be08ea1f6ee6e27eaa117e57e27eadde59eafcef6ee6e37eadde77e37ea4fe17e57e37ea4fec7eadde97e07ea48ef6ee6e07eadde77e07ea28e78ea748e27e07ea2be39ea3de1bea3de68ea3de77ea7ea68e17ea7e57ea3de7aeaa639ea7e)]
noncomputable def mtop_G8x1:=[([w0,w2,w3,w74,w1,w4,w25,w6],0xac8e58eae8e08eaf6ee6e77e47ea19ef7eaf6ee6e17e57ea77e47e17e57ea1decc2ca1de6e6ea0ade47eaadedbea1deaae97ea639ee6eaade77e47eaade17e57eaa1de59ea1def6e37ea89e77e47ea5ae17e57ea1de88ea39e88ea1de97e07ea78ef6ee6e07ea78e77e47e07ea78e17e57ea1decc07ea1de7aea0ae5ae37e),([w0,w2,w329,w3,w1,w4,w5,w6],0xa1e6eae8e08ea1e6ea179ea1e6e17ea117ea4de97e27ea1e6eab9e77e47e27ea117ea4de5c8ca4de1c4ca53a8ea128ea1a2dee7ea1f6ead7e77e47e87ea149ead7ec7e87ea26d7e87ea167ea1f6e67ea167ea167ea1a7ea168ea0aecae),([w0,w2,w330,w3,w1,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea19ef7ea38ef6ee6ead8e47e17e57eafce97e27eab7ef6ee6e27eafce1aeab7e17e57e27eafce5c8ca1c4cf6ee6ea75a8ea0de28ea7618eaddee7eaf6ee6e87e37eab8ed7e37ea17e87e57eac7e87e37ea2587e37eafce99ea68ef6ee6eaa8e68e67ea17e67e57ea18ea7e67ea75a7e67ea0ae87e37e),([w0,w2,w3,w59,w1,w209,w5,w6],0xa1e6ea0def7ea0de0c1a179ea1e6e17eaa369ea13aa3a0de97e18ea1e6eafce648e18ea117ea347ea7eee7ea1f6ea9defce87ea1e9ea3b8ea39e87e37ea107ea167e07ea167ea167ea13a1a7ea107e),([w0,w2,w3,w59,w1,w15,w5,w6],0xa1e6ea0def7ea0de0c1a179ea1e6e17eaa369ea43aa117ea0de97e18ea1e6eafce648e18ea117ea347eaedee7ea1f6ea9defce87ea129ea3b8ea39e87e37ea107ea167e07ea167ea167ea13a1a7ea107e),([w0,w2,w3,w354,w1,w4,w5,w6],0xa1e6ea69e08ea1e6ea179ea1e6e17ea117ea5c8cf7ea1e6ea1a117ea0de97e18ea1e6ea0de48e18ea117ea6548e18ea3dee7ea1f6eab8ed7e37ea1f8ea0de237ea39e87e37ea107ea167e07ea167ea167ea7567ea7ae18ea107e),([w0,w2,w3,w349,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea79ef7eaf8ef6ee6e17eaa8ef8e77e17ea5c8cf7ea1c4cf6ee6ea65a8e77ea73f8e17ea4de97e18ead9ef6ee6eaa8e48e77e18eaf8e48e17e18ea6548e18ea3dee7eaf6ee6e87e37eaa8ed7e77e37eaf8e17e87ea4de237ea39e87e37ea4de99eaf6ee6e67e07eaa8e67e07ea28e67ea4de767ea68e18e07ea67e87e07e37e),([w0,w2,w19,w3,w1,w4,w54,w5],0xa74e2cf6ee6ea98ef6ee6eaa38ef6ee6ea5eef8e57eaa8e77e17e57eab7ef6ee6e27ea0fce27eafce77e27eab7e17e57e27ea0c1c9ea0fce5afce53a79ef7eaad7ef6ee6e37ea1de2d7e37eaa8ed7e77e37ead7e17e57e37ea88ec7eafd88e97ea68ef6ee6eaafaea8ea3ae17e57ea68e18e07eafce707ea68ed7e07e37e),([w0,w2,w3,w1,w4,w458,w5,w6],0xa4f6ea5c8cf7ea0de1c4ca69e08ea0de447ea4a479ea429e17ea428ea417ea0de97e27ea0de427eafce618ea0de48e27ea417eabeee7ea4f6eafee287eab8ed7e37ea429eac7e87e37ea107ea1467ea167ea167ea167ea168ea107e),([w0,w16,w2,w19,w3,w1,w4,w5],0xa8f6ea8e6ea2ee77e17ea8f6ea2ee77e27ea2deb7e27ea8c9ea69e08ea79ef7eaa82f6ea7de247ea2a2d7ea2d7ea8e6eaedeb8eaa71e7cc7ea2de7c9aa8f6ea77e47e67e07ea28e67ea18ea7e07eafde107ea9de207ea2defce67e)]
noncomputable def mtop_G8x2:=[([w9,w0,w2,w137,w3,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea77e47e17e57eab7ef6ee6e27ea3de77e27eab7e17e57e27ea1c9e97ea69e08ea79ef7eaafcef6ee6e37ea89e77e47ea9de17e37ea88ec7ea288e97ea78ef6ee6e07ea78e77e47e07ea78e17e57ea1de27e07eaeca0aecaea1de2ce6ea0ee7de77e47ea3ee7de17e57ea01de27eaecaa),([w9,w0,w2,w19,w3,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea77e47e17e57eab7ef6ee6e27ea3de77e27eab7e17e57e27ea1c9e97ea69e08ea79ef7eaafce2f6ea237ea9de217ea237ea237ea78ef6ee6e07ea78e77e47e07ea78e17e57ea1de27e07ea7ec78e07ea2a1de2ce6ea0ee7de77e47ea7de2de17e57ea1de7c27ea1de7c97eaa),([w0,w2,w3,w59,w1,w4,w5,w10],0xa0c1f6ee6eacde08eacdef6ee6eaf7e17e57ea38ef6ee6eaedebde17e57ea5de5c08eabd2cf6ee6eaa8debde17e57ea7c18eab7ef6ee6e18ea7ca9eab7e17e18e57ea7ca9eaa59ee7ef6ee6eacde09ee7ea09ee7e17e57ea5de209ee7eaa9e88ea6c07eaf6ee6e67e07ea6c67ea17e67e57ea6c67ea18ea7e07ea59ee7e67e07e),([w0,w7,w2,w3,w1,w4,w28,w6],0xac8ef7eae8e08ea98ef6ee6ea79ef7ea38ef6ee6e17ea38e77e47e17ea2de97e27ea6e6e18ea48e77e47e27ea38eb7e17e27ea2dee7ea2d7ef6e37ead7e77e47e37ea38ed7e17e37ea88ec7ea2de2c97ea4dec9eaaeeb8ea4de49eaaa2de97e07eaf6ee6e67e07ea77e47e67e07ea38e17e67ea68e18e07ead7e67e07e37ea5ee0c07e),([w0,w14,w2,w3,w1,w4,w28,w6],0xac8ef7ea69e08ea53a8ea79ef7ea38ef6ee6e17ead8e38e47e17ea0de97e27eaf6ee6e18ea0de48e27ea38eb7e17e27ea3dee7ea2f6e87eab8e89ea38e17e87eac7e87e37ea0de2c97ea4de1c2aeaa0de29ea0dec7eaa3de99eaf6ee6e67e07eaa8e67e07ea38e17e67ea68e18e07ea67e87e07e37ea0de0c07e),([w0,w21,w11,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea0de17e57eafceaae97ead9ef6ee6eafce1aeab9e17e57ea70ead08ea0c1f6ee6eaa4de117e57eaacdee7eaf6ee6e87e37ea0de377ea17e87e57ea639e37eacdef9eafce99eaf6ee6e67e07eafce67e07ea17e67e57eafcea7e07eafce767ea67e87e07e37e),([w0,w29,w3,w1,w4,w15,w5,w6],0xa4f6ea82cf7eaade0c1ca69e08eaade447eaa479ea429e17eaa4aade97e27eaade427eaade48e27eaade48e27ea417eabeee7ea4f6eafeefce87ea8fe53a429ea39e87e37ea107ea168ea178ea178ea178ea168ea107e),([w32,w2,w3,w24,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea9ae29ea0de44e2a0de2aeaaa0de97e27ead9ef6ee6ead8e39e77e27ea49e39e27ea0de639ea8de59eaf6ee6e87e37ead8e89e77ea8de87ea1de289eac7e87e37ea8de97e07ea4f6ee6e67ea0de377eaf8e67e57ea1ee3aea139e27e07ea167e87e37e),([w0,w2,w3,w1,w204,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6eafce5c8cafce1c4cafce53a19ef7ea38ef6ee6ea28e77e47e57eaafce97e27ead9ef6ee6ea39e77e47e27eafce76a28e39e57e27ea6dee7eaf6ee6e87e37ea89e77e47eafce72a28e87e57eac7e87e37eafce99eadaef6ee6ea3ae77e47e67eafce76a28e67ea18ea7e67ea78e67e87e37e),([w0,w2,w18,w19,w3,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea29e77e47ea2def6ee6ea7de77e47ea1ce49ea4c9e97ea69e08ea49ef7eaa82cc9ea7de77e47eaaac0ead7ef6ee6e37ead7e77e47e37ea2ded7e37ea7cb7ea3c688ea71e288eaf6ee6e67e07ea77e47e67e07eaf8e67e57ea5eea7e07ea5ee107eafce67ead7e67e07e37e),([w0,w2,w11,w3,w1,w15,w5,w10],0xa58ef6ee6ea9de597e77ea9c77ea79ef7ea29ef6ee6e17eaa0ede97ead9ef6ee6ea9c77ea29eb9e17ea69e08ea9aef6ee6e47eaa3c29e47e17eaaa59ee7ef6ee6ea09de9ca29e09ee7e17eaa9e88eaedeb8eaede67e07eaf6ee6e67e07ea3de77e67ea28e67eaedea7e07eaa8e67e07ea59ee7e67e07e),([w0,w2,w332,w19,w3,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea77e47e17e57eab7ef6ee6e27eafce77e27eab7e17e57e27ea4c9e97ea69e08ea79ef7eaa82cc9eafce69eaaaad7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7ea3c88e97ea71eaf6ee6e67e07ea77e47e67e07ea17e67e57ea18ea7e07eafce107eafce67ead7e67e07e37e),([w0,w2,w100,w3,w1,w4,w5,w10],0xa58ef6ee6ea597e77e47ea98ef6ee6eaf7e17e57ea38ef6ee6ea77e47e17e57ea01de97ead9ef6ee6ea1ae77e47eab9e17e57ea1de5c97ea82cf6ee6ea9c77ea2de17e57eaaa59ee7ef6ee6ea09ee7e77e47ea09ee7e17e57eaa9e88ea1de2e7ea1de67e07eaf6ee6e67e07ea77e47e67e07ea17e67e57ea1dea7e07ea1de67ea59ee7e67e07e)]
noncomputable def mtop_G8x3:=[([w9,w8,w16,w3,w1,w4,w5,w6],0xa1e6eae8e08ea1e6ea179ea1e6e17ea117ea4de97e27ea1e6ea4fe77e47e27ea117ea159ea1f6e37ea189eaa188ea4de297ea1e6eaa8e78e07ea128eaa12bea9de09ea1e6ead7e77e47e87ea2fe87ea1eea7e87e27ea17a2a7e87e07e),([w9,w8,w2,w3,w1,w4,w5,w10],0xa197ef6ee6ea08e77e47ea98ef6ee6eaf7e17e57ea38ef6ee6ea77e47e17e57ea1de97e27ea8aef6ee6eadde77e27eafde57e27eaa1def6ee6eafbe77e47eafde17e57ea88ec7ea1de207ea78ef6ee6e07eaa8e78e07ea28e78eaa1de207eaa1de68ea68e77e47ea7ea68e17ea7e57ea1de7aeaa7c2a7e07e),([w0,w2,w80,w11,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6eaede77e17e57ea7be08ea1f6ee6e27eaa117e57e27eafceaae97ead9ef6ee6eafce53a28eb9ea75327eaddee7eaf6ee6e87e37eadde77e37ea17e87e57ea2f9e27ea39e87e37eafce99ea68ef6ee6eafce77e67ea17e67e57ea70ae67e27ea648ea7e67ea0ae87e37e),([w20,w48,w2,w3,w1,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea79ef7eaf8ef6ee6e17ead8ef8e47e17ea0de97e27eab7ef6ee6e27ea0de1aeaf8eb7e17e27ea3dee7eaf6ee6e87e37eab8ed7e37eaf8e17e87eac7e87e37ea3de99ea0c4f6ee6ea7a8e07ea28e67ea718e07ea67e87e07e37ea1bef7ea00dea7ea5a8ea7eaa618ea7ea0dea7e87ea0de59),([w0,w29,w3,w1,w17,w4,w5,w6],0xa4f6eae8e08ea4de447ea4de82ca4de0c1caade77e47ea479ea449e17ea417eaa4de97e27ea4de427eab9e77e47e27eaa4a9fee7ea4f6ead7e77e47e37ea6de6d7ea449eaade627ea107ea168ea178ea168ea178ea168ea107e),([w0,w2,w3,w194,w1,w4,w5,w145],0xa4f6eae8e08ea4e6ea979ea49e6ea917ea4de5c2a4de82ca0de77e47ea917ea4dec7ea4e6ea0de77e47ea917eaa7c88e97e87ea4f6ead7e77e47e87ea9e9ea2de2d7ead7ec7e87ea107ea1467ea167ea167ea168ea1a7ea107e),([w0,w2,w3,w198,w1,w4,w5,w110],0xac8e58ea369ea3d8ea19ef7ea38ef6ee6ea347ea0de5c2a82cf6ee6ea347ea0de17e57eafcec7ea0def6ee6ea347ea0de17e57eaa7ce7e97eaf6ee6e87e37ea3b8ea17e87e57ea29c87e37eac7e87e37eacde97e99eaf6ee6e67e07ea3a8ea17e67e57ea3dea7e07ea0dec7e07ea67e87e07e37e),([w0,w2,w11,w3,w358,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea6ee19ea38ef6ee6eaede5377eacdeaae97ead9ef6ee6eacde1aea3de648e57eabc208ea84f6ee6eaa2de3917eaacde09ea5aef6ee6eacde77e87eadde387ea39ed7e87ea2def9eacde97e99eaf6ee6e67e07ea3de67e07ea17e67e57eadde48ea7ea2de167e07ea3de87e07e),([w9,w8,w2,w3,w1,w4,w5,w37],0xac8e58ea08e77e47ea98ef6ee6eaf7e17e57ea38ef6ee6ea77e47e17e57ea1de97e27ea8aef6ee6ea3de77e27eabde17e57e27ea1de59ea1def6e37ea89e77e47ea9de17e37ea88ec7ea1de207ea78ef6ee6e07eaa8e78e07ea28e78eaa22be07eaa1debceacbe1be77e47eacbe1be17e57ea1de9beaa1de207e),([w13,w0,w2,w11,w3,w1,w4,w5],0xa98ef6ee6ea38ef6ee6eaede77e17e57ead9ef6ee6ea3de1aeab9e17e57ea82cf6ee6eaabde6de17e57eaae7ef6ee6e37ea3de77e37ea09e17e57e37eaa9e88ea3de237eaddef6ee6e07ea03de07ea7ee17e57e07ea03de07ea0dde1de6c07ea0aee7e37ea3de58ea3de53af7e17e57ea03de6a3de08ea00ee7e97e37ea)]
noncomputable def mtop_G8x4:=[([w8,w13,w0,w2,w3,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea77e47e17e57ea8aef6ee6ea3de77e27eabde17e57e27eae7ef6ee6e37ea09e77e47e37ea09e17e57e37ea88ec7ea1def6ee6ea3de77e47ea3de6c17ea6cafc6ca1de0c1a08e77e47eaf7e17e57eadc68bea6caaa1e2cf6ee6ea3dea8ea9de28eaa2ec2beaadc),([w0,w2,w3,w59,w374,w1,w5,w6],0xac8e58ea19ef7ea38ef6ee6ea0ee08ea0ee0c1a0ee157ea3e8ea398ea3b8eaa0ee97e18eab7ef6ee6e18eab7e17e18e57eafce648e18ea3b8eacde09ea4aef6ee6ea3be17e57eaa3af9e39ea0ee99eaf6ee6e67e07ea17e67e57ea1de778e07ea377ea18ea7e07ea8ce67e07e),([w12,w13,w0,w2,w3,w1,w4,w5],0xa0bef6ee6ea38ef6ee6eabde47e17e57eab7ef6ee6e27ea3dea9e27eab7e17e57e27eae7ef6ee6e37eab8e09e37ea09e17e57e37ea88ec7ea5def6ee6ea6ca3de6c17ea3de18eaed6ca5de0c1a5de53af7e17e57eafcea9e97e27ea6caaa1e2cf6ee6eaa2ee28ea3de18ea7d209e37eaa7d5c53),([w0,w29,w3,w372,w1,w4,w5,w6],0xa1de58eae8e08ea1def6e47ea19ef7eaade38ea77e47e17e57ea1de82ca1de0c1ca01defce47ea1de457ea1deaae97ea1de39ef6eaade77e47eaade17e57eaa1de88ea1de88e87eaf9e77e47e87ea17e87e57eaa39e88ea1de97e07ea1de68ea78e77e47e07ea78e17e57ea1de87a1de68e07ea68e88e87e07e),([w0,w29,w3,w1,w4,w27,w5,w6],0xafce58eafce82cafce0c1ca69e08eafcef6e47eaa19ef7eaade38eaade417ead8e47e17e57eafce97e27eafcef6e27eaafce1aeab7e17e57e27eabeee7eaadef6e87e37ea5de537ea0ee5347ea17e87e57eaade627eafce97e07eafce68ea0fce7aa8e78e07ea78e17e57ea68e18e07ea68e87e07e37e),([w58,w13,w0,w2,w3,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea77e47e17e57eab7ef6ee6e27ea3de77e27eab7e17e57e27eae7ef6ee6e37ea09e77e47e37ea09e17e57e37ea88ec7ea1dee6e07ea3de47e07ea9ee17e57e07eadc18e07ea0aee7e37ea01dee6eacde0ee77e47ea9ee3ee17e57ea1de8beaecaa1de82ca03de47ea09de57eaaecaa),([w295,w13,w0,w2,w3,w1,w4,w5],0xad8ef6ee6e47ea38ef6ee6ead8e47e17e57eab7ef6ee6e27ea3dea9e27eab7e17e57e27eae7ef6ee6e37eab8e09e37ea09e17e57e37ea88ec7ea5dee6e07ea8da8e07ea8de17e57e07ea3de27e07ea0aee7e37ea5de58ea5de08eaf7e17e57eacdea9e27ea7daa5de82caa09de57ea3de1aea7daa),([w68,w0,w2,w11,w3,w1,w5,w6],0xac8e58ea79ef7eaf8ef6ee6e17ea0deaae97ead9ef6ee6eaf8eb9e17ea69e08ea1f6ee6e47ea1f8e47e17eaa3dee7eaf6ee6e87e37eaf8e17e87ea39e87e37eab8ef9ea3de99ea6aef6ee6ea28e67ea03de67ea16ae47ea78e67e87e37eae8ef7ea98ef6ee6ea328e77ea6b9e77ea0de13a0de77e87ea),([w9,w70,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea1f6ee6e47ea79ef7eaf8ef6ee6e17eaf8e77e47e17ea3de97e27ea1f6ee6e27eab9e77e47e27eaf8eb9e17ea3de59ea4def6ee6e37ea89e77e47ea1f8e17e37ea88ec7ea3de297ea78ef6ee6e07eaa8e78e07ea28e78ea718e07ea2cae07ea3decbea3de68ea0de68e77e47ea3aeeaea3de627eaa2668e07e),([w9,w48,w2,w3,w1,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea19ef7ea38ef6ee6ead8e47e17e57ea3de97e27eab7ef6ee6e27ea3de1aeab7e17e57e27ea3de59eafcef6ee6e37eab8e89ea9de17e37ea88ec7ea3de297ea78ef6ee6e07ea7a8e07ea28e78ea718e07ea22be07ea3de1bea03deadea7ea3de5a7ea0de17e57ea3de627eaa25a7e07e),([w12,w0,w2,w11,w3,w1,w5,w10],0xa58ef6ee6eaf7e17e57ea38ef6ee6ea03de97ead9ef6ee6eab9e17e57ea69e08ea0bef6ee6eabde47e17e57eaaa59ee7ef6ee6ea09ee7e17e57eaa9e88ea3deb8ea03de67ea6aef6ee6ea17e67e57ea3dea7e67ea6aea8ea78e59ee7e67eacde08e77ea98ef6ee6ea7ee28ea7c1ae77ea6c7c77e47eacde09ee7e77ea),([w0,w2,w3,w1,w4,w452,w5,w6],0xac8e58eafce5c8ca1c4cf6ee6ea69e08ead8ef6ee6e47ea75a8ea19ef7ea38ef6ee6ea0de28ead8e47e17e57eafce97e27eab7ef6ee6e27ea7618eafce1aeab7e17e57e27eacdee7eaf6ee6e87e37ea7de237eab8ed7e37ea17e87e57eac7e87e37eafce97e07eaf6ee6ea7e07ea4c5a7e07eaa8ea7e07ea17ea7e57e07ea18ea7e07eaa7e87e07e37e),([w0,w2,w11,w19,w1,w4,w5],0xafce98ef6ee6ea7de38ef6ee6ea07de77e17e57eafcec9e58ea0fce5377ea7de79ef7eafce82cf6ee6eaa7deb7e17e57e27ea1dacded7ef6ee6e37ea00ee7ded7e77e37ea2eed7e17e57e37ea94eacde2f9e27eafcef6ee6e67e07ea0fce77e67e07ea3defce17e67e57ea0fce97e67e07eafce18e67e07ea3ded7e67e07e37e)]
noncomputable def mtop_G8x5:=[([w0,w2,w3,w193,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6eaaee17e57ea5c8c08ea1c4cf6ee6eaaee65afce9f8e57eaaeeaae97ead9ef6ee6eaaee1aeab9e17e57ea6539ea3de59eaf9ef6ee6e37eaaee89e77eaf9e17e57e37ea73f9e37ea39e88ea3de97e07ea78ef6ee6e07eaaee78e77e07ea78e17e57ea7278e07ea3de7aea0aecae),([w0,w2,w3,w1,w40,w4,w5,w10],0xa197ef6ee6ea08e77e47ea98ef6ee6ea02de5ca2debd2ca3de9c77e47ea2def7ea2def6ee6ea4ee28e77e47eaa2de97e27ea8aef6ee6eab9e77e47e27ea2de6c27ea2deb9eaa59ee7ef6ee6ea09ee7e77e47ea2de209ea2de09ee7ea88ec7ea09de1a68ef6ee6ea68e77e47e67eab0e7c68e67ea28e67ea18ea7e67ea78e59ee7e67e),([w0,w2,w3,w1,w26,w4,w28,w6],0xa42ae8e08ea4e6ea30e2cf7ea0c21cf6ea0ded8e47ea9bbea49e6ea929eaa2de97e27ea4e6ea48e77e47e27ea2deb7e27ea949ea2dee7ea2f6e87ea89e77e47eaa9ac7e87e37ea107ea1467ea167ea107ea167ea168ea107e),([w0,w2,w22,w1,w4,w27,w5,w6],0xac8e58eafce50e97ea0c1f6ee6ea69e08ead8ef6ee6e47eaa19ef7ea38ef6ee6ea0de128ead8e28e47e57eafce97e27eab7ef6ee6e27eaafce53a628e57e27ea3dee7eaf6ee6e87e37ea7de4de87e37eab8ed7e37ea28e87e57eac7e87e37eafce99ea68ef6ee6eafce7a7eaa8e68e67eaf8e67e57ea18ea7e67ea78e67e87e37e),([w9,w8,w2,w3,w1,w4,w25,w6],0xac8e58eae8e08eaf6ee6e77e47ea19ef7eaf6ee6e17e57ea77e47e17e57ea1de97e27ea8aef6ee6ea3de77e27eabde17e57e27ea1de59ea1de737ea89e77e47ea9de17e37ea88ec7ea1de97e07ea78ef6ee6e07eaa8e78e07ea28e78eaa2be0aea1debceaaade68e77e47ea9ee68e17e57ea1de7aeaa1decc07e),([w0,w2,w3,w24,w40,w4,w5,w6],0xa1e6eae8e08ea1e6ea0de97e57ea0de457ea53d8e77eaf3e1a12aeaaa0de97e27ea1e6ead8eb9e77e27ea1a128ea4eee7ea1f6ead8ed7e77e37ea2eed7e57e37ea2de89eac7e87e37ea167ea1f6e67ea167ea168ea128ea1a7ea178e),([w0,w2,w3,w1,w203,w4,w5,w6],0xa1e6eae8e08ea1e6eafce5c8ca1e6ea53a8e77ea119ea1e6e57ea128ea128eafce97e27ea1e6ea3cea8e77ea1a128ea3dee7ea1f6eaa8ed7e77e37eafce237ea157eac7e87e37ea1a7ea1f6ea7ea1a7ea1a7ea168e57ea1a7ea3de137e),([w0,w2,w19,w3,w1,w31,w4,w5],0xa98ef6ee6eafce74e2ca0fce47ea38ef6ee6ea28e77e47e57eaab7ef6ee6e27eafce77e27ea0fce27ea28eb7e57e27ea0c4c9ea69e08ea0fce7afcef7eaad7ef6ee6e37ead7e77e47e37ea01defce2a28ed7e57e37ea88ec7eab0e88e97eadaef6ee6ea3ae77e47e67eaa28e67ea18ea7e67eafce7a7ea78ed7e67e37e),([w0,w2,w3,w1,w401,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47eafce5c8ca1c4cf6ee6eafce75a19ef7ea38ef6ee6ead8e28e47e57ea0de528eafce97e27eab7ef6ee6e27eafce1aeafce76a28eb7e57e27ea3dee7eaf6ee6e87e37eab8ed7e37ea7de237ea28e87e57eac7e87e37eafce99eadaef6ee6ea3aea8e67ea75a7e67eaf8e67e57ea18ea7e67ea78e67e87e37e),([w0,w2,w3,w1,w405,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea0de5c8ca0de1c4ca0de75a0def7ea0def6ee6ea0ded8e47eaa0de97e27eab7ef6ee6e27ea0deb9e27ea0de76a0deb7e27ea9dee7eaf6ee6e87e37eab8ed7e37ea09de2a0de28e87eac7e87e37ea9de99eadaef6ee6ea3aea8e67ea0de75a28e67ea18ea7e67ea78e67e87e37e)]
noncomputable def mtop_G8x6:=[([w0,w2,w3,w352,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6eab8e77e17e57ea5c8c08ea1c4cf6ee6ea0ee65afce9f8e57ea0ee97e18eab7ef6ee6e18eab8e48e77e18eab7e17e18e57ea6548e18eacde59ead7ef6ee6e37eab8ed7e37ead7e17e57e37ea63d7e37ea39e88ea0ee99eaf6ee6e67e07eab8e77e67e07ea17e67e57ea7578e07ea7ae18ead7e67e07e37e),([w0,w2,w3,w1,w30,w4,w5,w10],0xa0c1f6ee6eacd3a8def6ee6eacd3abd2cf6ee6eaa28ef7e57ea38ef6ee6ea8de28e57ea8de28e57eafcec7e97eab7ef6ee6e27ea3dea9e27ea3dea9e27ea28eb7e57e27eaa59ee7ef6ee6ea3de09ee7ea5de209ee7ea28e09ee7e57ea88ec7ea0cd6ca6aef6ee6ea6c67ea6c67eaf8e67e57ea18ea7e67ea78e59ee7e67e),([w0,w2,w22,w1,w17,w4,w5,w6],0xa1e6eae8e08ea1e6ea4de50e97ea4de0c1a0de77e47ea15cea1f6ee6ea128eaa4de97e27ea1e6eab9e77e47e27eaa128ea2dee7ea1f6ead7e77e47e37ea2ded7e37ea149eac7e87e37ea167ea1f6e67ea167ea168ea167ea1a7ea178e),([w0,w2,w3,w1,w41,w4,w5,w10],0xa197ef6ee6ea69e08ea9aef6ee6e47ea8de5c97ea8debd2ca8de6c47ea8def7ea8def6ee6ea8de9aeaa7dec7e97eab7ef6ee6e27ea7eea9e27ea2de7ca9e27ea7eeb7e27eaa59ee7ef6ee6eab8e09ee7ea08de2a8de09ee7ea88ec7ea02ee1a6aef6ee6ea3aea8e67eab0e9c67ea28e67ea18ea7e67ea78e59ee7e67e),([w32,w2,w3,w1,w4,w54,w5,w6],0xac8e58ea5de297ea5def6ee6eae8e08ea98ef6ee6eaa19ef7ea38ef6ee6ea0def8e57eaa8e77e17e57ea1ee97e27ead9ef6ee6ea01ee6aa8e39e77e27ea39e17e57e27ea5de59eaf6ee6e87e37ea1de287e37eaa8e89e77ea17e87e57eac7e87e37ea5de97e07ea0c1f6ee6eaa53a8ea3ae17e57ea739e27e07ea768e87e37e),([w0,w2,w3,w368,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6eaa8e77e17e57ea1ee5c8ca1c4cf6ee6ea1ee65afce9f8e57ea1eec7e97ead9ef6ee6eaa8e39ec7e77ea39ec7e17e57ea1ee65a3de59eaf6ee6e87e37eaa8e89e77ea17e87e57ea2587e37eac7e87e37ea1ee97e07ea68ef6ee6eafaea8ea3ae17e57ea1ee76a68e39ec7e07ea68e87e07e37e),([w0,w2,w19,w3,w24,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea9ae29ea82c2aeaaab7ef6ee6e27ea7de77e27ea49eb7e27ea7deb7e27ea4c9e97ea7de53a49ef7ea07de3aad7ef6ee6e37ead8ed7e77e37ea2eed7e37eafce289ea88ec7ea3c88e97eaf6ee6e67e07ea7de77e67eaf8e67e57eafce3aea18ea7e07ea2ee107ead7e67e07e37e),([w0,w2,w3,w1,w75,w4,w5,w6],0xac8e58ea3e8ea398ea5c8cf7ea4de1c4ca347ea4def7ea4def6ee6ea347eaa4de97e27ead9ef6ee6ea347eafce648e27ea4de48e27ea2dee7eaf6ee6e87e37ea377ea4de287ea2de87eac7e87e37ea4de99ea68ef6ee6ea377ea4de67ea28e67ea18ea7e67ea78e67e87e37e),([w0,w21,w3,w1,w4,w47,w5,w6],0xac8e58ea70ead08ea0ee0c1ae8e08ea98ef6ee6eaa19ef7ea38ef6ee6ea0ee157eab8e77e17e57ea0ee97e27eab7ef6ee6e27ea1defce48e27eab8e48e77e27eab7e17e57e27ea5de09ea4aef6ee6eaa53b8ea289e17e57eaf9ec7ea0ee99eaf6ee6e67e07ea1de778e07eab8e77e67e07ea17e67e57ea18ea7e07ea2d7e67e07e),([w0,w2,w22,w363,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea28e77e47e57ea2de50e97ea2de0c1a02defce47ea2de157ea2de297ead9ef6ee6ea39ec7e77e47ea28e39ec7e57eaa2de88ea88ef6ee6e87eaf9e77e47e87ea28e87e57eaa88ec7ea2de97e67ea68ef6ee6ea68e77e47e67eaf8e67e57ea06de2de7a39ec7ea7e67ea78e88e67e87e),([w0,w2,w3,w1,w30,w15,w5,w6],0xa1e6ea01ecdf7ea0de0c1a369ea43aa12cea1f6ee6eaa347ea0de97e27ea1e6ea0de48e27ea347ea128ea8dee7ea1f6ea8de87ea3b8ea129eac7e87e37ea167ea1f6e67ea167ea39a167ea1a7ea178e),([w0,w2,w3,w1,w41,w4,w5,w6],0xa1e6ea369ea13a5c8cf7ea0de1c4ca1a0def7ea1f6ee6ea347eaa0de97e27ea1e6ea347eafce648e27ea128ea8dee7ea1f6ea3b8ea8de87ea0de137eac7e87e37ea167ea1f6e67ea13a7567ea167ea1a7ea178e)]
noncomputable def mtop_G8x7:=[([w0,w2,w3,w74,w1,w4,w5,w37],0xac8e58ea08e77e47ea98ef6ee6eaf7e17e57ea38ef6ee6ea77e47e17e57ea1de5c2a1de2ce6ea0cde47eaceef8e57ea01de6ad9ef6ee6eacde77e47eacee17e57eaa1de59ea1def6e37ea89e77e47ea1ee17e57e37ea1de237eaa9e88ea1de99e07ea99ef6ee6e07ea99e77e47e07ea99e17e57ea1de207ea1de9beacae99e07e),([w9,w8,w2,w74,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57ea1de97e27ea8aef6ee6ea0dde1de27eafdef8e57e27ea1de59ea1def6e37ea89e77e47ea1ee17e57e37ea88ec7ea1de97e07ea39ef6ee6e07eaa8e39e07ea28e78eaa2be39ea1de9bea1de7aea9be7ae77e47ea9be7ae17e57eaaa67ae39e),([w0,w2,w11,w3,w1,w4,w25,w6],0xac8e58eae8e08eaade53a19ef7eaf6ee6e17e57eaade17e57eaadeaae97ea639ee6eaade1aeab9e17e57eacc2c08ea1de1c3f6eaa6de417e57eaa3de59eaadef6e37eaade77e37ea5ae17e57ea39e88eaadecc37ea3de97e07ea78ef6ee6e07eaade78e77ea78e17e57ea3de68e07ea1de31e68e07ea68e5ae07e37e),([w0,w2,w3,w35,w1,w30,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea28e77e47e57ea0de01e97ea0de0c1a0de63a0de157ea0dec7e97ead9ef6ee6ea639ec7e77ea28e39ec7e57eaa3de88ea88ef6ee6e87ea2f9e47e87ea28e87e57eaa88ec7ea1ee99ea6aef6ee6ea3ae77e47e67eaf8e67e57ea06de0de7a39ec7ea7e67ea78e88e67e87e),([w0,w21,w3,w366,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57ea1de70e97ea1de0c1a01defce47ea1de157ea1dec7e97ead9ef6ee6ea39ec7e77e47ea39ec7e17e57eaa1de88ea88ef6ee6e87eaf9e77e47e87ea17e87e57eaa88ec7ea1de99eaf6ee6e67e07ea77e47e67e07ea17e67e57ea01de7a39ec7ea7e07ea88e67e87e07e),([w0,w2,w22,w1,w4,w15,w5,w6],0xa1e6ea0d50ef7ea0de0c1a69e08ea1e6eaa12cea1f6ee6eaa1a0de97e27ea1e6ea0de548ea0de53a128ea8dee7ea1f6ea8de87eab8ed7e37ea129eac7e87e37ea167ea1f6e67ea167ea167ea167ea1a7ea178e),([w0,w2,w3,w1,w30,w17,w5,w6],0xa1e6ea4de01e97ea4de0c1ae8e08ea1e6ea0de63a15cea1f6ee6eaa128ea4de97e27ea1e6eaa6b9e77e27ea1a3dee7ea1f6ea6ded7e37ead7e77e47e37ea149eac7e87e37ea167ea1f6e67ea13aea167ea167ea1a7ea178e),([w0,w2,w22,w1,w4,w451,w5,w6],0xac8e58eafce50e97ea0c1f6ee6ea69e08ead8ef6ee6e47eaa19ef7ea38ef6ee6ea0de128ead8e28e47e57eafce97e27eab7ef6ee6e27eaafce1aea28eb7e57e27ea3dee7eaf6ee6e87e37ea7de4de87e37eab8ed7e37ea28e87e57eac7e87e37eafce99ea68ef6ee6eafce7a7eaa8e68e67eaf8e67e57ea18ea7e67ea78e67e87e37e),([w0,w2,w3,w1,w30,w27,w5,w6],0xac8e58eafce01e97ea0c1f6ee6ea369ea3d8eaa19ef7ea38ef6ee6ea0de128ea347eafce97e27eab7ef6ee6e27eaa63a28eb7e57e27ea3dee7eaf6ee6e87e37ea7de4de87e37ea3b8ea28e87e57eac7e87e37eafce99ea6aef6ee6eafce7a7ea3a8eaf8e67e57ea18ea7e67ea78e67e87e37e),([w0,w2,w3,w1,w30,w437,w5,w6],0xac8e58eafce01e97ea0c1f6ee6ea369ea3d8eaa19ef7ea38ef6ee6ea0de128ea347eafce97e27eab7ef6ee6e27eaa3a28eb7e57e27ea3dee7eaf6ee6e87e37ea7de4de87e37ea3b8ea28e87e57eac7e87e37eafce99ea6aef6ee6eafce7a7ea3a8eaf8e67e57ea18ea7e67ea78e67e87e37e),([w0,w2,w22,w35,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea28e77e47e57ea2de50e97ea2de0c1a02defce47ea2de157ea2de297ead9ef6ee6ea39ec7e77e47ea628ec7e57eaa2de88ea88ef6ee6e87eaf9e77e47e87ea28e87e57eaa88ec7ea2de97e67ea68ef6ee6ea68e77e47e67eaf8e67e57ea06de2de7a639ea7e67ea78e88e67e87e),([w0,w2,w3,w1,w429,w4,w5,w6],0xa4f6eae8e08ea4de447ea4de5c8ca4de1c4ca53a8ea479ea449e17ea417ea428ea4de97e27ea4de427eab9e77e47e27ea4a417eabeee7ea4f6ead7e77e47e37ea6ded7e37ea449eac7e87e37ea107ea168ea16aea168ea428ea168ea107e),([w289,w32,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea79ef7eaf8ef6ee6e17eaf8e77e47e17ea2de97e27ead9ef6ee6ea39e77e47e27eaf8e39e17e27ea2de59eaf6ee6e87e37ea89e77e47eaf8e17e87eac7e87e37ea2de97e07ea4f6ee6e67ea77e47e67e07ea28e67ea139e27e07ea167e87e37ea2def7ea02de8a0dea8eaa2de627ea2de237ea)]
noncomputable def mtop_G8x8:=[([w0,w2,w3,w1,w4,w65,w5,w37],0xac8e58ea5c2597ea1de2cf6ee6ea5de597ea98ef6ee6eaaf7e17e57ea38ef6ee6eabde1def8e57eaede77e17e57ea0eea9e97e27eab7ef6ee6e27eacdea9ea3de77e27eab7e17e57e27ea9c59e97ea09ef6ee6e37ea6c209e37ea5de77e37ea09e17e57e37ea88ec7ea5de97e07ea78ef6ee6e07ea6c278e07ea5de78e07ea78e17e57eacbe18e07ea0ae09e37e),([w0,w2,w3,w1,w4,w27,w25,w6],0xac8e58eaadecc2ca5de5e6ea69e08ea53d8e47eaa19ef7eaf6ee6e17e57eaade417ead8e47e17e57eaade97e27ea6b7ee6e27eaaade1aeab7e17e57e27ea3de59eaadef6e37ea5de88eab8e4ae37ea5ae17e57ea88ec7ea3de97e07ea78ef6ee6e07ea03de07eaa8e78e07ea78e17e57ea68e18e07ea68e5ae07e37e),([w0,w2,w3,w359,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea28e77e47e57ea0de5c8ca0de1c4ca0de53a0de657ea0dec7e97ead9ef6ee6ea39ec7e77e47ea28e39ec7e57ea0de76a8de88ea88ef6ee6e87eaf9e77e47e87ea28e87e57ea0de72a88ec7ea1ee99eadaef6ee6ea3ae77e47e67ea28e67ea0de76a39ec7ea7e67ea78e88e67e87e),([w0,w2,w3,w1,w30,w41,w5,w6],0xa1e6ea01ecdf7ea0de0c1a369ea13aa0def7ea1f6ee6eaa3a0de97e27ea1e6ea0de48e27ea347ea128ea8dee7ea1f6ea8de87ea3b8ea0de137eac7e87e37ea167ea1f6e67ea167ea13a167ea1a7ea178e),([w0,w2,w3,w41,w4,w5,w42,w6],0xa128ea1e6eaa69e08ea13a1e6ea2cf7e38ea13a0de1c4ca1a0de97e27ea0de148ea1e6ea0de48e27ea49e48e27ea8dee7ea128ea8ee187eab8ed7e37eabae38e87eac7e87e37ea167ea167ea16aea167ea167ea1a7ea178e),([w13,w0,w2,w3,w1,w4,w15,w5],0xaede82ca9aef6ee6e47eaa29ef6ee6e17eaa9ae29eab7ef6ee6e27ea3dea9e27eaedea9e27ea29eb7e17e27eae7ef6ee6e37ea0ede2ab8e09e37ea29e09e17e37ea88ec7ea8def6ee6e07ea0ede07ea8dea8e07ea8de28e07eaede27e07ea0aee7e37eaede4e6ea3de1de597eaede53aedef7eaede97e27eae0e1e7e37ea),([w0,w2,w3,w1,w17,w4,w25,w6],0xa4e6eae8e08ea4e6eaadecc2ca03ee4aade77e47ea479ea49e6ea417eaaade97e27ea4e6eab9e77e47e27eaa4a3de59ea4f6ea4ae77e47e37ea6de4ae37ea449ea88ec7ea3de97e07ea4e6ea78e77e47e07ea3de68e07ea428ea68e18e07ea68e5ae07e37e),([w0,w2,w3,w40,w4,w5,w42,w6],0xa128ea1e6eaae8e08ea0de177ea1e6ea4de2c38ea4de1c4ca4de1c4ca29e77e47ea4de97e27ea4deb9ea1e6eab9e77e47e27ea1a2dee7ea128ea4de187ead7e77e47e37eabae38ed7e37eac7e87e37ea167ea167ea168ea167ea168ea1a7ea178e),([w0,w2,w38,w35,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6eaa8e77e17e57ea1eefd97ea1ee0c1a01eefce5a1ee157ea1ee297ead9ef6ee6ea6a8ec7e77ea39ec7e17e57eaacde88ea88ef6ee6e87eaa8ef9e77e87ea17e87e57eaa88ec7e87ea1ee97e07eaf6ee6ea7e07eaa8ea7e07ea17ea7e57e07ea01ee7a639ea7e07ea88ea7e87e07e),([w0,w29,w11,w3,w1,w4,w5,w6],0xafce58eae8e08eafcef6e77ea19ef7eaade38eaade17e57eafceaae97eafce48ef6eafce1aeab9e17e57ea82c08eafce0c1caa4de417e57eaabeee7eaadef6e87e37eaade377ea17e87e57ea639e37ea0fcef9eafce97e07eafce68eafce78e07ea78e17e57eafce68e07eafce768ea68e87e07e37e),([w48,w0,w2,w3,w1,w4,w5,w42,w6],0xaf7ea58eaa08ea05ad8e47eaf7eaa38ea38e47ea97e27ea61aeab7e27ea1aeab7e27eae7ea87ea87e37ead7e37ea87ea87e37ea97ea7ea0deaadeaa8eaf8ea7ea18ea87e37ea3c2cafce1ca1c4caa8ea0dea18ea837ea),([w58,w0,w2,w3,w1,w4,w5],0xafce98ef6ee6ea5ee38ef6ee6ea2ee77e47e17e57eafceb7ef6ee6e27ea0fce77e47e27ea5eeb7e17e57e27ea1ded7ef6ee6e37eacded7e77e47e37eafded7e17e57e37ea1de88ec7eafcef6ee6ea7e07eafce77e47ea7e07ea5ee17ea7e57e07eafce18ea7e07eafceecd7ea7ea0fce1c4ce6ea0fce5347ea05eef7e57eaaeca),([w0,w2,w3,w59,w1,w47,w5,w6],0xac8e58ea0ee08ea0ee0c1a19ef7ea38ef6ee6ea0ee157ea3e8ea398eaa3b8ea0ee97e18eab7ef6ee6e18eafce648e18eab7e17e18e57ea3b8eacde09ea4aef6ee6eaa89ed7e17e57ea23af9e39ea0ee99eaf6ee6e67e07ea1de778e07ea17e67e57ea377ea18ea7e07ea89ed7e67e07e),([w0,w21,w3,w1,w4,w448,w5,w6],0xac8e58ea70ead08ea0ee0c1ae8e08ea98ef6ee6eaa19ef7ea38ef6ee6ea0ee157eab8e77e17e57ea0ee97e27eab7ef6ee6e27ea1defce48e27eab8e48e77e27eab7e17e57e27ea5de09ea4aef6ee6eaab8e89ea89ed7e17e57eaf9ec7ea0ee99eaf6ee6e67e07ea1de778e07eab8e77e67e07ea17e67e57ea18ea7e07ea89ed7e67e07e),([w0,w29,w3,w1,w4,w450,w5,w6],0xa0ee58ea82c08ea0ee0c1cae8e08ea0eef6e77eaa19ef7ea8fe38ea0ee457ea8fe17e57ea0ee97e27ea0eef6e27ea1defce48e27ea0ee77e27eab7e17e57e27ea5de09ea5de4aeaa5de89ea89ed7e17e57eaf9e39ea0ee97e07ea0ee68ea8778e07ea0ee78e07ea78e17e57ea68e18e07ea89e68ed7e07e),([w8,w13,w2,w3,w1,w4,w5],0xadde98ef6ee6eafde38ef6ee6ea4eeede77e47e17e57ea1de8aef6ee6ea0dde77e47e27ea0fde17e57e27ea1dee7ef6ee6e37eadde09e77e47e37eafde09e17e57e37ea1de88ec7ea01de58ee6ea3de08e77e47ea9ee3de117ea7e57ea1de68bea7eafca1dea1e2cf6ee6ea0ddea8e07ea0fde28e07eaa1de22be07eadc),([w12,w13,w2,w3,w1,w4,w5],0xa5de0bef6ee6ea8de38ef6ee6ea08de47e17e57ea7eeb7ef6ee6e27ea03dea9e47e27ea7eeb7e17e57e27ea5dee7ef6ee6e37ea5deb8e09e37ea8de09e17e57e37ea3de88ec7ea05de58ee6ea05de5347ea8de3de17e67e57ea3dea9ea7e67e27eaeda5dea1e2cf6ee6eaa08de28e07ea03de18e07ea5de209e07e37ea8d)]
noncomputable def mtop_G8x9:=[([w8,w0,w2,w3,w1,w4,w25,w6],0xac8e58eae8e08eaf6ee6e77e47ea19ef7eaf6ee6e17e57ea77e47e17e57ea1de97e27ea68aee6ea3de77e27eabde17e57e27ea1de59ea31ea4ae77e47e37ea5ae17e57ea88ec7ea31e68ea1de7e6eaade68e77e47ea31e68ea7ae18ea1de5ae37ea1decc2ca1de1ce6ea3dea8eaefe28eaa1de5ae37ea),([w12,w0,w2,w3,w1,w4,w25,w6],0xac8e58ea69e08ea530bea19ef7eaf6ee6e17e57eaade17e57eaade97e27eab7ef6ee6e27eaade48e27eab7e17e57e27ea5de59ea31eab8e4ae37ea5ae17e57ea88ec7ea31e6aea76ae78ee6ea6aea8ea78e17e57eaade18ea0ce5ae37eacc2c08ea5de1c3aaade28eaade18ea5de4ae37ea),([w8,w0,w2,w3,w1,w4,w77,w6],0xa1e6eae8e08ea1e6ea119ea1e6e57ea117eac3e97ea1e6eafce77e27ea117ea1dee7ea1f6ead7e77e47e37ea157ea88ec7ea1a7ea17a7ea1a7ea117e57ea1a1de137eac3e97ea1e6eafcea8ea128eaa1de5ae37ea),([w0,w2,w38,w197,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6eaa8e77e17e57ea1eefd97ea1ee0c1a01eefce5a1ee157ea1ee297ead9ef6ee6eaa8e39ec7e77ea39ec7e17e57eaa0cde87ea5aef6ee6eaa8ef9e77e87ea17e87e57eaaf9ec7ea1ee97e07eaf6ee6ea7e07eaa8ea7e07ea17ea7e57e07ea01ee7a39ec7ea7e07ea2bea7e07e),([w0,w2,w3,w1,w435,w4,w5],0xa2ee2de98ef6ee6ea2de1c4cf6ee6ea3de5369ea2de49ef6ee6e17ea2ee49e77e47e17eaa0ea7c27ea7cb9ea7c27ea7cb7ea2de59ed7ef6ee6ea3dee7ed7e77e47ea7ca2de49ee7ed7e17ea7c27eabeef6ee6e67e07ea3de77e47e67e07ea03de767e07ea9ee2de28e67ea7c27ea3de59ed7e67e07e),([w0,w2,w3,w1,w4,w15,w25,w6],0xa4e6eacc2cf7ea00de4a69e08ea43aa479ea49e6eaa4aade97e27ea4e6eaade48e27eaade48e27ea417eaede59ea4f6ea9decc5aeab8e4ae37ea429ea88ec7ea1fe97e07ea4e6eaade31e78eaa8e78e07ea428ea68e18e07ea68e5ae07e37e),([w8,w12,w0,w2,w11,w1,w5,w6],0xac8e58ea19ef7ea38ef6ee6ea69e08ea0c1f6ee6ea117e57e27ea3dee7eaf6ee6e87e37ea17e87e57eaf9ec7eafce97ea7eafcef6ea7ea0de17e57eafce727ea3de87e37eae8e08ea98ef6ee6ea6ee28ea7677e27ea3de77e37eaafceaae97ead9ef6ee6ea28eb9ea75327ea39e87e37eaa65377e),([w8,w0,w2,w3,w39,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea1f6ee6e57ea77e47e17e57eafce97e27ea8aef6ee6eafce77e27ea4de657ea1dee7eaf6ee6e87e37ead7e77e47e37ead7e17e57e37eac7e87e37eafce97ea7ea68ef6ee6ea68e77e47ea7ea768e17ea7ea7ae18ea1de87e37eafceac97eafcef6ee6eafcea8ea4de28eaa1de87e37ea),([w13,w0,w2,w3,w1,w4,w27,w5],0xa82cf6ee6ead8ef6ee6e47eaa38ef6ee6ea3de6de17e57ead8e47e17e57eab7ef6ee6e27eaa3de1aeab7e17e57e27eae7ef6ee6e37ea5de88eab8e09e37ea09e17e57e37ea88ec7eaddef6ee6e07ea03de07ea3de47e07ea9de57e07eadde18e07ea0aee7e37ea3de58ea03de5a3de53af7e17e57eafce61ae27eac1ee7e97e37ea),([w32,w20,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea79ef7eaf8ef6ee6e17eaf8e77e47e17ea2de97e27ead9ef6ee6ea39e77e47e27eaf8e39e17e27ea2de59eaf6ee6e87e37ea89e77e47eaf8e17e87eac7e87e37ea2def7ea02dee6ea0dea8eaa1de618ea2de237ea2de97e07ea0c4f6ee6ea77e47e67e07ea28e67ea739e27e07ea767e87e37ea2de69),([w0,w21,w3,w35,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57ea1de70e97ea1de0c1a01defce47ea1de157ea1dec7e97ead9ef6ee6ea39ec7e77e47ea39ec7e17e57eaa1de88ea88ef6ee6e87eaf9e77e47e87ea17e87e57eaa88ec7ea1de99eaf6ee6e67e07ea77e47e67e07ea17e67e57ea01de7a39ec7ea7e07ea267e87e07e),([w13,w0,w2,w3,w1,w17,w4,w5],0xa98ef6ee6ea3de82ca3de77e47ea49ef6ee6e17ea49e77e47e17eaa8aef6ee6eab9e77e47e27eaa49eb9eae7ef6ee6e37ea09e77e47e37ea6de09e37ea49e09e17e37ea88ec7ea2def6ee6e07ea3de47e07ea03de07ea9ee28e07eafde18e07ea0aee7e37ea3de4e6ea08e77e47ea03de6a3def7ea5ee6b9e27ea02e1e7e37ea),([w0,w2,w3,w1,w4,w455,w5],0xa7de1c4cc9ea9c47ea9c47ea7de38ef6ee6ea7de79ef7ea9cd8ea7c27ea7c27ea7c1aea7cb7eacdee7ef6ee6e37ea9ca9c47ea9de09e17e57e37ea7c27eabeef6ee6e67e07ea03de767e07ea9c47ea3de7de17e67e57ea7c27ea3dee7e67e07e37e)]
noncomputable def mtop_G8x10:=[([w9,w0,w2,w3,w1,w4,w28,w6],0xa12ae8e08ea1e6ea179ea17e6ea117ea3de97e27ea1e6ea48e77e47e27ea117ea6de59ea1f6ea89e77e47ea138ea88ec7ea107ea17e6ea178ea138e07ea3de127ea1a6de2c97ea1e6eaaee77e47ea138ea5ee0de39eaa),([w0,w2,w3,w40,w26,w4,w5,w6],0xac8e58eae8e08ea1f6ee6e47ea2def7ea128ef6ee6ea0ded8e47ea2de297ea2dee6e57ea29e77e47ea2de2aca2de97e27ea1f6ee6e27eab9e77e47e27ea4de28eb9ea2de57e27ea2dee7eaf6ee6e87e37ea89e77e47eaae9e3beac7e87e37ea2de199ea68ef6ee6ea68e77e47e67ea28e78eaf8e68e67e57ea1a7e67e27ea78e67e87e37e),([w8,w0,w2,w11,w1,w15,w5,w6],0xac8e58eae8ef7eaedee6e77ea79ef7ea29ef6ee6e17eaa69e08ea1f6ee6e27eaa129e17e27eaedee7eaf6ee6e87e37ea9de77e87ea29e17e87eaf9ec7eaede97ea7ea68ef6ee6ea03de0de77ea28e68ea7ea17ae27eaede87e37eaedeaae97ead9ef6ee6ea9de548e77ea28eb9ea15327ea39e87e37ea),([w8,w0,w2,w100,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57ea7bef7ea0c1f6ee6ea1677e47ea617e57e27ea1dee7eaf6ee6e87e37ead7e77e47e37ea17e87e57eac7e87eafce97ea7ea68ef6ee6ea68e77e47ea7ea68e17ea7e57ea77ae27ea1de87e37eafceaae97ead9ef6ee6ea5a8e48ea28eb9ea7548e27ea39e87e37ea),([w0,w21,w3,w1,w17,w4,w5,w6],0xa1e6eae8e08ea1e6ea4de70e97ea4de0c1a0de77e47ea179ea1e6e17ea117eaa4de97e27ea1e6eab9e77e47e27eaa1a9eee7ea1f6ead7e77e47e37ea6de6d7ea0de137ea6c7e37ea107ea167e07ea167ea13aea167ea1a7ea107e),([w0,w2,w335,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea28e77e47e57eafceaae97ead9ef6ee6ea1ae77e47ea28eb9e57ea5c8cf7ea1c4cf6ee6ea5377e47ea6328e57eaa2dee7eaf6ee6e87e37ead7e77e47e37ea28e87e57ea39e87e37eafce237eafce99ea68ef6ee6ea68e77e47e67eaf8e67e57eafcea7e67eafce67ea78e67e87e37e),([w48,w2,w3,w1,w4,w5,w66,w6],0xafce97ea7eafce58eaa69e08ea5a8ea7eafcef6e47ea19ef7ea0de17e57eaade38ead8e47e17e57eafce97e27ea618ea7eafcef6e27eafce1aeab7e17e57e27eabeee7ea0feefce37eaadef6e87e37eab8ed7e37ea17e87e57eac7e87e37eafce82caafce1c4ca7a8e07eadae28ea718e07ea887e07e37e),([w0,w2,w3,w82,w4,w456,w5,w6],0xa4e6ea0def7ea0de84a69e08ea4e6eaa979ea49e6eaa9a0dec7e97ea4e6ea1de648ec7ea0de48e47ea917ea8de88ea4f6ea8de87eab8ed7e87ea929ead7ec7e87ea107ea1467ea167ea167ea167ea1a7ea107e),([w0,w2,w3,w82,w4,w15,w5,w6],0xa4e6ea0def7ea0de84a69e08ea4e6eaa979ea49e6eaa59a0dec7e97ea4e6ea1de648ec7ea0de48e47ea917ea8de88ea4f6ea8de87eab8ed7e87ea929ead7ec7e87ea107ea1467ea167ea167ea167ea1a7ea107e)]
noncomputable def mtop_G8x11:=[([w0,w2,w3,w43,w17,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea0de97e57ea0dee6e57ea0de47e57ea79ef7ea4f6ee6e17ea49ed8e47e17ea0de6aca0de97e27ea8aef6ee6eab9e77e47e27eaa49eb9ea3dee7eaf6ee6e87e37ea89e77e47ea6de3bea0de17e37eac7e87e37ea3de99eaf6ee6e67e07ea77e47e67e07ea3aeeaea28e67e07ea18ea7e07ea67e87e07e37e),([w8,w0,w2,w18,w40,w4,w5,w6],0xa1e6eae8e08ea1e6ea4de97e57ea4de157ea29e77e47ea17bea1c9ea127eaafdee7ea1f6ead7e77e47e37eafded7e37ea1c7ea1a7ea1f6ea7ea1a7ea168ea118eafde137ea4de1ce97ea1e6ea1cea8eb9eaa128ea2deb9e87e37ea),([w8,w0,w2,w99,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6eab8e77e17e57ea7be08ea0c1f6ee6ea6b8e77e27ea117e57e27eafdee7ead7ef6ee6e37eab8ed7e37ead7e17e57e37eaf9ec7eafce97ea7ea68ef6ee6eab8e68e77ea7ea68e17ea7e57ea77ae27eafdea7e37eafce297ea7cef6ee6eafce577ea28eb9ea7548e27ea2f9e48ea),([w8,w0,w2,w11,w1,w4,w5,w10],0xa58ef6ee6eadde97e77ea98ef6ee6eaf7e17e57ea38ef6ee6eaede77e17e57ea08ec7ea8aef6ee6eaabde17e57e27eaa59ee7ef6ee6eaddee7e77ea09ee7e17e57eaddec7ea03dea7ea68ef6ee6ea3de77ea7ea68e17ea7e57ea7ae18eadde59ea7ea0cdefcea9e97ead9ef6ee6eadde1aea28eb9ea6c9ca9e27eaddea9ea),([w0,w2,w22,w1,w4,w47,w5,w6],0xac8e58ea0d50e08ea2de0c1ae8e08ea98ef6ee6eaa19ef7ea38ef6ee6ea2de157eab8e28e77e57ea2de297eab7ef6ee6e27ea4defce548ea53b8e77ea28eb7e57e27ea2de09ea4aef6ee6eaab8e89ea28e89ed7e57ea2f9e27ea2de97e67ea68ef6ee6ea3ee778e67eab8e68e77e67eaf8e67e57ea18ea7e67ea89e78ed7e67e),([w0,w2,w3,w1,w431,w4,w5,w6],0xa4e6eae8e08ea4e6ea4de5c8ca4de1c4ca5377e47ea45cea4f6ee6ea428eaa4de97e27ea4e6eab9e77e47e27ea4a428ea2dee7ea4f6ead7e77e47e37ea2de2d7ea449eac7e87e37ea107ea1467ea167ea168ea167ea1a7ea107e),([w0,w2,w3,w83,w17,w4,w5,w6],0xa3c4a3c08ea4e6ea3c97ea2de84a0ee5b8e77ea979ea49e6ea917eaa3c97ea4e6eab8eb9e77e27eaa69a2de09ea4f6eab8ed7e87ea2de2d7ea949ead7ec7e87ea3c1a1467ea167ea168ea167ea1a7ea107e),([w0,w2,w3,w83,w425,w4,w5,w6],0xa3c4a3c08ea4e6ea3c97ea2de84a0ee5b8e77ea979ea49e6ea917eaa3c97ea4e6ea3ceb8e77eaa9a2de09ea4f6eab8ed7e87ea2de2d7ea949ead7ec7e87ea3c1a1467ea167ea168ea167ea1a7ea107e),([w0,w2,w3,w1,w432,w4,w5,w6],0xa4e6eae8e08ea4e6ea5c8cf7ea4de1c4ca5377e47ea4e9ea4baea4baeaa4de97e27ea4e6ea48e77e47e27ea4a449ea2dee7ea4de487ead7e77e47e37ea26d7e37ea449eac7e87e37ea107ea1467ea167ea168ea167ea1a7ea107e),([w0,w2,w3,w201,w17,w4,w5,w6],0xa3c4a3c08ea42aea3c97ea0de1c57ea5d8e77e57ea979ea949ea917eaa3c97ea42aead8eb9e77e27eaa69a7eee7ea4f6ead8ed7e77e37ea2eed7e57e37ea949eac7e87e37ea3c1a1467ea167ea168ea928ea1a7ea107e),([w0,w2,w3,w1,w433,w4,w5,w6],0xa4f6eae8e08ea42aea5c8c08eafce1c4ca64cd8e77ea419ea438ea417ea417eafce97e27ea42aead8e48e77e27ea4a417ea5dee7ea4f6ead8ed7e77e37eafce287ea457eac7e87e37ea107ea1467ea167ea167ea457ea1a7ea107e),([w0,w2,w3,w1,w141,w4,w5,w221],0xa3c4a3c08ea43a3c6a4e6ea369ea3cf7ea49e6ea979ea979ea3c6a4e6ea369eaa979ea2dee7ea4f6ea377ea7debc37ea957eac7e87e37ea3c1a1467ea13a1a7ea957ea1a7ea107e),([w0,w2,w3,w1,w434,w4,w5,w6],0xa4e6eae8e08ea4e6ea5c8cf7ea4de1c4ca6577e47ea479ea4e6e17ea417eaa4de97e27ea4e6ea48e77e47e27ea4a417ea2dee7ea4f6ead7e77e47e37ea4de287ea449eac7e87e37ea107ea1467ea167ea167ea167ea1a7ea107e)]
noncomputable def mtop_G8x12:=[([w0,w2,w3,w1,w4,w65,w25,w6],0xac8e58eacc2c08ea1de1c5e6eae8e08ea5de5e6eaa19ef7eaf6ee6e17e57ea1de4dbeaede77e17e57ea3de97e27eab7ef6ee6e27ea3de48e27ea3de77e27eab7e17e57e27ea5de59ea5def6e37ea31ecc4ae37ea5de77e37ea4ae17e57e37ea88ec7ea5de97e07ea78ef6ee6e07ea31ecc78e07ea5de78e07ea78e17e57ea68e18e07ea4ae68e07e37e),([w0,w2,w22,w1,w40,w4,w5,w6],0xa1e6eae8e08ea1e6ea50e97ea4de0c1a0de77e47ea4def7ea1f6ee6ea128eaa4de97e27ea1e6eab9e77e47e27eaa1a2dee7ea1f6ead7e77e47e37ea2ded7e37ea2de137eac7e87e37ea167ea1f6e67ea167ea168ea167ea1a7ea178e),([w8,w0,w2,w11,w1,w213,w5,w6],0xac8e58ea84e97ea98ef6ee6ea19ef7ea38ef6ee6ea9de77e17e57ea7be08ea8aef6ee6eaad8e17e57e27eaddee7eaf6ee6e87e37eadde87e37ea17e87e57eaf9ec7ea84e97ea68ef6ee6ea668e77ea7ea68e17ea7e57ea7ae18eadde87e37ea84e97ea7cef6ee6eaa3ce28ea51aea8eadde87e37ea),([w0,w2,w97,w3,w1,w4,w28,w6],0xa42ae8e08ea4e6ea979ea49e6ea917ea2de97e27ea4e6ea48e77e47e27ea917ea30e2cf7ea0c21cf6ea0de4de77e47ea938ea2de18ea2dee7ea2f6e87ea3be77e47e87ea938eae7ec7e87eaa107ea1467ea167ea167ea168ea107ea107e),([w12,w0,w2,w3,w82,w4,w5,w6],0xa1e6ea69e08ea1e6ea119ea0c1e6ea15a0dec7e97ea1e6ea0de48e47ea117ea3de88ea1f6eab8ed7e87ea157ead7ec7e87ea167ea1f6e67ea1a167ea1a7ea178ea0de08ea1e6eaa128ea1de6b7ec7ea0de287ea),([w123,w0,w2,w3,w1,w4,w469,w6],0xa12a808ea1e6ea8f7ea117e57ea117ea897ea1e6ea48e77e47e27ea117ea8e7ea1f6ea837ea81a837ea81a8a178ea157e07ea1de127ea837ea8f7eaa5de77e47ea157ea1de18ea1a),([w0,w14,w2,w342,w3,w1,w4,w5],0xad8ef6ee6e47ea38ef6ee6ead8e47e17e57eab7ef6ee6e27ea0deaae27eab7e17e57e27eac9e58ea5369ea79ef7eaaf6ee6e87e37eab8e89ea17e87e57eac7e87e37ea288e97eafce2c2aeaa0de29eafcec7ea0de23aaf6ee6e67e07eaa8e67e07ea17e67e57ea18ea7e07eacde97e99ea67e87e07e37ea0defce68e07e),([w0,w14,w2,w19,w3,w1,w4,w5],0xa8f6ea8e6ead8e47e17e57ea8f6ea07de27eab7e17e57e27ea8c9ea5369ea79ef7eaa82f6ea2a7de217ea237ea237ea82aeaa7de29ea10e7cc7ea7de7c3aa8f6eaa8e67e07ea17e67e57ea18ea7e07eacde97e67e07ea237ea7defce68e07e),([w0,w2,w3,w1,w108,w27,w5,w6],0xac8e58ea0de2c77ea1cc9e77ea369ea3d8eaa19ef7ea0dee6e57ea0de49ea347ea0de97e27eac9eb7e27eaa63a49eb7e27eacdee7eacde87e37ea7de77e37ea3b8eabae87e57eac7e87e37eacde97e99eaade67e07ea01a7e07ea3a8eaf8e67e57ea18ea7e07ea67e87e07e37e),([w0,w2,w3,w1,w4,w454,w5,w6],0xac8e58ea5c8cf7ea1c4cc9eae8e08ea2ae98ea1c577e47ea19ef7ea4dee6e57ea4c549ea29e77e47ea4de97e27eac9eb7e27ea61c48e27ea48e77e47e27ea49eb7e27ea2dee7ea4dee6e87eafce287ead7e77e47e37eabae87e57eac7e87e37ea4de99ea4de67e07eafce67ea77e47e67e07eaf8e67e57ea18ea7e07ea67e87e07e37e),([w0,w2,w182,w3,w1,w4,w5,w6],0xa1e6eae8e08ea1e6ea179ea1e6e17ea117ea4de97e27ea1e6ea6ee77e47e27ea117ea4de5c8ca4de1c4ca53a8ea128ea1a2de09ea1f6ead7e77e47e87ea1e9ead7ec7e87ea2de2d7ea167ea1f6e67ea167ea167ea1a7ea168ea0ce2be),([w20,w0,w2,w3,w1,w4,w28,w10],0xa497ef6ee6ea08e77e47ea98ef6ee6ea79ef7eaf8ef6ee6e17eaf8e77e47e17ea2de97e27eaf6ee6e18eaa9e77e47e27eaf8eb7e17e27eaa09ee7ef6ee6ea09ee7e77e47eaf8e09ee7e17ea88ec7ea6de0c07eaf6ee6e67e07ea77e47e67e07ea28e67ea68e18e07ea59ee7e67e07ea2de2c9aa3dea8eaa2de18ea2de59ee7ea),([w0,w21,w3,w1,w4,w27,w5,w6],0xac8e58eafce70e97ea0c1f6ee6ea69e08ead8ef6ee6e47eaa19ef7ea38ef6ee6ea0de117ead8e47e17e57eafce97e27eab7ef6ee6e27eaafce1aeab7e17e57e27eacdee7eaf6ee6e87e37ea7de1de537ea53b8ea17e87e57ea6c7e37eafce99eaf6ee6e67e07eafce7a7eaa8e67e07ea17e67e57ea18ea7e07ea67e87e07e37e),([w0,w2,w22,w3,w1,w4,w5,w10],0xa0c1f6ee6ea08e77e47ea98ef6ee6ea28ef7e57ea38ef6ee6ea28e77e47e57ea0fce0da2def6ee6ea3de77e47ea2de28e57ea0fce0dabd2cf6ee6ea3de77e47ea40e7c28e57eaaa59ee7ef6ee6ea09ee7e77e47ea28e09ee7e57ea2de88ea1de288ea00d6ca68ef6ee6ea68e77e47e67eaf8e67e57ea6ca7ea6ca7ea78e59ee7e67e),([w0,w2,w3,w41,w26,w4,w5,w6],0xac8e58ea69e08ea1f6ee6e47ea0def7ea128ef6ee6ea39ae28ea19ef7ea0dee6e57ea0de47e57ea0de23a0de97e27ea1f6ee6e27ea0de48e27ea0deb7e27ea49e48e27ea8dee7eaf6ee6e87e37eab8e89eaae9e87eac7e87e37ea8ee99ea6aef6ee6ea3aea8e67ea28e78ea1f8e67ea1a7e67e27ea78e67e87e37e),([w0,w2,w327,w3,w1,w4,w5,w6],0xa1e6ea69e08ea1e6ea179ea1e6e17ea117ea8ee97e27ea1e6ea6ee48e47ea117ea5c8c08ea8ee1c4ca1a128eafce618ea8de09ea1f6eab8ed7e87ea1e9ead7ec7e87ea8de387ea167ea1f6e67ea167ea167ea1a7ea7567ea178e),([w0,w2,w38,w1,w208,w4,w5,w6],0xa1e6eae8e08ea1e6ea4defd97ea4de0c1afce5a8e77ea179ea1e6e17ea117eaa4de97e27ea1e6eaa8eb9e77e27eaa1a5fee7ea1f6eaa8ed7e77e37ea2eefced7e37ea1e9eac7e87e37ea107ea1a7e07ea1a7ea168ea1a7e07ea1a7ea107e),([w0,w29,w2,w11,w3,w1,w4,w5,w6],0xa58ea08eaf6e77eaf7ea38ea17e57eaaae97ea48ef6ea1aea17e57ea82ca0c1caa417eaabeeaadef6eaade77ea17e57ea39eafce8a1d97eaadef6ea53a17e57ea648ea03aa97e07ea68ea78e07ea57e07ea68e07ea768ea68e07ea68e07e)]
noncomputable def mtop_G8x13:=[([w0,w2,w18,w3,w40,w4,w5,w6],0xa1e6eae8e08ea1e6ea4de97e57ea4de457ea29e77e47ea4de1ce97ea1e6ea1ceb9e77e47ea1a4def7ea1c9ea128eaaa2dee7ea1f6ead7e77e47e37ea2ded7e37ea2de87e37ea2de87ea167ea1f6e67ea167ea168ea1a7ea167ea178e),([w283,w0,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27ea8aef6ee6ea48e77e47e27ea48e17e57e27ea1dee7ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eafce97ea7ea68ef6ee6ea68e77e47ea7ea68e17ea7e57ea78e18ea7ea78ed7ea7e37ea5c8c08ea1c4cf6ee6eafce53a4de28eaa3acf9ea),([w284,w0,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27ead9ef6ee6ea48e77e47e27ea48e17e57e27ea1dee7eaf6ee6e87e37ead7e77e47e37ea17e87e57eac7e87e37eafce99ea68ef6ee6ea68e77e47e67ea17e67e57ea18ea7e67ea78e67e87e37ea5c8cf7ea1c4cf6ee6ea53a8ea3928eaafce237ea),([w0,w21,w3,w1,w4,w15,w5,w6],0xa1e6ea70eadf7ea0de0c1a69e08ea1e6eaa179ea1e6e17eaa1a0de97e27ea1e6ea0de48e27ea0de48e27ea117ea8dee7ea1f6ea8de87ea53b8ea0de137eac7e87e37ea107ea167e07ea167ea167ea167ea1a7ea107e),([w0,w2,w3,w1,w30,w47,w5,w6],0xac8e58ea01ecd08ea0ee0c1a3e8ea398eaa19ef7ea38ef6ee6ea0ee157ea3b8ea0ee97e27eab7ef6ee6e27ea4defce48e27ea3b8ea28eb7e57e27ea3de09ea4aef6ee6eaa23a28e89ed7e57eaf9ec7ea0ee99ea6aef6ee6ea3ee778e67ea377eaf8e67e57ea18ea7e67ea89e78ed7e67e),([w0,w2,w22,w11,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea0de28e57ea0d50e08ea0c1f6ee6eaa4de128e57eafceaae97ead9ef6ee6eafce53a28eb9e57eafce53a3dee7eaf6ee6e87e37ea0de77e37ea28e87e57ea2def9ea39e87e37eafce99ea68ef6ee6eafce77e67eaf8e67e57eafce767ea648ea7e67ea78e67e87e37e),([w0,w2,w3,w1,w30,w420,w5,w6],0xac8e58ea01ecd08ea0ee0c1a3e8ea398eaa19ef7ea38ef6ee6ea0ee157ea3b8ea0ee97e27eab7ef6ee6e27ea4defce48e27ea3b8ea28eb7e57e27ea3de09ea4aef6ee6eaa3a28e89ed7e57eaf9ec7ea0ee99ea6aef6ee6ea3ee778e67ea377eaf8e67e57ea18ea7e67ea89e78ed7e67e),([w0,w2,w3,w1,w4,w109,w5,w61],0xac8e58ea5c2597ea82cf6ee6ea5b8e97eafcef6ee6eaa19ef7ea38ef6ee6ea7de17e57ea7de17e57eafce97e27eab7ef6ee6e27ea7c248e27eafce48e27eab7e17e57e27ea9ce7e97ead7ef6ee6e37ea7c2d7e37eab8ed7e37ead7e17e57e37ea88ec7eafce67e07eaf6ee6e67e07eafcea7e07eafce67e07ea17e67e57ea18ea7e07ead7e67e07e37e),([w0,w2,w3,w1,w423,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea5c8c08ea2de1c4ca65b8e77ea79ef7ea49ef6ee6e17ea49eb8e77e17ea2de517ea2de97e27ea8aef6ee6eab8e48e77e27ea6548e27ea49e48e27ea2de09ea4aef6ee6eab8e89ea6389ed7ea49e89ed7e17eaf9ec7ea2de97e07eaf6ee6e67e07eab8e77e67e07ea3ee768e07ea28e67ea18ea7e07ea89ed7e67e07e),([w0,w2,w3,w1,w427,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea5c8cf7ea4de1c4ca6577e47ea79ef7ea49ef6ee6e17ea49e77e47e17eaa4de97e27ea8aef6ee6ea48e77e47e27ea6548e27ea49e48e27ea2dee7eaf6ee6e87e37ead7e77e47e37ea26d7e37ea49e17e87eac7e87e37ea4de99eaf6ee6e67e07ea77e47e67e07ea4de768ea28e67ea18ea7e07ea67e87e07e37e),([w0,w2,w3,w1,w107,w4,w5,w10],0xa58ef6ee6ea5de377ea98ef6ee6ea1de5c08ea82cf6ee6eaaf7e17e57ea38ef6ee6ea8de17e57ea2de3c17e57ea7c27ead9ef6ee6ea7ca9ea7ca9eaa9e17e57e27eaa59ee7ef6ee6ea5dee7e77ea1de26bea09ee7e17e57ea88ec7ea5de67e07eaf6ee6e67e07ea5de67e07ea1de6c67e07ea17e67e57ea18ea7e07ea59ee7e67e07e),([w0,w2,w3,w1,w50,w4,w5,w10],0xa58ef6ee6ea08e77e47ea98ef6ee6ea2de5c97ea2de82ca7c9c77e47ea79ef7eabaef6ee6ea4be77e47eaa2de97e27ead9ef6ee6eaa9e77e47e27ea7c9ca9e27ea4bea9e27eaa59ee7ef6ee6ea09ee7e77e47ea2de209eae9e09ee7ea88ec7ea6de67e07eaf6ee6e67e07ea77e47e67e07ea2de6c67ea28e67ea18ea7e07ea59ee7e67e07e)]
noncomputable def mtop_G8x14:=[([w0,w2,w3,w43,w4,w15,w5,w6],0xac8e58ea19ef7ea0dee6e57ea69e08ea9aef6ee6e47eaa79ef7ea4f6ee6e17ea0de53a539aea0de97e27eab7ef6ee6e27ea0de57e27ea0de48e27ea29eb7e17e27ea8dee7eaf6ee6e87e37ea8de87eab8e89ea0de17e37eac7e87e37ea8ee99eaf6ee6e67e07eaeae67eaa8e67e07ea28e67e07ea18ea7e07ea67e87e07e37e),([w0,w2,w3,w1,w421,w4,w5,w6],0xa1e6ea369ea13a5c8cf7ea0de1c4ca1a1e9ea1f6ee6ea347eaa0de97e27ea1e6ea347eafce648e27ea128ea8dee7ea1f6ea3b8ea2587ea129eac7e87e37ea167ea1f6e67ea13a7567ea167ea1a7ea178e),([w63,w0,w2,w3,w1,w4,w5,w10],0xa58ef6ee6ea08e77e47ea98ef6ee6eaf7e17e57ea38ef6ee6ea77e47e17e57eafcec7e97ead9ef6ee6eaa9e77e47e27eaa9e17e57e27eaa59ee7ef6ee6ea09ee7e77e47ea09ee7e17e57ea88ec7ea01de67ea68ef6ee6ea68e77e47e67ea17e67e57ea18ea7e67ea78e59ee7e67ea1de5c3abd2cf6ee6eaa2de28eaa1de2e7ea),([w8,w123,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea1f6ee6e47ea19ef7ea38ef6ee6ea147e17e57ea1de97e27ea1f6ee6e27eadde77e27ea117e57e27ea1dee7eaf6ee6e87e37ea89e77e47ea17e87e57eac7e87e37ea1bef7ea1de68ea68e77e47ea7ea717ea7e57ea618ea7ea7a7e87e37ea1de297ea78ef6ee6e07eaa8e78e07ea28e78eaa287e07e37ea26a7e07e),([w0,w2,w3,w1,w209,w4,w5,w6],0xa1e6ea369ea13a5c8cf7ea0de1c4ca1a179ea1e6e17ea117eaa0de97e27ea1e6ea347ea6548e27ea117ea8dee7ea1f6ea3b8ea8de87ea1e9eac7e87e37ea107ea167e07ea13a7567ea167ea1a7ea107e),([w0,w2,w11,w3,w1,w41,w5,w6],0xac8e58eae8ef7ea0dee6e77ea0def7ea0def6ee6eaa0deaae97ead9ef6ee6ea6b9e77ea0deb9ea369ea13a13a347eaa7eee7eaf6ee6e87e37ea9de77e87ea0de28e87ea39e87e37ea3b8ea6ee99ea6aef6ee6ea577e67ea28e67ea6eea7e67ea13a78e67e87e37e),([w0,w2,w38,w1,w17,w4,w5,w6],0xa1e6eae8e08ea1e6ea4defd97ea4de0c1afce5a8e77ea179ea1e6e17ea117eaa4de97e27ea1e6ea6a8e77e27eaa117ea3dee7ea1f6eaa8ed7e77e37ea3ded7e37ea149eac7e87e37ea107ea1a7e07ea1a7ea168ea1a7e07ea1a7ea107e),([w0,w2,w3,w1,w4,w461,w5,w6],0xa4e6ea5c8cf7ea0de1c4ca369ea43a4a42cea4f6ee6eaa347ea0de97e27ea4e6eafce648e27ea347ea428ea8dee7ea4f6ea8de87ea3b8ea429eac7e87e37ea107ea1467ea7567ea13a167ea1a7ea107e),([w0,w2,w3,w1,w210,w4,w5,w6],0xac8e58ea369ea39aea5c8cf7ea0de1c4ca347ea79ef7ea29ef6ee6e17ea347eaa0de97e27ead9ef6ee6ea347ea6548e27ea29e48e17e27ea8dee7eaf6ee6e87e37ea3b8ea2587ea29e17e87eac7e87e37ea8ee99eaf6ee6e67e07ea3a8ea0de67ea28e67ea18ea7e07ea67e87e07e37e),([w0,w2,w3,w1,w4,w214,w5,w145],0xa4f6ea5c2597eadee82ca5b8e97ea4e6eaa979ea49e6ea917ea917ea8eec7e97ea4e6ea0de48e27ea6eeb8e48ea917ea9c09e97ea4f6ea72e2d7e87eab8ed7e87ea9e9ead7ec7e87ea107ea1467ea167ea167ea167ea1a7ea107e),([w0,w2,w3,w1,w4,w462,w5,w6],0xa4e6ea5c8cf7ea0de1c4ca369ea43a4a4e9ea4baeaa347ea0de97e27ea4e6ea4de648e27ea347ea4baea8dee7ea8ee487ea2587ea3b8ea429eac7e87e37ea107ea1467ea167ea13a167ea1a7ea107e),([w70,w0,w2,w3,w1,w4,w5,w10],0xa197ef6ee6ea08e77e47ea98ef6ee6ea79ef7eaf8ef6ee6e17eaf8e77e47e17ea7c27ea8aef6ee6eab9e77e47e27eaf8eb9e17eaa59ee7ef6ee6ea09ee7e77e47eaf8e09ee7e17ea88ec7ea03de1a68ef6ee6ea3de77e47ea3ae28ea7ae18ea3de59ee7ea03de5ca82cf6ee6ea1de9ca8ea3c40e28ea7c27ea6de59ee7ea),([w48,w0,w2,w3,w1,w4,w5,w10],0xa58ef6ee6ea569e97ead8ef6ee6e47eaf7e17e57ea38ef6ee6ead8e47e17e57ea7c27eab7ef6ee6e27ea7c1aeab7e17e57e27eaa59ee7ef6ee6eab8e09ee7ea09ee7e17e57ea88ec7ea03dea7eabeef6ee6eafaea8ea3de17ea7ea9be18ea3de59ea7ea03de5ca82cf6ee6ea9c47ea9de28ea7c27ea5de09ee7ea),([w0,w2,w3,w1,w107,w15,w5,w6],0xac8e58eae8ef7ea0dee6e77ea369ea43aa79ef7ea29ef6ee6e17eaa347ea0de97e27ead9ef6ee6ea648e77e27ea39a29e48e17e27ea8dee7eaf6ee6e87e37ea8de87ea3b8ea29e17e87eac7e87e37ea8ee99eaf6ee6e67e07ea0de67ea13a28e67ea18ea7e07ea67e87e07e37e),([w0,w2,w3,w1,w50,w4,w5,w6],0xac8e58ea3e8ea398ea5c8cf7ea4de1c4ca347ea79ef7eabaef6ee6ea347eaa4de97e27ead9ef6ee6ea347ea6548e27ea4be48e27ea2dee7eaf6ee6e87e37ea377ea4de287eae9e87eac7e87e37ea4de99eaf6ee6e67e07ea377ea4de67ea28e67ea18ea7e07ea67e87e07e37e),([w0,w2,w3,w200,w4,w15,w5,w6],0xa3c4a3cf7ea0de1c57ea3c08ea4c9eaa3cf7ea49c9eaa59a3c97ea4c9ea648eb7e57ea0de48e47ea917ea7eee7ea4f6ea9de87e57eab8ed7e37ea929ea39e87e37ea3c1a1467ea167ea167ea167ea1a7ea107e),([w0,w2,w3,w1,w211,w15,w5,w6],0xa4e6ea2cf7e77ea0de1c77ea369ea43aa479ea4e6e17eaa417ea0deb7e97ea4e6ea648eb7e77ea347ea417eaedee7ea4f6ea9de77e87ea3b8ea429ea39e87e37ea107ea1467ea167ea13a167ea1a7ea107e),([w0,w2,w3,w1,w4,w460,w5,w6],0xa4f6ea5c8cf7eafce1c4cae8e08ea4c9ea4a419ea438ea417ea417eafceb7e97ea4c9ea4c548eb7ea48eb7e77e47ea417ea1dee7ea4f6eafce287ead7e77e47e37ea457ea39e87e37ea107ea1467ea167ea167ea457ea1a7ea107e),([w0,w2,w3,w1,w4,w463,w5,w6],0xa4e6ea5c8cf7ea4de1c4ca3e8ea43a4a479ea4e6e17eaa417ea4de97e27ea4e6ea6548e27ea347ea417ea2dee7ea4f6ea4de287ea377ea429eac7e87e37ea107ea1467ea167ea13a167ea1a7ea107e),([w0,w2,w3,w1,w108,w15,w5,w6],0xa4e6ea2cf7e77ea0de1c77ea369ea39aa42cea4baeaa347ea0de97e27ea4e6ea0de77e27ea347ea4baea8dee7ea8ee487ea8de87ea3b8ea429eac7e87e37ea107ea1467ea167ea13a167ea1a7ea107e)]
noncomputable def mtop_G8x15:=[([w8,w0,w2,w3,w1,w56,w5,w6],0xac8e58eae8e08ea1f6ee6e47ea19ef7ea38ef6ee6ea147e17e57ea22e97ea8aef6ee6eafce677ea5ee57e27ea1dee7ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7ea22e97ea68ef6ee6ea768e47ea7ea68e17ea7e57ea7ae18ea1dea7e37ea22e97eafcef6ee6eafce547ea7de28eaa1def9ea),([w8,w0,w2,w3,w83,w4,w5,w6],0xa1e6eae8e08ea1e6ea119ea0c1e6ea117eafde97e27ea1e6ea0ee77e27ea16afde09ea1f6eab8ed7e87ea157ead7ec7e87ea1a7ea1f6ea7ea1a7ea1717ea1afde189eafde297ea1e6ea2de5d8e77ea128eaafde2d7ea),([w286,w0,w2,w3,w1,w4,w5,w6],0xa1e6eae8e08ea1e6ea119ea1e6e57ea117eafce97e27ea1e6ea48e77e47e27ea117ea1dee7eafce187ead7e77e47e37ea157eac7e87e37ea167ea168ea167ea167ea1a7ea178ea5c8cf7ea1e6ea53a8eafce4c9aafce237ea),([w8,w0,w2,w101,w1,w4,w5,w6],0xa1e6eae8e08ea1e6ea119ea1e6e57ea129ea7bef7ea1e6ea4ee77e27ea149eafdee7ea4de187ead7e77e47e37ea157eac7e87ea1a7ea168ea1a7ea168e57ea1a7eafde137ea4de2caaea1e6ea1aea8ea4deb9ea1a39e87e37ea),([w287,w0,w2,w3,w1,w4,w5,w6],0xa1e6eae8e08ea1e6ea119ea1e6e57ea117eafce97e27ea1e6ea48e77e47e27ea117ea1dee7ea1f6ead7e77e47e37ea157eac7e87e37ea167ea1f6e67ea167ea167ea1a7ea178ea5c8c08ea1e6ea4c3d8e47ea128eaafce237ea),([w8,w0,w2,w188,w1,w4,w5,w6],0xa1e6eae8e08ea1e6ea119ea1e6e57ea117ea7be08ea1e6ea0c6d8e77ea117eaddee7ea1f6ead8ed7e77e37ea157ea88ec7ea1a7ea1f6ea7ea1a7ea117e57ea1a7eadde137eafce2caaea1e6ea5d8e48e77ea128ea1a39e87e37ea),([w0,w2,w3,w1,w422,w4,w5,w6],0xa1e6eae8e08ea1e6ea4de5c8ca1e6ea65a8e77ea179ea1e6e17ea117ea117ea4de97e27ea1e6eaa8eb9e77e27ea1a117ea3dee7ea1f6eaa8ed7e77e37ea3ee287e37ea1f8eac7e87e37ea107ea1e6e07eafaea8ea168ea128ea168ea107e),([w0,w2,w3,w1,w208,w4,w5,w6],0xa1e6eae8e08ea1e6ea4de5c8ca4de1c4ca6577e47ea179ea1e6e17ea117eaa4de97e27ea1e6eab9e77e47e27ea1a117ea2dee7ea1f6ead7e77e47e37ea2de2d7ea1e9eac7e87e37ea107ea167e07ea167ea168ea167ea1a7ea107e),([w0,w2,w19,w3,w356,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea77e47e17e57ea82cf6ee6eafce77e47ea2defce17e57eab7ef6ee6e27eafce77e27eab7e17e57e27ea7c5c18ea0c1c9ea69e08ea79ef7eaaad7ef6ee6e37ead7e77e47e37ead7e17e57e37ea7c2d7e37ea88ec7ea1de88ea0aef6ee6e67ea0ae77e47e67ea17e67e57eaa7ae18eafce0aea78ed7e67e37e),([w169,w0,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea79ef7eaf8ef6ee6e17eaf8e77e47e17ea4de97e27ead9ef6ee6ea48e77e47e27eaf8e48e17e27ea2dee7eaf6ee6e87e37ead7e77e47e37eaf8e17e87eac7e87e37ea4de99ea68ef6ee6ea68e77e47e67ea28e67ea68e18e67ea78e67e87e37ea5c8cf7ea1c4cf6ee6ea53a8ea7328eafce618ea4de237ea),([w0,w2,w3,w1,w419,w4,w5,w6],0xa1e6eae8e08ea1e6ea4de5c8ca4de1c4ca5377e47ea1e9ea1f6ee6ea128eaa4de97e27ea1e6eab9e77e47e27ea1a128ea2dee7ea1f6ead7e77e47e37ea26d7e37ea149eac7e87e37ea167ea1f6e67ea167ea168ea167ea1a7ea178e),([w0,w2,w18,w3,w41,w4,w5,w6],0xa1e6ea69e08ea1e6ea19ef7ea0de457ea1a0deb7e97ea1e6ea0de48e47ea648eb7e57ea0def7ea1c9ea128eaaa7eee7ea1f6eab8ed7e37ea9de87e57ea39e87e37ea0de87ea167ea1f6e67ea167ea167ea1a7ea167ea178e),([w0,w2,w3,w347,w1,w4,w5,w6],0xa1e6ea69e08ea1e6ea119ea1e6e57ea128ea5c8cf7ea1e6ea1a128eafce97e18ea1e6eafce48e18ea128eafce648ea3dee7ea1f6eab8ed7e37ea157ea0de237ea39e87e37ea167ea1f6e67ea167ea167ea7567ea1a7ea178e),([w0,w2,w11,w187,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea7de17e57eafceaae97ead9ef6ee6eafce53a28eb9ea2c08e27ea0c1cf6ee6eaa417e57e27ea75327eacdee7eaf6ee6e87e37ea7de77e37ea17e87e57ea39e87e37eaf9ec7eafce97e07eaf6ee6ea7e07eafcea7e07ea17ea7e57e07ea648ea7e07ea7a7e27e07eaa7e87e07e37e),([w68,w0,w2,w3,w1,w4,w5,w10],0xa197ef6ee6ea569e97ea9aef6ee6e47ea79ef7eaf8ef6ee6e17ea9aef8e17ea3de97e27eab7ef6ee6e27ea3dea9e27eaf8eb7e17e27eaa59ee7ef6ee6eab8e09ee7eaf8e09ee7e17ea88ec7ea03de1a6aef6ee6ea6aea8ea28e67ea3de67e27ea78e59ee7e67ea3de5c97ea82cf6ee6ea9c47ea3c21e28ea1de7c18ea3de259ea)]
noncomputable def mtop_G8x16:=[([w0,w314,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea79ef7eabaef6ee6ea2ee77e17ea2de97e27eab7ef6ee6e27ea48e77e47e27ea2deb7e27ea2de09ea4aef6ee6ea0ded7e77e47eae9e3beaf9ec7ea2de5c8ca1c4cf6ee6ea53b8ea2deac9afce6c7eaa2de97e07eaf6ee6e67e07ea77e47e67e07ea28e67ea18ea7e07ea6de67e07ea3ee767e07e),([w8,w0,w14,w2,w11,w1,w5,w6],0xac8e58ea19ef7ea38ef6ee6ea69e08ea8aef6ee6ead8e17e57e27eaddee7eaf6ee6e87e37ea17e87e57eaabec7eaddee8ea2ae98ea9de29ea6c7e77eaadde97ea7ea68ef6ee6ea68e17ea7e57ea7ae18eadde87e37ea3de77ea7eaddeaae97ead9ef6ee6ea28eb9ea53a8ea39e87e37ea0dde3a),([w0,w124,w21,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1dee7ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eafcead97ea0c1c9eafceb8ea04defce1aaafce99eaf6ee6e67e07ea77e47e67e07ea17e67e57ea18ea7e07ead7e67e07e37eafce707e),([w0,w176,w2,w3,w1,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea79ef7eabaef6ee6ea8ded8e17ea8de97e27eab7ef6ee6e27ea9de48e27ea9deb7e27ea08de87ea5aef6ee6eaabeb8eae9e87ea7dec7e87ea8de5c8ca1c4cf6ee6ea53b8ea8de39afce6c7eaa8de97e07eaf6ee6e67e07eaa8e67e07ea28e67ea18ea7e07ea9de87e07ea0de767e),([w0,w2,w3,w1,w4,w446,w5],0xa1de1c4c2aea9c47ea9c47ea6de38ef6ee6ea6def7e17e57ea9c77ea1deb7ef6ee6e27ea01de6c7ea9c77eabde3deb7e17e57e27ea1dee7ef6ee6e37ea9ca9c47ea6de09e17e57e37ea1de88ec7ea6c68ea6c07ea9c47ea6c07ea6c68ea6c07e),([w0,w173,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1dee7ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eafce5c8cafce1c4cafce53a4de49eaaafce97e07eaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37ea4cac0ae),([w0,w2,w3,w1,w430,w4,w5,w6],0xa4e6eae8e08ea4e6ea5c8c58ea2de1c4ca53b8ea479ea4e6e17ea417ea449ea2de97e27ea4e6ea48e77e47e27ea4a417ea2de59ea2de4d7ead7e77e47e37ea64cd7e37ea449ea88ec7ea107ea1467ea167ea168ea167ea1a7ea107e),([w13,w0,w2,w3,w1,w407,w4,w5],0xa98ef6ee6ea82cf6ee6ea2eed8e47ea38ef6ee6eaede77e47e57eaab7ef6ee6e27eaa9e77e47e27ea9deb7e27ea3deb7e57e27eae7ef6ee6e37ea09e77e47e37ea6de6c2a6de09e37ea88ec7ea6dee6e07ea8de77e47e07ea90ea90eeae07ea9ee18e07ea0aee7e37ea6de5bea2ee77e47eaaeaef7ea9eef7ea9e27ea80ea),([w13,w0,w2,w3,w24,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea9ae29ea82c2aeaaab7ef6ee6e27ead8ea9e77e27ea49eb7e27eabde1deb7e27eae7ef6ee6e37ead8e09e77e37eabde09e37ea1de289ea88ec7eabdee6e07ea08debde07eabde57e07eabde6c07ea4ee18e07ea0aee7e37eabde4e6ea53d8e77eaf8ef7e57ea0bde3a2ee97e27ea3c1e7e37ea),([w0,w7,w2,w3,w1,w30,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea28e77e47e57eafce97e27eab7ef6ee6e27ea648e77e27ea28eb7e57e27ea6dee7ead7ef6ee6e37ea2d7e47e37ea28ed7e57e37ea88ec7eafcecd97ea0c1c9eafceb8ea4de49eaaafce99ea6aef6ee6ea3ae77e47e67eaf8e67e57ea18ea7e67ea78ed7e67e37eafce7a7e),([w13,w0,w2,w3,w1,w4,w143,w5],0xa82cf6ee6ea98ef6ee6eaa38ef6ee6eabde1def8e57eaede77e17e57eab7ef6ee6e27ea03de27ea3de77e27eab7e17e57e27eae7ef6ee6e37ea6c2e7e37ea5de77e37ea09e17e57e37ea88ec7ea5dee6e07ea52ea05de07ea2ee57e07ea3de27e07ea0aee7e37ea05dee6eaa5de08ea2ee17e57ea0ee08ea9e27ea5dee7e37ea),([w8,w0,w130,w3,w1,w4,w5,w10],0xa58ef6ee6ea08e77e47ea98ef6ee6ea17e87e57ea38ef6ee6ea77e47e17e57eaf9ec7ea8aef6ee6eadde77e27eafde57e27ea1defc87ea1dee7ee6ea09ee7e77e47ea09ee7e17e57ea88ec7ea1de2bea68ef6ee6ea68e77e47ea7ea68e17ea7e57ea7ae18ea1de59ea7ea1def9ea1def6ee6eaddea8ea2de28eaaa),([w0,w2,w3,w35,w1,w4,w28,w6],0xac8ef7eae8e08ea98ef6ee6ea79ef7ea38ef6ee6e17ea38e77e47e17ea2de30e2ca02de6a00de47ea2de917ea2dec7e97ea6d9ee6ea39ec7e77e47ea39e38ec7e17eaa2de88ea2f6e87eaf9e77e47e87ea38e17e87eaa88ec7ea2de97e07eaf6ee6e67e07ea77e47e67e07ea38e17e67ea06de2de0ca68e39ec7e07ea88e67e87e07e),([w0,w124,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1dee7ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eafce5c8ca1c4cc9ea53b8eafceac9aaafce99eaf6ee6e67e07ea77e47e67e07ea17e67e57ea18ea7e07ead7e67e07e37ea7ac67e07e),([w0,w315,w21,w3,w1,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea19ef7ea38ef6ee6ead8e47e17e57ea0de97e27eab7ef6ee6e27ea0de48e27eab7e17e57e27ea5dee7eaf6ee6e87e37eab8e89ea17e87e57eac7e87e37ea0dead97ea0c12aeaa00de1afcec7eaa5de99eaf6ee6e67e07eaa8e67e07ea17e67e57ea18ea7e07ea67e87e07e37ea0de707e),([w0,w2,w3,w360,w1,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea19ef7ea38ef6ee6ea29ed8e47ea5c8cf7ea1c4cc9ea53d8e47ea6329ea0dec7e97eab7ec7ef6ee6ea0de48e47ea49eb7ec7ea4de6b7ec7eaddee7eaf6ee6e87e37eab8e89eae9e87ea5987eac7e87e37eadde97e07eaf6ee6e67e07eaa8e67e07eaf8e67e57ea0de707eab7ec7ea7e07ea67e87e07e37e),([w13,w2,w3,w1,w31,w4,w5],0xa8de98ef6ee6eaa1e6ca06ca6de38ef6ee6ea8de28e77e47e57eaa9eeb7ef6ee6e27ea7eea9e77e47e27ea06ca9ee28eb7e57e27ea6dee7ef6ee6e37ea8de09e77e47e37ea6c07ea6de28e09e57e37ea8de6de88ec7ea06de0c4e6ea2ee08e77e47eaa6de28e67e57ea9dea9ea7e67e27ea6c),([w0,w2,w3,w1,w406,w4,w5],0xa5de98ef6ee6ea1de1c4cf6ee6ea5de5377e47ea6de38ef6ee6ea8de77e47e17e57ea90ea1deb7ef6ee6e27eacdea9e77e47e27ea01de6c7ea9eeb7e17e57e27ea1de59ee7ef6ee6ea5de09ee7e77e47ea6ca6de09ee7e17e57ea1de88ec7ea6c67ea6c67ea6c07ea6c07ea6ca7ea6c07e)]
noncomputable def mtop_G8x17:=[([w0,w7,w2,w22,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea28e77e47e57eafce297eab7ef6ee6e27ea48e77e47e27ea628e57e27ea2dee7ead7ef6ee6e37ead7e77e47e37ea28ed7e57e37ea288e27eafce0d97ea0c1c9eafceb8ea4de49eafce727eaafce99ea68ef6ee6ea68e77e47e67eaf8e67e57ea18ea7e67ea78ed7e67e37eafce7a7e),([w0,w14,w2,w22,w1,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea19ef7ea38ef6ee6ead8e28e47e57ea0de297eab7ef6ee6e27ea0de53a28eb7e57e27ea3dee7eaf6ee6e87e37eab8e89ea28e87e57ea287e27e37ea0de0d97ea0c12aeaa0de29eafcec7eaa3de99ea68ef6ee6eaa8e68e67eaf8e67e57ea18ea7e67ea78e67e87e37ea0de767e),([w0,w2,w3,w1,w53,w4,w5,w10],0xa58ef6ee6ea08e77e47ea98ef6ee6ea2de5c97ea82cf6ee6eadde9c77e47eae9ef7eae9e49ef6ee6eae9e49e77e47eaa20ec7e97eab7ef6ee6e27eaa9e77e47e27ea7c2b7e27ea49eb7e27eaa59ee7ef6ee6ea09ee7e77e47ea7c209ee7eae9e09ee7ea88ec7ea6de67e07eaf6ee6e67e07ea77e47e67e07ea6de67e07ea6de67ea18ea7e07ea59ee7e67e07e),([w0,w2,w3,w1,w206,w4,w5,w6],0xac8e58ea3e8ea398ea5c8cf7ea1c4cf6ee6ea347eae9ef7ea4bee9ef6ee6ea347eaa4de97e27eab7ef6ee6e27ea347ea4de6b7ea4beb7e27ea2dee7eaf6ee6e87e37ea377ea4de987eae9e87eac7e87e37ea4de99eaf6ee6e67e07ea377ea4de707eafcee9e67ea18ea7e07ea67e87e07e37e),([w0,w7,w52,w3,w1,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea79ef7ea29ef6ee6e17ea29ed8e47ea7de97e27eab7ef6ee6e27ea7de48e27ea29eb7e17e27ea9dee7ea8f6ee6e37ea2b8ed7ea229e17e37ea6c7e37ea7de72e87eac9e5aea5b8e87eae9e87eaa6587e37ea9de99eaf6ee6e67e07eaa8e67e07ea28e67ea18ea7e07ead7e67e37ea7de87e07e),([w0,w2,w3,w1,w46,w4,w5,w6],0xac8e58ea369ea3d8ea5c8cf7ea1c4cf6ee6ea347eae9ef7eae9e29ef6ee6ea347eaa0de97e27eab7ef6ee6e27ea347ea4de6b7e27eae9e29eb7e27ea8dee7eaf6ee6e87e37ea3b8ea5987eae9e87eac7e87e37ea8ee99eaf6ee6e67e07ea3a8ea0de707ea0de67ea18ea7e07ea67e87e07e37e),([w0,w2,w11,w3,w1,w46,w5,w6],0xac8e58eae8ef7ea98ef6ee6eae9ef7eae9e29ef6ee6eaa0deaae97ead9ef6ee6ea6b9e77eae9e29eb9ea369ea3d8ea347ea347eaa9dee7eaf6ee6e87e37ea577e87eae9e87ea39e87e37ea3b8ea9de99eaf6ee6e67e07ea0de67ea0de67ea9dea7e07ea3a8ea67e87e07e37e),([w0,w2,w3,w1,w46,w4,w5,w110],0xac8e58ea369ea3d8ea5c2f7ea82cf6ee6ea347ea29ef7eae9e29ef6ee6ea347eaa0de97e27eab7ef6ee6e27ea347ea0deb7e27eae9e29eb7e27ea11eaf6ee6e87e37ea3b8ea29c87eae9e87eac7e87e37ea8ee99eaf6ee6e67e07ea3a8ea0de67ea0de67ea18ea7e07ea67e87e07e37e),([w285,w0,w2,w3,w1,w4,w5,w6],0xa1e6eae8e08ea1e6ea119ea1e6e57ea117eafce97e27ea1e6ea48e77e47e27ea117ea1dee7eafce1d7ead7e77e47e37ea157ea88ec7ea1a7ea168ea1a7ea117e57ea1a7ea178ea5c8c58ea1e6ea53d8e47ea0fce1aa4cac5ae37ea),([w167,w0,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea79ef7eaf8ef6ee6e17eaf8e77e47e17ea4de97e27eab7ef6ee6e27ea48e77e47e27eaf8eb7e17e27ea6dee7eaf6ee6e87e37ead7e77e47e37eaf8e17e87eac7e87e37ea4de97e07ea68ef6ee6ea78e77e47e07ea28e78ea68e18e07ea68e87e07e37ea5c8cf7ea4de1c4ca53a8ea4de7acafce618ea3ee937ea),([w0,w2,w3,w1,w53,w4,w5,w61],0xac8e58eae8e08ea98ef6ee6ea5c2f7ea82cf6ee6ea7de77e47ea49ef7eae9e49ef6ee6eae9e49e77e47eaa20eab7ef6ee6e27ea48e77e47e27ea7c2b7e27ea49eb7e27ea20ead7ef6ee6e37ead7e77e47e37ea7c2d7e37eae9ed7e37ea88ec7ea5ee67e07eaf6ee6e67e07ea77e47e67e07ea5ee67e07eafce49e67ea18ea7e07ead7e67e07e37e),([w0,w7,w2,w3,w1,w4,w470,w6],0xac8e58eae8e08ea898ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27ea6b7ee6e27ea48e77e47e27eab7e17e57e27ea1dee7ea2d7ef6e37ead7e77e47e37ead7e17e57e37ea88ec7eafce2c97eafce1ce6eafceb8ea4de49eaaafce99eaf6ee6e67e07ea77e47e67e07ea17e67e57ea18ea7e07ead7e67e07e37eafce107e),([w0,w2,w3,w1,w205,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea2de5c8ca1c4cc9ea53b8e77ea19ef7ea38ef6ee6ea29eb8e77ea20e549ea2de97e27eab7ef6ee6e27eab8e48e77e27ea26b7e27ea49eb7e27ea2dee7ead7ef6ee6e37eab8ed7e37ea6389eae9ed7e37ea88ec7ea2de97e07eaf6ee6e67e07eab8e77e67e07eafce67e07eaf8e67e57ea18ea7e07ead7e67e07e37e),([w0,w2,w3,w1,w414,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea5c8cf7ea1c4cc9ea53d8e47ea19ef7ea38ef6ee6ea29ed8e47ea0de49ea0de97e27eab7ef6ee6e27ea0de48e27ea26b7e27ea49eb7e27eaddee7eaf6ee6e87e37eab8e89ea5987e37eae9e87eac7e87e37eadde97e07eaf6ee6e67e07eaa8e67e07ea7de707eaf8e67e57ea18ea7e07ea67e87e07e37e),([w168,w0,w2,w3,w1,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea79ef7eaf8ef6ee6e17ead8ef8e47e17ea0de97e27eab7ef6ee6e27ea0de48e27eaf8eb7e17e27ea3dee7eaf6ee6e87e37eab8e89eaf8e17e87eac7e87e37ea3de99eaf6ee6e67e07eaa8e67e07ea28e67ea0de27e07ea67e87e07e37ea5c8cf7ea0de1c4ca53a8ea0de73afce618ea0de987ea),([w0,w2,w3,w1,w46,w4,w5,w10],0xa58ef6ee6ea69e08ead8ef6ee6e47ea8de5c97ea82cf6ee6ea29cd8e47eae9ef7eae9e29ef6ee6ea29ed8e47eaa7dec7e97eab7ef6ee6e27ea9dea9e27ea2de7cb7e27eae9e29eb7e27eaa59ee7ef6ee6ea6beb8ee7ea8de29cae9e6bea88ec7ea9de67e07eaf6ee6e67e07eaa8e67e07ea3de6c67ea8de29e67ea18ea7e07ea59ee7e67e07e),([w0,w72,w14,w3,w1,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea79ef7ea49ef6ee6e17ea49ed8e47e17ea0de97e27eab7ef6ee6e27ea0de48e27ea49eb7e27ea0de09ea2ae4aeaae9e3bea6d7ec7ea3dee7ea8f6ee6e37ea53b8ea249e17e37ea2c7e87ea653d7ea3de99eaf6ee6e67e07eaa8e67e07ea28e67ea18ea7e07ea0ded7e07ea67e87e07e37e),([w0,w2,w3,w1,w416,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea5c8cf7ea1c4cf6ee6ea53d8e47eae9ef7eae9e49ef6ee6ea29ed8e47eaa0de97e27eab7ef6ee6e27ea0de48e27ea26b7e27ea49eb7e27ea9dee7eaf6ee6e87e37eab8e89ea0de59ae9e87eac7e87e37ea9de99eaf6ee6e67e07eaa8e67e07ea3de67e07ea0de67ea18ea7e07ea67e87e07e37e)]
noncomputable def mtop_G8x18:=[([w0,w2,w3,w39,w4,w5,w6],0xaac58eaac08eafce98ef6ee6eaacf7ea4de38ef6ee6ea0de77e47e17e57eaac97eafceb7ef6ee6e27eafce48e77e47e27ea4deb7e17e57e27ea0ace7ea1def6ee6e87e37ea0de2ded7e77e47e37ea2ded7e17e57e37ea1dec7e87e37eaac97eafcef6ee6e67e07eafce77e47e67e07ea4de17e67e57e07eafce18ea7e07ea1de67e87e07e37e),([w44,w0,w2,w3,w1,w56,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1dee7ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eafce97e07eaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37ea0fce97ea0fcee6eaa07de57eaaa),([w44,w0,w2,w3,w1,w4,w5,w144],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1dee7ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eafce97e07eaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37eaafce2ce6ea0fce47ea07de57eaaa),([w9,w0,w2,w3,w39,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eaac97eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1de59eafcef6ee6e37ea89e77e47ea6de17e37ea88ec7eaac97ea78ef6ee6e07ea78e77e47e07ea78e17e57ea1de27e07ea0aecaea01de97ea01dee6ea0ee0de77e47ea3ee0de17e57ea1de39eaa),([w44,w0,w2,w3,w1,w4,w5,w37],0xac8e58ea08e77e47ea98ef6ee6eaf7e17e57ea38ef6ee6ea77e47e17e57eaeca9e97eab7ef6ee6e27eaa9e77e47e27eab7e17e57e27eaecae7ef6ee6e37ea09e77e47e37ea09e17e57e37ea88ec7eaeca78ef6ee6e07ea78e77e47e07ea78e17e57ea1be18e07ea1bee7e07e37eaa1de2ce6ea05de47ea06de57eaaa),([w0,w2,w3,w49,w4,w5,w6],0xaf0e58ea369ea3d8eaf0ef7ea0de1c4cf6ee6ea347eaf0e97ea0deb7ef6ee6e27ea347ea0de6b7e57e27ea0f0ee7ea5def6ee6e87e37ea3b8ea8de217e87ea7de0dec7e87e37eaf0e97ea5def6ee6e67e07ea3a8ea0de717e67ea3de18ea7e07ea5de67e87e07e37e),([w9,w0,w2,w3,w49,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea19ef7ea38ef6ee6ead8e47e17e57eaf0e97eab7ef6ee6e27ea3de48e27eab7e17e57e27ea5de59ea5def6e37eab8e89ea9de217ea88ec7eaf0e97ea78ef6ee6e07eaa8e78e07ea778e17ea3de27e07ea0aecaea05de97ea05dee6ea05de3a0de17e57ea7de0de39eaa),([w55,w0,w2,w3,w1,w4,w5,w37],0xac8e58ea69e08ead8ef6ee6e47eaf7e17e57ea38ef6ee6ead8e47e17e57ea7dea9e97e27eab7ef6ee6e27eacdea9e27eab7e17e57e27ea7dae7ef6ee6e37eab8e89eaeee17e37ea88ec7ea7da99ef6ee6e07eaa8e99e07ea99e17e57ea1be18e07eae7e99e07e37eaa5de2ce6eaa0eee57ea0cde27eaa),([w9,w0,w2,w3,w1,w4,w25,w10],0xa1297ef6ea08e77e47eaf6ee6e77e47eaf7e17e57eaf6ee6e17e57ea77e47e17e57ea1de97e27eab7ef6ee6e27eaa9e77e47e27eab7e17e57e27eaa1de2f6eafbe77e47ea6de17e57ea88ec7ea141e78ea278ef6e07ea78e77e47e07ea78e17e57ea1de27e07ea4ce0aeaaa5de77e47ea6de17e57ea1dea9eaa),([w274,w0,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea79ef7eaf8ef6ee6e17eaf8e77e47e17ea3ee97e27eab7ef6ee6e27ea48e77e47e27eaf8eb7e17e27ea6de59ead7ef6ee6e37ead7e77e47e37eaf8ed7e17e37ea88ec7ea3ee97e07ea68ef6ee6ea78e77e47e07ea28e78ea68e18e07ea68ed7e07e37ea3ee5c8ca3ee1c4ca3ee53a3eeac9a3ee627eaa),([w275,w0,w2,w3,w1,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea19ef7ea38ef6ee6ead8e47e17e57ea7de97e27eab7ef6ee6e27ea7de48e27eab7e17e57e27ea5dee7eae7ef6ee6e37eab8e89ea7de17e37ea88ec7ea5de97e07eaf6ee6ea7e07eaa8ea7e07ea17ea7e57e07ea18ea7e07eae7ea7e07e37ea7de5c8ca7de1c4ca7de53a07de9a7de627eaa),([w276,w0,w2,w3,w1,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea79ef7eaf8ef6ee6e17ead8ef8e47e17ea0de97e27eab7ef6ee6e27ea0de48e27eaf8eb7e17e27ea3de59eaf6ee6e87e37eab8e89eaf8e17e87eac7e87e37ea3de99eaf6ee6e67e07eaa8e67e07ea28e67ea0de27e07ea67e87e07e37ea0de5c8ca0de1c4ca0de53a0de39a0de627eaa),([w282,w0,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1dee7eaf6ee6e87e37ead7e77e47e37ea17e87e57eac7e87e37eafce97e07eaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07eaa7e87e07e37ea5c8cf7eafce1c4ca53a8eafceac9aaac987e37ea),([w0,w2,w3,w31,w46,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea19ef7ea0c1f6ee6ea1d8e47e57ea0de29e97ea0dee9ee6ea0de347ea0de73a0de97e27eab7ef6ee6e27ea0de48e27ea28eb7e57e27ea0de29e27ea8dee7eaf6ee6e87e37eab8e89ea128e87ea0dee9eac7e87e37ea8ee99eadaef6ee6ea3aea8e67ea28e67eaa18ea7e67ea78e67e87e37e),([w44,w0,w2,w3,w1,w4,w5,w61],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27eaece7e97ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eaec78e97e07eaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37eaafce82ca0fce47ea02defce57eaaa),([w0,w2,w3,w45,w373,w1,w5,w6],0xac8e58ea19ef7ea38ef6ee6eafce297eafce8f6ea0def8e57ea3e8ea13a3a8eaafcec7e97ead9ef6ee6ea48ec7e17e57ea0fce6a3a8ea3dee7eaf6ee6e87e37ea17e87e57ea1de287e37ea377eac7e87e37eafce97e07ea68ef6ee6ea3ae17e57eaa3a68e48ec7e07ea68e87e07e37e),([w0,w14,w2,w11,w3,w1,w5,w10],0xa58ef6ee6eaf7e17e57ea38ef6ee6ea0cde97ead9ef6ee6eab9e17e57ea208e47ea8d8ef6ee6ead8e47e17e57eaaa59ee7ef6ee6ea9de17e57eaa9e88eacde247eaa2ae98ea9de29eacde7c77ea7c277e47eaa3de67e07eaf6ee6e67e07ea17e67e57eaddea9ea7eaa8e67e07ea59ee7e67e07eacde77e07e)]
noncomputable def mtop_G8x19:=[([w44,w0,w2,w3,w1,w4,w5,w10],0xa58ef6ee6ea08e77e47ea98ef6ee6eaf7e17e57ea38ef6ee6ea77e47e17e57eafcec7e97eab7ef6ee6e27eaa9e77e47e27eab7e17e57e27eaa59ee7ef6ee6ea09ee7e77e47ea09ee7e17e57ea88ec7eaec97ea7eaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07ea59ee7ea7e07eaa1de2ce6ea1de9c47ea02de1de57eaaa),([w9,w0,w2,w3,w1,w4,w77,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57ea1de97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1de59eafcef6ee6e37ea89e77e47ea6de17e37ea88ec7ea1de97e07ea78ef6ee6e07ea78e77e47e07ea78e17e57ea1de27e07ea0aecaea1de2c97ea1de1ce6ea0ee7de77e47ea3ee7de17e57ea1de39eaa),([w9,w0,w2,w3,w1,w4,w464,w6],0xac8e58eae8e08ea98ef6ee6ea79ef7ea38ef6ee6e17ea38e77e47e17ea3de97e27eab7ef6ee6e27ea48e77e47e27ea38eb7e17e27ea6de59ea4de2f6e37ea89e77e47ea4de38e17e37ea88ec7ea6de97e07ea78ef6ee6e07ea78e77e47e07ea78e38e17ea3de27e07ea0aecaea6de2c97ea4decc1ce6eaaee77e47ea0de38e17ea3ee0de39eaa),([w0,w2,w333,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea29e77e47ea4deb7e97ea48eb7ef6ee6ea48eb7e77e47ea49eb9ea5c8cf7ea1c4cc9ea5377e47ea4de6acaa2dee7eaf6ee6e87e37ead7e77e47e37ea4de87e57ea39e87e37eafce987e37ea4de99eaf6ee6e67e07ea77e47e67e07eaf8e67e57ea4dea7e07eafce67e07ea67e87e07e37e),([w55,w0,w2,w3,w1,w4,w5,w10],0xa58ef6ee6ea69e08ead8ef6ee6e47eaf7e17e57ea38ef6ee6ead8e47e17e57ea7dec7e97eab7ef6ee6e27eacdea9e27eab7e17e57e27eaa59ee7ef6ee6ea6ceb8ea8de17e57ea88ec7ea7d97e67eaf6ee6e67e07eaa8e67e07ea17e67e57ea18ea7e07ea59ee7e67e07eaa5de2ce6eaa08de57ea5de7c27eaa),([w9,w0,w2,w3,w1,w4,w465,w6],0xac8e58ea69e08ea98ef6ee6e47ea19ef7ea38ef6ee6ea98e47e17e57ea3de97e27eab7ef6ee6e27ea48e98e47e27eab7e17e57e27ea5de59ea5de2f6ea89e98e47ea9de17e37ea88ec7ea5de97e07ea778ee6e07ea78e98e47e07ea78e17e57ea3de27e07ea0aecaea5de2c97ea0decc1ce6ea5de398ea0de17e57ea7de0de39eaa),([w9,w0,w2,w3,w1,w4,w25,w37],0xac8e58ea08e77e47eaf6ee6e77e47eaf7e17e57eaf6ee6e17e57ea77e47e17e57ea1de97e27eab7ef6ee6e27eaa9e77e47e27eab7e17e57e27eacc59e97ea1de2f6ea89e77e47ea6de17e37ea88ec7ea41ea278ef6e07ea78e77e47e07ea78e17e57ea1de27e07ea0aecaeaaa5de77e47ea6de17e57ea1dea9eaa),([w0,w2,w3,w31,w53,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea0c1f6ee6ea28e77e47e57eafce49e97eafcee9ee6eafce49e47ea4de7acafce97e27eab7ef6ee6e27ea48e77e47e27ea1b7e57e27eafce49ea6dee7eaf6ee6e87e37ead7e77e47e37ea128ed7e37eafcee9eac7e87e37eafce99eadaef6ee6ea3ae77e47e67ea28e78eaa18ea7e67ea78e67e87e37e),([w0,w29,w3,w1,w207,w4,w5,w6],0xa4f6eae8e08ea6de447ea82cf7ea4f6eaadefced8e47ea419ea438ea429eaabde97e27ea6de427ea48e77e47e27ea4defceb7e27ea449ea6dee7ea4f6ea89e77e47eaa4a39e87e37ea107ea168ea178ea107ea457ea168ea107e),([w32,w2,w3,w1,w4,w15,w5,w6],0xac8e58ea44e2f7ea0de8e6ea69e08ea9aef6ee6e47eaa79ef7ea29ef6ee6e17eaa9ae29ea0de97e27ead9ef6ee6ea1de639e27ea0de39e27ea29e39e17e27ea8de59eaf6ee6e87e37ea8de87eab8e89ea29e17e87eac7e87e37ea8de97e07ea4f6ee6e67ea0de67ea53a8ea28e67ea39ea7e27e07ea67e87e07e37e),([w0,w52,w2,w11,w3,w1,w5,w6],0xac8e58ea79ef7ea29ef6ee6e17ea9deaae97ead9ef6ee6ea29eb9e17ea69e08ead8ef6ee6e47ea29ed8e47e17eaa09de87ea5aef6ee6ea29e17e87ea7de39e87eaabeb8ea9dee8ea98ef6ee6ea329e77e17ea9de677eaedeb8eaa9de99eaf6ee6e67e07ea28e67ea9dea7e07eaa8e67e07ea9de87e07ea0de77e67e)]
noncomputable def mtop_G8x20:=[([w0,w2,w3,w1,w410,w4,w5,w6],0xa1e6eae8e08ea1e6ea5c8cf7ea1f6ea53d8e47ea119ea1e6e57ea1e9eaa0de97e27ea1e6ea48e77e47e27ea26b7e27ea149ea6dee7ea1f6ea89e77e47ea1a157eac7e87e37ea107ea167e07ea167ea107ea157e07ea1a7ea107e),([w0,w2,w3,w348,w1,w4,w5,w6],0xa1e6eae8e08ea1e6ea119ea1e6e57ea129ea5c8cf7ea1e6ea53d8e47ea157ea0de97e18ea1e6ea48e77e47e18ea149ea26b7e18eaceee7ea1f6ea89e77e47ea157ea1a39e87e37ea107ea167e07ea167ea157e07ea107ea7ae18ea107e),([w0,w2,w3,w1,w4,w27,w28,w6],0xac8ef7ea0de30e2ca4de1c5e6ea69e08ea53a8eaa79ef7ea38ef6ee6e17ea0de917ead8e38e47e17ea0de97e27ea6e6e18eaa0de1aea38eb7e17e27ea3dee7eaf6ee6e87ea3de87e37eab8ed7e37ea38e17e87eac7e87e37ea3de99eaf6ee6e67e07ea03de0caa8e67e07ea38e17e67ea68e18e07ea67e87e07e37e),([w0,w7,w29,w3,w1,w4,w5,w6],0xafce58eae8e08eafcef6e47ea19ef7ea5ee38ea77e47e17e57eafce97e27eafcef6e27ea48e77e47e27eab7e17e57e27ea1dee7ea1de237ead7e77e47e37ead7e17e57e37ea639e37eafce2c97eafce0c1cafceb8ea4de49eaafce737eafce97e07eafce68ea78e77e47e07ea78e17e57ea68e18e07ea268ed7e07eafce707e),([w0,w14,w29,w3,w1,w4,w5,w6],0xa858ea808ea8f6ea8f7eaade38ead8e47e17e57ea897ea8f6eaade48e27eab7e17e57e27ea5dee7ea5de237ea5de53a17e87e57ea39e87e37ea5de82ca5de0c1caaade29eafcec7ea5de53a897ea8f6eaa8e78e07ea78e17e57ea68e18e07ea8a5de707e),([w9,w171,w2,w3,w1,w4,w5,w6],0xa1e6eae8e08ea1e6ea119ea1e6e57ea117ea1de97e27ea1e6ead9e77e47e27ea117ea1de59ea1f6ea89e77e47ea157ea88ec7ea12a1707ea178ea138ea17a107ea1de2ca7ea1e6ea68e77e47ea7ea157ea6d9ea7e27eaa107e),([w58,w8,w0,w2,w3,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea77e47e17e57ea8aef6ee6eafce77e27ea5ee57e27ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7ea68ef6ee6ea68e77e47ea7ea68e17ea7e57ea7ae18ea1dea7e37eafcef6ee6eafcea8ea5ee28eaa1def9eaafce0c1afce08eafcef7eaafcefc37eaa),([w166,w0,w2,w3,w1,w4,w5,w10],0xa497ef6ee6ea08e77e47ea98ef6ee6eaf7e17e57ea38ef6ee6ea77e47e17e57eafcec7e97eab7ef6ee6e27eaa9e77e47e27eab7e17e57e27eaa59ee7ef6ee6ea09ee7e77e47ea09ee7e17e57ea88ec7ea1de107eaf6ee6e67e07ea77e47e67e07ea17e67e57ea18ea7e07ea59ee7e67e07ea1de5c3a1de2ce6eaaa1de18ea1de2e7ea),([w0,w2,w3,w1,w412,w4,w5,w6],0xa1e6eae8e08ea1e6ea5c8cf7ea1e6ea53d8e77ea119ea1e6e57ea129ea157eabde97e27ea1e6eaa8e48e77e27ea4de6b7e27ea149eabdee7ea1f6eaa8e89e77ea1a157eac7e87e37ea107ea1e6e07ea178ea107ea157e07ea168ea107e),([w0,w2,w3,w1,w415,w4,w5,w6],0xa1e6eae8e08ea1e6ea5c8cf7ea1f6ea53d8e47ea119ea1e6e57ea129eaa2de97e27ea1e6ea48e77e47e27ea4de6b7e27ea1e9ea2dee7ea1f6ea89e77e47ea1a157eac7e87e37ea107ea167e07ea167ea107ea157e07ea1a7ea107e)]
noncomputable def mtop_G8x21:=[([w44,w0,w2,w3,w1,w4,w77,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1dee7ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eafce97e07eaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37eafce2c97eaa0fce47ea07de57eaaa),([w44,w0,w2,w3,w1,w4,w25,w6],0xac8e58eae8e08eaf6ee6e77e47ea19ef7eaf6ee6e17e57ea77e47e17e57ea1de97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1de59ea1def6e37ea4ae77e47e37ea4ae17e57e37ea88ec7ea1de97e07ea78ef6ee6e07ea78e77e47e07ea78e17e57ea68e18e07ea4ae68e07e37ea1de2c97eaa05de47ea06de57eaaa),([w89,w0,w2,w3,w1,w4,w5,w10],0xa58ef6ee6ea08e77e47ea98ef6ee6ea79ef7eaf8ef6ee6e17eaf8e77e47e17ea2de97e27eab7ef6ee6e27eaa9e77e47e27eaf8eb7e17e27eaa09e59ef6ee6ea09e59e77e47eaf8e09e59e17ea88ec7ea51e97e67eaf6ee6e67e07ea77e47e67e07ea28e67ea68e18e07ea09e59e67e07eaa2de2ce6ea2de9c47eaa2de7c27eaa),([w0,w16,w2,w3,w43,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea79ef7ea4f6ee6e17eadeed8e47e17eabde97e27eab7ef6ee6e27ea48e77e47e27ea4deb7e17e27ea6de6bea5aef6ee6ea3be77e47e87ea6de917ea3bec7e87ea6de19ea38ef6ee6ea8eeb8eaa0dec7eaa6de99eaf6ee6e67e07ea77e47e67e07ea2967e07ea18ea7e07ea6de87e07eaeae67e),([w9,w0,w16,w3,w43,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea79ef7eabaef6ee6eadeed8e47e17eabde97e27eab7ef6ee6e27ea48e77e47e27ea4deb7e17e27ea6de59eaf6ee6e57e37eab8e89eaa88ec7ea6de97e07ea78ef6ee6e07ea78e77e47e07ea28e78ea2fe27e07ea0ce57e37ea6de6bea6de5aea3be77e47e87eaa3be39e87ea6de57e37ea),([w55,w0,w2,w3,w1,w4,w25,w6],0xac8e58ea69e08ea3d8ef6e47ea19ef7eaf6ee6e17e57ead8e47e17e57eaade97e27eab7ef6ee6e27eaade48e27eab7e17e57e27ea5de59ea5def6e37eab8e89ea5ae17e57ea88ec7ea5de97e07ea78ef6ee6e07eaa8e78e07ea78e17e57eaade27e07ea0ae5ae37ea5de2c97eaaa0ade4a0ade27eaa),([w9,w0,w16,w3,w1,w4,w5,w37],0xa1c8e97ea08e77e47ea98ef6ee6ea79ef7eabaef6ee6eabde77e17ea9de97e27eab7ef6ee6e27eaa9e77e47e27eabdeb7e17ea6de59eaa3ef6ee6e37eab8e89eaa88ec7ea6de107ea78ef6ee6e07ea78e77e47e07ea28e78ea9de27e07ea0cecaeaa6deebeaeee09e77e47ea6de6bea1eea9e09ea6de6c37ea),([w9,w0,w177,w3,w1,w4,w5,w6],0xa1f6eae8e08ea1c9ea119ea138ea117eafce97e27ea1c9ea48e77e47e27ea117eafce59ea1f6ea89e98ea138ead9e88e27ea107ea178e07ea178ea157e07eafce127ea107ea1de2c97ea1f6eae7ed7e77e47ea157ea639ed7ea1a),([w9,w0,w94,w3,w1,w4,w5,w6],0xa1e6eae8e08ea1e6ea179ea1e6e17ea117ea4de97e27ea1e6ea48e77e47e27ea117ea4de59ea1f6ea89e98ea138ea88ec7ea107ea1e6e07ea178ea138e07ea4de127ea107ea6de2c87ea1e6ead7e77e47e87ea138ea39ed7e87ea1a),([w9,w0,w178,w3,w1,w4,w5,w6],0xa1f6ea69e08ea12aea119ea138ea117ea8ee97e27ea12aea48e98e47e27ea117ea5de59ea1f6ea89e98e47ea138ea88ec7ea107ea178e07ea178ea157e07eadde127ea107ea5de2c87ea1f6ea598e47e87ea157ea39ee7e87ea1a),([w121,w0,w2,w3,w1,w4,w5,w10],0xa497ef6ee6ea08e77e47ea98ef6ee6eaf7e17e57ea38ef6ee6ea77e47e17e57eafcec7e97eab7ef6ee6e27eaa9e77e47e27eab7e17e57e27eaa59ee7ef6ee6ea09ee7e77e47ea09ee7e17e57ea88ec7ea1de107eaf6ee6e67e07ea77e47e67e07ea17e67e57ea18ea7e07ea59ee7e67e07ea1de5c9a1de2ce6ea1de9c47eaaa1de2e7ea),([w0,w2,w3,w1,w17,w4,w28,w6],0xa4e6eae8e08ea4e6ea4de30e2ca4de0c6a0de77e47ea979ea49e6ea917eaa4de97e27ea4e6eab9e77e47e27eaa9a2dee7ea4f6ead7e77e47e37ea2ded7e37ea949eac7e87e37ea107ea1467ea167ea168ea167ea168ea107e),([w0,w21,w3,w1,w4,w5,w220],0xaad0caad97ea5de98ef6ee6eaad1a6de38ef6ee6ea8de77e47e17e57ea0ad27ea1deb7ef6ee6e27eacdea9e77e47e27ea9eeb7e17e57e27eaa1de2ce7ef6ee6ea5de09ee7e77e47ea6de09ee7e17e57ea1de88ec7ea6c07ea6c67ea6c67ea6c07ea6ca7ea6c07e),([w0,w21,w2,w3,w1,w4,w5,w220],0xa0c1f6ee6ea08e77e47ea98ef6ee6eaf7e17e57ea38ef6ee6ea77e47e17e57ea1de97e27eab7ef6ee6e27eaa9e77e47e27eab7e17e57e27ea6ca1def6ee6ea5de77e47ea6de17e57ea1dec7eaa1de2cf6ea5de77e47ea6de17e57ea1dec7eaa6c07eaf6ee6e67e07ea77e47e67e07ea17e67e57ea18ea7e07ea6c07ea6c07e),([w0,w92,w2,w3,w1,w4,w5,w10],0xa497ef6ee6ea08e77e47ea98ef6ee6eaf7e17e57ea38ef6ee6ea77e47e17e57eafcec7e97eab7ef6ee6e27eaa9e77e47e27eab7e17e57e27eaa59ee7ef6ee6ea09ee7e77e47ea09ee7e17e57ea88ec7eaa82cc9ea1de9c47eaaaa1de107eaf6ee6e67e07ea77e47e67e07ea17e67e57ea18ea7e07ea59ee7e67e07ea1de67e),([w0,w2,w183,w3,w1,w4,w5,w10],0xa497ef6ee6ead8e08e77ea98ef6ee6ea3c57ea3c38ea3c29ea7dea9eb7e97eaa9eb7ef6ee6ead8ea9eb7e77ea3c49ea3c5ca3c2caaaaa59ee7ef6ee6ead8e09ee7e77ea3c57eaa9e88ea3c2abde107eaf6ee6e67e07eabde67e07ea3c57eabdea7e07ea3c6ca59ee7e67e07e),([w0,w11,w3,w196,w1,w4,w5,w10],0xa58ef6ee6eacde377ea98ef6ee6eaf7e17e57ea38ef6ee6eaede77e17e57ea00e08ee7eacdee7ee6eacdee7e77eacde09e57eacdef9ead9ef6ee6eacde1aeab9e17e57eaa9e88ea2de08eacde8f6eaa4ee2de17e57eaaa3de67e07eaf6ee6e67e07ea3de67e07ea17e67e57ea78e59ee7e07eaddea9ea7ea3de67e07e),([w0,w2,w11,w19,w3,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea7de17e57eafcef6ee6ea7ca7de17e57eac9e58eafce53a79ef7eaa82cf6ee6eaa7de17e57eaa1dad7ef6ee6e37ea7de77e37ead7e17e57e37ea94e7ca7ca10e2f9eaf6ee6e67e07eafce67e07ea17e67e57eafcea7e07eafce67e07eafce67e07ead7e67e07e37e),([w0,w2,w337,w19,w3,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea77e47e17e57eab7ef6ee6e27ea1d47e27eab7e17e57e27eac9e58ea69e08ea79ef7eaafce82caa2de79eaaad7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7ea10ea10eaf6ee6e67e07ea77e47e67e07ea17e67e57ea18ea7e07eafce67e07eafce0aead7e67e07e37e)]
noncomputable def mtop_G8x22:=[([w44,w0,w2,w3,w39,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eaac97eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1dee7ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eaac97eaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37ea0fce97ea0fcee6ea0fce47eaaaa),([w9,w0,w2,w3,w1,w56,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57ea1de97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1de59eafcef6ee6e37ea89e77e47ea6de17e37ea88ec7ea1de97e07ea78ef6ee6e07ea78e77e47e07ea78e17e57ea1de27e07ea0aecaea01de97ea01dee6ea7de577e47ea3ee7de17e57ea1de39eaa),([w9,w0,w2,w192,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea79ef7eaf8ef6ee6e17eaf8e77e47e17ea3de297eab7ef6ee6e27ea48e77e47e27eaf8eb7e17e27ea6de59ea4def6ee6e37ea89e77e47ea4def8e17e37ea288e27ea6de97e07ea78ef6ee6e07ea78e77e47e07ea28e78ea3de27e07ea0aecaea06de97ea6de4e6eaaee77e47ea0deeaea3ee639eaa),([w9,w0,w2,w3,w1,w212,w5,w6],0xac8e58eae8e08ea98ef6ee6ea79ef7eaf8ef6ee6e17eaf8e77e47e17ea3de97e27eab7ef6ee6e27ea48e77e47e27eaf8eb7e17e27ea6de59ea4def6ee6e37ea289e47ea4def8e17e37ea88ec7ea6de97e07ea78ef6ee6e07ea78e77e47e07ea28e78ea3de27e07ea0aecaea06de97ea6de4e6ea0de577e47ea0deeaea3ee0de39eaa),([w89,w0,w2,w3,w1,w4,w5,w37],0xa4c8e97ea08e77e47ea98ef6ee6ea79ef7eaf8ef6ee6e17eaf8e77e47e17ea3eea9e97e27eab7ef6ee6e27eaa9e77e47e27eaf8eb7e17e27ea51ea09ef6ee6e37ea09e77e47e37eaf8e09e17e37ea88ec7ea51ea99ef6ee6e07ea99e77e47e07ea28e99eacbe18e07ea09e99e07e37eaa6de2ce6ea03de47eaa0cee27eaa),([w9,w0,w2,w102,w1,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea19ef7ea38ef6ee6ead8e47e17e57ea3de297eab7ef6ee6e27ea3de48e27eab7e17e57e27ea5de59eafcef6ee6e37eab8e89ea9de17e37ea288e27ea5de97e07ea78ef6ee6e07eaa8e78e07ea78e17e57ea3de727ea0aecaea05de97ea05dee6ea05de3a0de17e57ea7de639eaa),([w9,w0,w16,w3,w1,w4,w5,w10],0xa297ea297ea98ef6ee6ea12abaef6ee6eabde77e17ea9de227eab7ef6ee6e27eaa9e77e47e27eabdeb7e17eaa1de59ef6ee6eafbeb8eaa88ec7ea93e2a78ef6ee6e07ea78e77e47e07ea28e78eafde18e07ea4ce0ceaa6deebea8de09e77e47ea6de6bea1eea9e09ea6de6c59ea),([w277,w0,w2,w3,w1,w4,w5,w6],0xa1e6eae8e08ea1e6ea119ea1e6e57ea117eafce97e27ea1e6ea48e77e47e27ea117ea1dee7ea1f6ead7e77e47e37ea157ea88ec7ea107ea1a7e07ea1a7ea157e07ea1a7ea107eafce5c8ca1e6ea5398ea138ea4cacd9e27eaa),([w278,w0,w2,w3,w1,w4,w5,w6],0xa1e6eae8e08ea1e6ea179ea1e6e17ea117ea4de97e27ea1e6ea48e77e47e27ea117ea2de59ea1f6ead7e77e47e37ea138eac7e87e37ea107ea167e07ea167ea167ea168ea107ea4de5c8ca1e6ea5398ea138eafce6d9eaa),([w279,w0,w2,w3,w1,w4,w5,w6],0xa1e6ea69e08ea1e6ea119ea1e6e57ea117ea0de97e27ea1e6ea48e98e47e27ea117ea5dee7ea1f6ea89e98e47ea157eac7e87e37ea107ea167e07ea167ea157e07ea1a7ea107ea0de5c8ca1e6ea4c398e47ea138eafced9eaa),([w0,w21,w3,w1,w4,w5,w10],0xaad0caad97ea5de98ef6ee6eaad1a6de38ef6ee6ea8de77e47e17e57ea0ad27ea1deb7ef6ee6e27eacdea9e77e47e27ea9eeb7e17e57e27eaa1de2ce7ef6ee6ea5de09ee7e77e47ea6de2e7e17e57ea1de88ec7ea6c07ea6c67ea6c67ea6c07ea6ca7ea6c07e),([w0,w21,w2,w3,w1,w4,w5,w10],0xa0c1f6ee6ea08e77e47ea98ef6ee6eaf7e17e57ea38ef6ee6ea77e47e17e57ea1de97e27eab7ef6ee6e27eaa9e77e47e27eab7e17e57e27eaa1def6ee6ea5de77e47ea6de17e57ea1dec7eaabd2cf6ee6ea5de77e47ea80e217e57ea1dec7eaa6c07eaf6ee6e67e07ea77e47e67e07ea17e67e57ea18ea7e07ea6c07ea6c07e),([w0,w92,w2,w3,w1,w4,w5,w61],0xa4c8e97eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57ea71eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea71ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eaa82cc9eafceb8eaaaafce107eaf6ee6e67e07ea77e47e67e07ea17e67e57ea18ea7e07ead7e67e07e37eafce67e),([w0,w175,w2,w3,w1,w4,w5,w10],0xa497ef6ee6ea08e77e47ea98ef6ee6eaf7e17e57ea38ef6ee6ea77e47e17e57eafcec7e97eab7ef6ee6e27eaa9e77e47e27eab7e17e57e27eaa59ee7ef6ee6ea09ee7e77e47ea09ee7e17e57ea88ec7eaa82c2aeaaa1dec7eaa1de107eaf6ee6e67e07ea77e47e67e07ea17e67e57ea18ea7e07ea59ee7e67e07ea1de3ae),([w0,w16,w2,w3,w24,w4,w5,w10],0xa497ef6ee6ead8e08e77ea98ef6ee6ea3c2a3cbaeaa2ee97e27eab7ef6ee6e27ead8ea9e77e27ea3c17eaaebef6ee6ea8ded8e77ea3c2a8de09ec7eaa3c38ea3c29ea3c257ea3c49eaabde107eaf6ee6e67e07eabde67e07ea3c28ea18ea7e07eabde67e07ea3c57e),([w48,w0,w2,w3,w1,w4,w5,w67,w6],0xa58ea58eaa08ea547ead8e47eaf7ea17e57eae6e57ea17e57ea97e27ea627eab7e27ea1aea57e27ea59eaa5aea4ae37ea17e37eac7ea97ea7ea0a7eaadeaa8ea17e57ea18eaa7e37eabc2a7de1ca1c4caa8ea28ea18ea237ea)]
noncomputable def mtop_G8x23:=[([w8,w0,w2,w3,w1,w4,w466,w6],0xa1e6eae8e08ea1e6ea119ea1e6e57ea117ea25e97ea1e6eafce77e27ea117ea1dee7ea1f6ead7e77e47e37ea157eac7e87e37ea1a7ea17a7ea1a7ea117e57ea1a1de137ea25e97ea1e6eafcea8ea128eaa1de87e37ea),([w8,w0,w2,w3,w1,w4,w28,w6],0xa1e6eae8e08ea1e6ea179ea0ca117ea4de97e27ea1e6ea3de77e27ea117ea3dee7ea1f6ead7e77e47e37ea138eac7e87e37ea0c68ea17e6ea0de0c47ea0c117ea0ca3de0c37ea4de30e2ca1e6ea3dea8ea128eaa5ee2de87e37ea),([w8,w0,w2,w18,w1,w4,w5,w10],0xa197ef6ee6ea08e77e47ea98ef6ee6eafde157ea38ef6ee6ea29e77e47eaf7ec7ea8aec9eabde77e27eaaa59ee7ef6ee6ea09ee7e77e47eafde09e57ea88ec7ea0bde1a68ef6ee6ea68e77e47ea7eaf8e68ea7e57ea9be18eafde59ea7ea5eea9eb7e97eaa9eb7ef6ee6eaa8ea9eb7eafdeb9ea2de6c27eafdea9ea),([w12,w0,w2,w3,w1,w4,w28,w6],0xa1e6ea69e08ea13a179ea0ca117ea0de97e27ea1e6ea0de48e27ea117ea3dee7ea1f6eab8ed7e37ea138eac7e87e37ea0c67ea0c67ea0ca0c67ea0de0c27ea0c78ea30e2c08ea13aa128ea0de18ea0de2ded7e37ea),([w0,w2,w3,w45,w1,w54,w5,w6],0xac8e58eafce297eafcef6ee6ea19ef7ea38ef6ee6ea0def8e57ea3e8ea13aa3a8eafcec7e97ead9ef6ee6ea0fce6a48ec7e17e57ea3a8ea3dee7eaf6ee6e87e37ea1de287e37ea17e87e57ea377eac7e87e37eafce97e07ea68ef6ee6eaa3ae17e57ea73a68e48ec7e07ea68e87e07e37e),([w299,w0,w7,w2,w3,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea77e47e17e57eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eafce2ce6eafceb8ea5ee49eaaaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37eafce0aeafce58eae8e08ea19ef7eafce627ea2e7e97eafce297ea),([w13,w0,w7,w2,w3,w1,w4,w5],0xa8f6ea8e6ea77e47e17e57ea8f6eaa9e77e47e27eab7e17e57e27ea82f6ea237ea209ea2a8c9ea5deb8ea6de49eaaa8f6ea5de47e07ea6de57e07ea1de27e07ea237ea6cec0aea1de58ea08e77e47eaf7e17e57eafce6a9e27ea237ea1de6c97ea),([w32,w2,w3,w1,w4,w444,w5,w6],0xac8e58ea5de297ea5de8f6eae8e08ea98ef6ee6eaa19ef7ea38ef6ee6ea0def8e57eaa8e77e17e57ea1ee97e27ead9ef6ee6ea01ee6aa8e39e77e27ea39e17e57e27ea5de59eaf6ee6e87e37ea1de287e37eaa8e89e77ea17e87e57eac7e87e37ea5de97e07ea68ef6ee6eaafaea8ea3ae17e57ea68e39e27e07ea68e87e07e37e),([w300,w0,w14,w2,w3,w1,w4,w5],0xad8ef6ee6e47ea38ef6ee6ead8e47e17e57eab7ef6ee6e27eacde48e27eab7e17e57e27eaf6ee6e87e37eab8e89ea17e87e57eac7e87e37ea6de2c2aeaa8ee29eacdec7eaaf6ee6e67e07eaa8e67e07ea17e67e57ea18ea7e07ea67e87e07e37ea6de7d0aea5de58ea5de53a19ef7eacde97e27ea2e7e97ea6de7d23a),([w13,w0,w14,w2,w3,w1,w4,w5],0xa8f6ea8e6ead8e47e17e57ea8f6ea3dea9e27eab7e17e57e27ea82f6ea2a9de217ea237ea82aeaa9de29ea3dec7eaa8f6ea5de47e07ea8de17e57e07eadde18e07ea237ea7d6c0aea5de58ea5de53af7e17e57eacdea9e27ea237ea5de6c3a),([w0,w2,w3,w1,w4,w142,w28,w6],0xa4e6ea30e2cf7ea0c1c5e6ea0de08ea4e6eaa979ea49e6ea917ea917ea0de97e27ea4e6ea0de48e27ea0de48e27ea917ea3dee7ea4f6ea0de4de87ea2dea8ed7e37ea9f8eac7e87e37ea107ea1467ea167ea167ea167ea168ea107e),([w0,w2,w3,w1,w4,w15,w28,w6],0xa4e6ea30e2cf7ea0de0c5a69e08ea43aa979ea49e6eaa9a0de97e27ea4e6ea0de48e27ea0de48e27ea917eaedee7ea4f6ea9de4de87eab8ed7e37ea929eac7e87e37ea107ea1467ea167ea167ea167ea168ea107e),([w0,w2,w22,w1,w26,w4,w5,w6],0xa1e6eae8e08ea1e6ea0d50ef7ea1f6ea0ded8e47ea119ea1e6e57ea129eaa2de297ea1e6ea48e77e47e27ea4defce2b7ea2de927ea2dee7ea1f6ea89e77e47eaa1a287e27e37ea167ea1f6e67ea167ea178ea167ea1a7ea178e),([w0,w2,w38,w1,w4,w5,w10],0xab1e0ca9ca8ea9c77eab1e1abde38ef6ee6ea9c77ea0b1e27eacde2cf6ee6e27ea9c77ea5febdeb7e17e57e27eaa5de59ee7ef6ee6ea9ca8eabde09ee7e17e57ea0cde2e7e27ea6c07ea6ca7ea9ca8ea6c07ea6ca7ea6c07e),([w55,w0,w2,w3,w1,w65,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea19ef7ea38ef6ee6ead8ef8e47e57eaaee97e27eab7ef6ee6e27ea7de48e47e27eab7e17e57e27ea5de59ea6cef6ee6e37ea389e47eaabe17e57e37ea88ec7ea5de97e07ea78ef6ee6e07ea378e47e07ea78e17e57eafae18e07ea0aecaea5dee8ea5de98eaa0aee57ea05de0ee27eaa),([w12,w0,w2,w3,w24,w1,w5,w10],0xa197ef6ee6eabde157ea38ef6ee6eabde69ea2ae0beaa7dec7e97eab7ef6ee6e27ea49eb7e27eabdeb7e47eaa59ee7ef6ee6eabde09e57ea6beb8ea88ec7ea0bde1a6aef6ee6eaf8e67e57eafaea8ea18ea7e67ea78e59ee7e67ead8e08e77ea98ef6ee6ea8de9aeabde6c47ead8e77e18ead8e09ee7e77ea)]
noncomputable def mtop_G8x24:=[([w0,w2,w180,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea79ef7eaf8ef6ee6e17eaf8e77e47e17ea4de97e27eab7ef6ee6e27ea48e77e47e27eaf8eb7e17e27ea5c8cf7ea1c4cc9ea53a8ea4de49ea2618ea2dee7eaf6ee6e87e37ead7e77e47e37eaf8e17e87eac7e87e37ea6987e37ea4de99eaf6ee6e67e07ea77e47e67e07ea28e67ea68e18e07ea4de707ea67e87e07e37e),([w0,w2,w328,w3,w1,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea79ef7eaf8ef6ee6e17ead8ef8e47e17ea0de97e27eab7ef6ee6e27ea0de48e27eaf8eb7e17e27ea5c8cf7ea1c4c2aea53a8ea7329eafce618ea3dee7eaf6ee6e87e37eab8e89eaf8e17e87eac7e87e37ea5987ea3de99eaf6ee6e67e07eaa8e67e07ea28e67ea68e18e07ea0de707ea67e87e07e37e),([w0,w2,w38,w1,w26,w4,w5,w6],0xa1e6eae8e08ea1e6eafdb1ef7ea1f6eadde5d8ea119ea1e6e57ea129eaadde297ea1e6eaa8e48e77e27ea4defce2b7ea1e9eaddee7ea1f6eaa8e89e77eaa1a287e27e37ea107ea1a7e07ea1a7ea107ea157e07ea1a7ea107e),([w9,w0,w29,w3,w1,w4,w25,w6],0xa1f6eae8e08ea5de147ea119ea117e57ea117ea1de97e27ea1de127ea48e77e47e27ea117ea1de59eaa89e77e47ea157ea39e88ea107ea1778ea178ea157e07ea1de127ea1a1de2c97eaa5de77e47ea157ea1de39eaa),([w9,w8,w2,w18,w1,w4,w5,w6],0xa1e6eae8e08ea1e6ea119ea1e6e57ea129ea17bea1c9ea127eaafde59ea1f6ea89e77e47ea157ea1c7eafde97e07ea1e6eaa8e48e07eafde78ea17a2be39eabde1bea1e6ea68e77e47ea7ea157eabde9beaa639ea7e),([w0,w2,w3,w191,w1,w4,w5,w6],0xa1e6eae8e08ea1e6ea119ea1e6e57ea129ea5c8cf7ea1e6ea53d8e47ea157ea0deb7e97ea1e6ea48eb7e77e47ea149ea4de639eabde59ea1f6ea89e77e47ea157ea1a39e87e37ea107ea167e07ea167ea157e07ea107ea19bea107e),([w0,w2,w3,w1,w30,w5,w10],0xacd0cacd3a8de2cf6ee6e47eacd1a6de38ef6ee6ea8de28e77e47e57ea0cd27ea9eeb7ef6ee6e27ea3dea9e77e47e27eabde3de28eb7e57e27eaa6de59ee7ef6ee6ea3de209ee7e47ea6de28e09ee7e57ea3de88ec7ea0cd6ca6c67ea6c67ea6c67ea6ca7ea6c78e)]
noncomputable def mtop_G8x25:=[([w9,w0,w72,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea79ef7ea49ef6ee6e17ea49e77e47e17ea3de97e27eab7ef6ee6e27ea48e77e47e27ea49eb7e27ea6de59ea16df6ee6eab8e89ea249e17e37ea12c7ea6de97e07ea78ef6ee6e07ea78e77e47e07ea28e78eafde18e07ea70ae37ea6de09ea6de4aea0ded7e77e47ea6de3bea639ed7ea76d7e37ea),([w0,w2,w3,w1,w395,w40,w4,w6],0xae8e08ea46e97ea0de77e47eac8e58ead8ef6ee6e47eaa4def7ea0de77e47eaa4def6ee6ea4de97e27eab9e77e47e27ea4de0c27ea8aef6ee6ea4deb9ea2dee7ead7e77e47e37ea2ded7e37eaf6ee6e87e37ea2de87eac7e87e37ea4de99ea68e77e47e67ea4de0c68eadaef6ee6ea28e67ea1a7e67e27ea78e67e87e37e),([w0,w93,w2,w3,w1,w4,w5,w10],0xa0c1f6ee6ea08e77e47ea98ef6ee6eaf7e17e57ea38ef6ee6ea77e47e17e57ea7c27eab7ef6ee6e27eaa9e77e47e27eab7e17e57e27eaa1def6ee6eafbe77e47ea6de17e57ea88ec7eaabd2cc9ea5de77e47ea6de17e57ea7c27eaa6c07eaf6ee6e67e07ea77e47e67e07ea17e67e57ea7ae18ea4ce67e07ea6c07e),([w0,w21,w14,w3,w1,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea19ef7ea38ef6ee6ead8e47e17e57ea0de97e27eab7ef6ee6e27ea0de48e27eab7e17e57e27ea0dead97ea0c12aeaa0dee9eafcec7ea5dee7eaf6ee6e87e37ea53b8ea217e57e37eac7e87e37ea0de73a5de99eaf6ee6e67e07eaa8e67e07ea17e67e57ea18ea7e07ea0de707ea267e87e07e),([w0,w128,w2,w3,w1,w4,w5,w10],0xa0c1f6ee6ea597e77e47ea98ef6ee6eaf7e17e57ea38ef6ee6ea77e47e17e57ea1de97e27eab7ef6ee6e27eaa9e77e47e27eab7e17e57e27eaa1def6ee6eafbe77e47ea6de17e57ea88ec7eaabd2c2aea9c47ea2de17e57ea1dec7eaa6c07ea68ef6ee6ea78e77e47e07ea78e17e57ea68e18e07ea4ce68e07ea6c07e),([w0,w16,w2,w18,w3,w4,w5,w10],0xa497ef6ee6ea08e77e47ea98ef6ee6ea2deb7e97eaa9eb7ef6ee6eaa9eb7e77e47ea3c2a3cbaea3c17eaaaebef6ee6ea9de09e47ea2dea9ea3c2aa3c38ea3c29ea3c49ea3c257eaabde107eaf6ee6e67e07ea77e47e67e07eafdeb7ea7ea3c28eabde67e07ea3c57e),([w0,w2,w336,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea29e77e47ea4deb7e97ea48eb7ef6ee6ea48eb7e77e47ea49eb9ea5c8cf7ea1c4cc9ea5377e47ea63e9e57eaa2dee7eaf6ee6e87e37ead7e77e47e37eae9e87ea39e87e37eafce987ea4de99eaf6ee6e67e07ea77e47e67e07eaf8e67e57ea4dea7e07eafce67ea67e87e07e37e),([w0,w52,w3,w1,w4,w5,w10],0xa72e87ea9c47ea9c47ea72e87ea8de29ef6ee6e17ea9cd8ea072e27ea9de8deb7ef6ee6e27ea09ca9ea9de29eb7e17e27eaa8de82cf6ee6ea9c47ea8de229ee7e17ea9de88ec7ea072e07eabeef6ee6e67e07ea9c47ea9de28e67ea9de18ea7e07ea9de59ee7e67e),([w0,w7,w2,w3,w1,w4,w25,w6],0xac8e58eae8e08eaf6ee6e77e47ea19ef7eaf6ee6e17e57ea77e47e17e57eacc97ea6b7ee6e27ea48e77e47e27eab7e17e57e27eacc59ea1de2f6ea4ae77e47e37ea4ae17e57e37ea88ec7ea1de2c97ea1de1ce6ea5deb8ea6de49eaaacc97ea278ef6e07ea78e77e47e07ea78e17e57ea68e18e07ea4ae68e07e37ea1de0ae),([w0,w14,w2,w3,w1,w4,w25,w6],0xac8e58ea69e08ea53d8e47ea19ef7eaf6ee6e17e57ead8e47e17e57eacc97eab7ef6ee6e27eaade48e27eab7e17e57e27eacc59ea5de2f6eab8e89ea5ae17e57ea88ec7ea5de2c97ea5de1c3aaade29eaadec7eaacc97ea278ef6e07eaa8e78e07ea78e17e57ea68e18e07ea68e5ae07e37ea5de68e07e),([w9,w0,w52,w3,w1,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea79ef7ea29ef6ee6e17ea29ed8e47ea9de97e27eab7ef6ee6e27ea9de48e27ea29eb7e17e27ea9de59ea16df6ee6ea12b8ea229e17e37ea88ec7ea9de97e07ea78ef6ee6e07eaa8e78e07ea28e78ea9de27e07ea70ae37ea9de72e87ea9de5aea9de587ea9de87ea7de39e87ea7587e37ea),([w0,w93,w2,w3,w1,w4,w5,w473],0xa0c1c8ea08e77e47ea98ef6ee6eaf7e17e57ea38ef6ee6ea77e47e17e57ea7c27eab7ef6ee6e27eaa9e77e47e27eab7e17e57e27ea7ca1def6e37ea89e77e47ea6de17e37ea88ec7eaa1de2ce6ea5de77e47ea6de17e57ea7c27eaa6c07eaf6ee6e67e07ea77e47e67e07ea17e67e57ea7ae18eacae67e07ea6c07e),([w0,w2,w3,w138,w1,w4,w5,w10],0xa0c4f6ee6ea08e77e47ea98ef6ee6ea2def7ea1def8ef6ee6ea29e77e47ea2de5c9abd2cc9eabde9c77eaa7c18eab7ef6ee6e18eaa9e77e47e18ea49eb7e18ea7cb7eaa59ee7ef6ee6ea09ee7e77e47ea2de09ee7ea2de259eaa9e88ea6c07eaf6ee6e67e07ea77e47e67e07eaeae67ea6c07ea68e18e07ea59ee7e67e07e),([w0,w2,w3,w1,w402,w41,w4,w6],0xa69e08ea0def7ea0de0c47ea5bec8ea39aef6e47eaa0def7ea0de9aeaa0de3f6ea0de97e27ea0de48e27ea0de48e27eab7ef6ee6e27ea0deb7e27ea8dee7eab8ed7e37ea8de87eaf6ee6e87e37ea0de28e87eac7e87e37ea8ee99ea3aea8e67ea0de67eadaef6ee6ea28e67ea1a7e67e27ea78e67e87e37e),([w0,w128,w2,w3,w1,w4,w5,w475],0xa0c1c8ea597e77e47ea98ef6ee6eaf7e17e57ea38ef6ee6ea77e47e17e57ea1de97e27eab7ef6ee6e27eaa9e77e47e27eab7e17e57e27ea9ca1def6e37ea89e77e47ea6de17e37ea88ec7eaa1de2ce6ea9c47ea6de17e57ea1dec7eaa6c07ea68ef6ee6ea78e77e47e07ea78e17e57ea68e18e07eacae68e07ea6c07e),([w0,w7,w2,w3,w1,w4,w77,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27ea6b7ee6e27ea48e77e47e27eab7e17e57e27ea1dee7ea2d7ef6e37ead7e77e47e37ead7e17e57e37ea88ec7eafce2c97eafce1ce6eafceb8ea7de49eaaafce97e07ea8e6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37eac3e10ae),([w0,w16,w14,w3,w1,w4,w5,w10],0xa287ea287ea8f6ea287ea8e6ea8ded8e17ea7de227ea8f6ea9dea9e27ea9deb7e27eaa82aeaae9e6bea9dec7eaa8e6ea6ceb8eaa88ec7ea8de3c9ca9de207ea8f6eaa8e67e07ea28e67ea18ea7e07ea8de09e07ea59ee7e67e),([w0,w16,w73,w3,w1,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea79ef7eabaef6ee6ea7ded8e17ea7de97e27eab7ef6ee6e27ea7de48e27ea7deb7e27ea7de09ea84c9ea2b8ed7eae9e87ea2c7e87ea9dee7eae7ef6ee6e37ea5b8e37eaa6c7e37ea9de59a9de99eaf6ee6e67e07eaa8e67e07ea28e67ea18ea7e07ea7de107eae7e67e37e)]
noncomputable def mtop_G8x26:=[([w0,w21,w3,w1,w43,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea0def7ea0def6ee6ea0ded8e47ea19ef7ea38ef6ee6ea0de47e57eaa0de97e27eab7ef6ee6e27ea48e77e47e27ea4defceb7e27ea0de57e27ea6dee7eaf6ee6e87e37ea89e77e47eaa6de87eac7e87e37ea6de99eaf6ee6e67e07ea77e47e67e07ea1de767e07eaeae67ea18ea7e07ea67e87e07e37e),([w0,w2,w3,w1,w43,w4,w5,w10],0xa58ef6ee6ea08e77e47ea98ef6ee6ea1de5cf7ea1de2cf6ee6ea8ded8e47ea6de97e57ea38ef6ee6ea8de47e57eaa7dec7e97eab7ef6ee6e27eaa9e77e47e27ea2de7cb7e27ea3deb7e57e27eaa59ee7ef6ee6ea6bee7e77e47ea6de6c2a6de6bea88ec7ea80e97e67eaf6ee6e67e07ea77e47e67e07eab0e267e07eaeae67ea18ea7e07ea59ee7e67e07e),([w0,w2,w3,w104,w1,w4,w5,w10],0xa0c4f6ee6ea5a8e97e77ea98ef6ee6eabdef7ea5def8ef6ee6ea29ea8e77ea2def7eabd2c2aea9c77eaa5eec7e97eab7ef6ee6e27eaa8ea9e77e27ea49eb7e27eabde7cb7eaa59ee7ef6ee6eaa8e09ee7e77eabde09ee7ea2de59ee7ea88ec7ea6c07eaf6ee6e67e07eaa8e67e07eaeae67ea6c07ea68e18e07ea59ee7e67e07e),([w0,w2,w3,w199,w1,w4,w5,w10],0xa497ef6ee6ea597e77e47ea98ef6ee6ea3c57ea3c38ea3c29ea3c5ca3c2ca3c9caa7c27eab7ef6ee6e27eaa9e77e47e27ea3c49ea3c7caa59ee7ef6ee6ea09ee7e77e47ea3c57ea3c2a88ec7ea6de107eaf6ee6e67e07ea77e47e67e07ea3c57ea3c6ca18ea7e07ea59ee7e67e07e),([w0,w2,w3,w1,w43,w4,w5,w37],0xac8e58ea08e77e47ea98ef6ee6ea5c2f7ea1de2cf6ee6eaeeed8e47eaeaef7ea38ef6ee6eaeee47e57eaa7dea9e97e27eab7ef6ee6e27eaa9e77e47e27eaceeb7e27ea3deb7e57e27ea80eae7ef6ee6e37ea89e77e47ea6de6c2a6de6bea88ec7ea80ea99ef6ee6e07ea99e77e47e07ea6c299e07eaeae99ea1be18e07eae7e99e07e37e),([w0,w2,w3,w1,w202,w4,w5,w6],0xa1e6eae8e08ea1e6eabde5c8ca1e6ea53d8e77ea119ea1e6e57ea129ea157eabde97e27ea1e6ead8e48e77e27ea7de6b7e27ea149eabde59ea1f6ead8e89e77ea1a157ea88ec7ea107ea1e6e07ea178ea107ea157e07ea13aea107e),([w8,w68,w2,w3,w1,w4,w5,w6],0xac8e58ea69e08ea1f6ee6e47ea79ef7eaf8ef6ee6e17ea1f8e47e17ea0de97e27ea1f6ee6e27ea00de27ea1f8e17e27ea3dee7eaf6ee6e87e37eab8ed7e37eaf8e17e87eac7e87e37ea1bef7ea0c1f6ee6ea7a8e68ea728ea7ea618ea7ea0dea7e87ea3de99ea1f6ee6e67ea5a8e67ea28e67eaa78e67e87e37ea65a7e67e),([w0,w21,w3,w1,w26,w4,w5,w6],0xa1e6eae8e08ea1e6ea70eadf7ea1f6ea0ded8e47ea119ea1e6e57ea1e9eaa0de97e27ea1e6ea48e77e47e27ea4defceb7e27ea1e9ea6dee7ea1f6ea89e77e47eaa157eac7e87e37ea107ea167e07ea167ea107ea157e07ea1a7ea107e),([w0,w2,w3,w1,w207,w4,w5,w6],0xa4e6eae8e08ea4e6ea5c8cf7ea4f6ea53d8e47ea419ea4e6e57ea429eaa0de97e27ea4e6ea48e77e47e27ea4de6b7e27ea449ea6dee7ea4f6ea89e77e47ea4a457eac7e87e37ea107ea1467ea167ea107ea457ea1a7ea107e),([w32,w2,w3,w1,w204,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea0de297ea0de8e6ea00de47ea19ef7ea38ef6ee6ea28e77e47e57eaa0de97e27ead9ef6ee6ea39e77e47e27ea00de6a28e39e57e27ea6de59eaf6ee6e87e37ea89e77e47ea00de1de2a28e87e57eac7e87e37ea6de99eadaef6ee6ea3ae77e47e67eaa28e67ea39ea7e67e27ea78e67e87e37e),([w13,w0,w2,w3,w1,w4,w57],0xa2ce6ea2cf6eaedebde77e47e17e57ea2ce6ea3dea9e77e47e27eabde3deb7e17e57e27ea2cf6ea5de09e77e47e37ea6de809e17e37ea1de88ec7ea5c2ca05de77e47e07ea06de17e57e07ea01de18e07ea841ee7eaa05de58e77e47ea6de5be17e57ea01de58ea9e27ea41ea),([w0,w2,w3,w1,w426,w50,w4,w6],0xae8e08ea4def7eafce3d77e47ea5bec8ea39aef6e47eaa79ef7ea4be77e47eaa3baef6ea4de97e27ea48e77e47e27eafce4d48e27ea8aef6ee6ea4be48e27ea2dee7ead7e77e47e37ea4de887eaf6ee6e87e37eae9e87eac7e87e37ea4de99ea77e47e67e07ea4de67eaf6ee6e67e07ea28e67ea18ea7e07ea67e87e07e37e),([w0,w2,w3,w1,w417,w4,w5,w6],0xa4e6eae8e08ea4e6ea5c8cf7ea4f6ea5377e47ea4bbea4f6ee6ea429eaa4de97e27ea4e6ea48e77e47e27ea26b7e27ea449ea2dee7ea4f6ead7e77e47e37ea4a438eac7e87e37ea107ea1467ea167ea107ea167ea1a7ea107e),([w0,w2,w3,w1,w418,w4,w5,w6],0xa4e6ea69e08ea4e6ea5c8cf7ea4f6ea53d8e47ea4bbea4f6ee6ea429eaa0de97e27ea4e6ea48e98e47e27ea4de6b7e27ea449ea8dee7ea4f6ea89e98e47ea4a438eac7e87e37ea107ea1467ea167ea107ea167ea1a7ea107e)]
noncomputable def mtop_G8x27:=[([w0,w2,w3,w59,w1,w26,w5,w6],0xa1e6ea0def7ea1f6ea119ea1e6e57eaae8e08ea1e6eafce23d8ea1e9ea0de97e18ea1e6ea4de6b7e18ea149ea48e77e47e18eaceee7ea1f6eaa1a23be47e37ea39e87e37ea107ea167e07ea107ea157e07ea167ea1a7ea107e),([w0,w2,w3,w1,w4,w47,w28,w6],0xac8ef7ea30e2c08ea02de5ae8e08ea5398eaa79ef7ea38ef6ee6e17ea2de917eab8e38e77e17ea2de97e27eaf6ee6e18ea2de48e27eab8e48e77e27ea38eb7e17e27ea2de09ea24aef6eaab8e89ea89e38ed7e17eaf9ec7ea2de97e07eaf6ee6e67e07ea3ee0c78e07eab8e77e67e07ea38e17e67ea68e18e07ea89ed7e67e07e),([w0,w2,w3,w45,w1,w31,w5,w6],0xac8e58eafce297eafced5ee6ea19ef7ea38ef6ee6eaae8e08ea0c4f6ee6eafce73a928e47e57eafcec7e97ead9ef6ee6ea0fce6a28e48ec7e57ea48ec7e77e47ea8dee7eaf6ee6e87e37ea01defce2a28e87e57eaf9e77e47e37eac7e87e37eafce99eadaef6ee6eaa28e67ea73ae47e67ea48ec7ea7e67ea78e67e87e37e),([w0,w2,w22,w1,w4,w5,w10],0xa0d0ca0d97ea8de98ef6ee6ea0d1a2de38ef6ee6ea8de28e77e47e57ea00d27ea2de2cf6ee6e27ea3dea9e77e47e27ea2de28eb7e57e27eaa2de59ee7ef6ee6ea3de09ee7e77e47ea2de28e09ee7e57ea2de288e27ea00d6ca6c67ea6c67ea6c67ea6ca7ea6c78e),([w70,w12,w2,w3,w1,w4,w5,w6],0xac8e58ea69e08ea1f6ee6e47ea79ef7eaf8ef6ee6e17ea1f8e47e17ea0de97e27ea1f6ee6e27ea0deb9e27eaf8eb9e17ea3dee7eaf6ee6e87e37eab8ed7e37eaf8e17e87eac7e87e37eacbe08ea68ef6ee6eaa3ae28ea668e18ea0de68e37ea3de99ea0c1f6ee6ea53a8ea28e67ea718e67ea78e67e87e37ea65368e),([w0,w173,w29,w3,w1,w4,w5,w6],0xafce58eae8e08eafcef6e47ea19ef7ea5ee38ea77e47e17e57eafce97e27eafcef6e27ea48e77e47e27eab7e17e57e27ea1dee7ea1def6e37ead7e77e47e37ead7e17e57e37ea39e88eafce82cafce0c1ca0fce47ea4de49eaaafce97e07eafce68ea78e77e47e07ea78e17e57ea68e18e07ea68ed7e07e37eafce707e),([w0,w318,w29,w3,w1,w4,w5,w6],0xa5de58ea69e08ea5def6e47ea19ef7eaade38ead8e47e17e57eaade97e27ea5def6e27eaade48e27eab7e17e57e27ea5dee7ea5de87e37ea5de89ea17e87e57ea39e87e37ea5de82ca5de0c1caaade29ea05defce27eaa5de97e07ea5de68eaa8e78e07ea78e17e57ea68e18e07ea68e87e07e37ea5de707e),([w0,w7,w2,w3,w39,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea48e77e47e27ea6b7e57e27ea1dee7ead7ef6ee6e37ead7e77e47e37ea2d7e17e37ea88ec7ea0fce97eafcec9eafceb8ea4defce49eaaafce99eaf6ee6e67e07ea77e47e67e07ea17e67e57e07ea18ea7e07ead7e67e07e37eafce67e07e)]
noncomputable def mtop_G8x28:=[([w0,w2,w3,w1,w30,w26,w5,w6],0xa1e6ea01ecdf7ea1f6eae8e08ea1e6eafce23d8ea119ea1e6e57eaa0de947ea0de97e27ea1e6ea4defceb7e27ea48e77e47e27ea149ea6dee7ea1f6eaa289e47ea1ac7e87e37ea167ea1f6e67ea178ea167ea167ea1a7ea178e),([w0,w7,w2,w38,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6eaa8e77e17e57eafce297eab7ef6ee6e27ea6a8e77e27eab7e17e57e27ea5dee7ead7ef6ee6e37eaa8ed7e77e37ead7e17e57e37ea2f9e27eafceb1e97ea0c1c9eafce577ea4de49eafce527eaafce97e07eaf6ee6ea7e07eaa8ea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37eafce707e),([w8,w0,w2,w185,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea29e77e47ea7bef7ea0c1c9eadde77e27ea649e27eafdee7eaf6ee6e87e37ead7e77e47e37eae9e87ea1687e37ea4de97ea7ea68ef6ee6ea68e77e47ea7eaf8e68ea7e57ea77ae27eafde87e37ea4de297ea48eb7ef6ee6eaa8e48eb7ea4deb9ea72b7e27ea2b7e87e37ea),([w0,w2,w3,w355,w1,w4,w5],0xa5de98ef6ee6ea6de38ef6ee6eaedebde77e47e17e57ea1de1c4cc9ea5de5377e47ea6def7e17e57ea7c27ea7ca9ea7cb7ea7c27ea1dee7ef6ee6e37ea5de09e77e47e37ea6de09e17e57e37ea7ca7c27ea6c67ea6c67ea6c07ea6c07ea7c27ea6c07e),([w0,w2,w3,w1,w43,w4,w25,w6],0xac8e58eae8e08eaf6ee6e77e47eacc2cf7ea1de1cf6ee6eaade1ded8e47ea19ef7ea6def6e57ea1fe47e57eaabde97e27eab7ef6ee6e27ea48e77e47e27eaefe1deb7e27ea3deb7e57e27ea6de59ea6def6e37ea89e77e47ea6de31e4a6de5aea88ec7ea6de97e07ea78ef6ee6e07ea78e77e47e07ea4cc78eadbe78ea9ee18e07ea0ae5ae37e),([w8,w170,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57ea1de97e27ea8aef6ee6ea0ee77e27eafde57e27ea1de59ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7ea1be08ea0c1f6ee6ea768e77e47ea117ea7e57ea618ea7ea7d7ea7e37ea1de297eadaef6ee6ea5a8e78ea28e78eaa2f9e78ea6578ea7e),([w8,w91,w2,w3,w1,w4,w5,w6],0xa0c1ae8e08ea0c1a119ea0ce6ea117ea1de97e27ea0c1adde77e27ea117ea1de59ea0c1a4ae77e47e37ea157ea88ec7ea1a7ea168ea1a7ea117e57ea1a7ea0ca1de22ca0c1adcea8ea128eaa278e5ae37ea1a7e),([w0,w172,w2,w38,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6eaa8e77e17e57eafce97e27eab7ef6ee6e27eaa8e48e77e27eab7e17e57e27ea5dee7ead7ef6ee6e37eaa8ed7e77e37ead7e17e57e37eaf9ec7eafceb1e97eafce0c1afce577ea4dee9eaaafce97e07eaf6ee6ea7e07eaa8ea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37eafce707e),([w0,w2,w3,w1,w4,w459,w5,w6],0xa4e6ea5c8c5bea0de1c4ca69e08ea4e6ea4a479ea4e6e17ea429ea417ea0de97e27ea4e6eafce6c7ea0de48e27ea417ea8de59ea8de487ea4c587e37eab8e4ae37ea429eac7e87e37ea107ea1467ea167ea167ea167ea1a7ea107e),([w13,w0,w2,w3,w357,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea77e47e17e57ea82cf6ee6ea03de47eabde1def8e57ead9ef6ee6ea1ae77e47eab9e17e57eaae7ef6ee6e37ea09e77e47e37ea09e17e57e37ea6c2e7e37eaa9e88ea1dee6e07ea3de47e07ea9de57e07ea42ea1de8bea0aee7e37ea1de58ea08e77e47eaf7e17e57eaa1de8bea1dee7e37ea),([w0,w2,w19,w3,w1,w436,w4,w5],0xa98ef6ee6ea82cf6ee6ea7de77e47ea49e79ef6ee6ea49e79e77e47eaab7ef6ee6e27ea7de77e27ea7c5cb7e27ea49eb7e27ea5bec9ea7de69eaa79ef7eaad7ef6ee6e37ead7e77e47e37ea7c2d7e37ea49e79ed7e37ea88ec7ea20eaf6ee6e67e07ea77e47e67e07ea5ee67e07eafce79e67ea18ea7e07ea5ee67e07ead7e67e07e37e),([w0,w2,w19,w3,w1,w4,w216,w5],0xa82cf6ee6eaecef6ee6eaa38ef6ee6ea7de17e57ea7de17e57eab7ef6ee6e27ea91ea0fce27eab7e17e57e27eafcec9eaa69e08ea7de79eaad7ef6ee6e37ea7c2d7e37eab8ed7e37ead7e17e57e37ea88ec7eacde88eaf6ee6e67e07eafcea7e07eafce67e07ea17e67e57ea18ea7e07eafce67e07ead7e67e07e37e),([w8,w0,w2,w19,w3,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea77e47e17e57ea8aef6ee6eafce77e27ea5ee57e27ea0c1c9ea69e08ea79ef7eaad7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7ea7ca68ef6ee6ea68e77e47ea7ea68e17ea7e57ea7ae18eadc77aea1dea7e37eafce2ce6eafcea8ea2de28eaadcafce237ea),([w0,w2,w3,w103,w1,w4,w28,w6],0xa4e6eae8e08ea4e6ea979ea49e6ea917ea4de30e2ca0c61ce6ea0de77e47ea917ea4de97e18ea6e6e18eab9e77e47e18ea917eaa2dee7ea4f6ead7e77e47e37ea9f8ea2de87e37ea2de87e37ea107ea1467ea167ea167ea168ea168ea107e),([w0,w124,w2,w22,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea28e77e47e57eafce97e27eab7ef6ee6e27ea48e77e47e27ea28eb7e57e27ea2dee7ead7ef6ee6e37ead7e77e47e37ea28ed7e57e37ea88ec7eafce0d97ea0c1c9eafceb8ea04defce1aaafce99ea68ef6ee6ea68e77e47e67eaf8e67e57ea18ea7e67ea78ed7e67e37eafce7a7e),([w12,w0,w2,w19,w3,w1,w4,w5],0xa0bef6ee6ea38ef6ee6ea7de17e57eab7ef6ee6e27ea0fce27eab7e17e57e27ea0c1c9ea5369ea79ef7eaad7ef6ee6e37eab8ed7e37ead7e17e57e37ea88ec7eaed88e97ea6aef6ee6eafaea8ea17e67e57ea18ea7e67eafce7a7ea78ed7e67e37ea74e2cf6ee6eaa7de28eafce18eafce08ea7de237ea),([w290,w32,w2,w3,w1,w4,w5,w6],0xac8e58ea69e08ea0bef6ee6ea19ef7ea38ef6ee6ea0de17e57ea0de97e27ead9ef6ee6ea0de39e27ea39e17e57e27ea5de59eaf6ee6e87e37eab8e89ea17e87e57eac7e87e37ea5de99ea6aef6ee6eafaea8ea17e67e57ea39ea7e67e27ea78e67e87e37ea0de08ea0de8f6eaa0de28ea0de627ea0de237ea),([w91,w0,w2,w3,w1,w4,w27,w5,w6],0xa58eabc2a0c1ca08ead8e47eaaf7eae6e57ea417ea17e57ea97e27eab7e27eaa1aea57e27ea59ea5aea237ea4ae37ea17e37eac7eacde97eadaea00caa8ea17e57ea18ea5ae37ea58eaadea7de5a53a17e57ea627ea5ae37ea),([w58,w0,w2,w19,w3,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea77e47e17e57eab7ef6ee6e27eafce77e27eab7e17e57e27eafcec9eafce69ea5ee79eaad7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eafceec37eaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07eafce0aead7ea7e07e37eafce82ca0fce47ea02defce57eaaafce237ea)]
noncomputable def mtop_G8x29:=[([w9,w0,w2,w3,w81,w1,w5,w6],0xac8e58ea19ef7ea38ef6ee6eae8e08ea98ef6ee6ea77e47e17e57ea1deaae97ead9ef6ee6eab9e17e57ea3de77e47ea1de59eafcef6ee6e37ea1ee17e57e37ea3de237ea39e88ea1de97e07ea78ef6ee6e07ea78e17e57ea78e77e47e07ea01de07ea0aecaea01de97ea01dee6ea0de17e57eaaee77e47eafce639eaa),([w0,w2,w11,w3,w1,w4,w28,w6],0xac8ef7eae8e08ea5398ea79ef7ea38ef6ee6e17ea0de77e17ea0deaae97ea6b9ee6ea0de1aeab9e38e17ea30e2c08ea4de3f6eaa4de938e17eaa3dee7eaf6ee6e87ea0de77e37ea38e17e87ea39e87e37ea2def9ea3de99eaf6ee6e67e07ea0de77e67ea38e17e67ea3de68e07ea4de67e07ea67e87e07e37e),([w20,w13,w0,w2,w3,w1,w4,w5],0xa98ef6ee6eaf8ef6ee6e17eaf8e77e47e17eab7ef6ee6e27eaa9e77e47e27eaf8eb7e17e27eae7ef6ee6e37ea09e77e47e37eaf8e09e17e37ea88ec7ea2def6ee6e07ea3de47e07ea6ca3de27e07ea0aee7e37ea6de0c4a08e77e47eaeaef7ea5eea9e97e27ea6caa6de2ce6ea3dea8eaa3de18ea51e2e7e37eaa51e5cf7e),([w0,w7,w21,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1dee7ead7ef6ee6e37ead7e77e47e37ea217e57e37ea6c7e37eafcead97ea0c1c9eafceb8ea4dee9eaafce737eafce99eaf6ee6e67e07ea77e47e67e07ea17e67e57ea18ea7e07ea2d7e67e07eafce707e),([w0,w172,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1dee7ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eafce5c8cafce1c4cafce53a4dee9eaaafce97e07eaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37ea7ac0ae),([w0,w71,w2,w3,w1,w4,w5,w61],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57ea10eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea10ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eaafce82caa2dee9eaaafce67e07eaf6ee6e67e07ea77e47e67e07ea17e67e57ea18ea7e07ead7e67e07e37eafce0ae),([w0,w307,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1dee7eaf6ee6e87e37ead7e77e47e37ea17e87e57eac7e87e37eafce5c8ca1c4cc9ea53b8ea39e9eaaafce99eaf6ee6e67e07ea77e47e67e07ea17e67e57ea18ea7e07ea67e87e07e37eafce707e),([w0,w2,w3,w1,w4,w453,w5,w6],0xac8e58ea5c8c58ea1c4cc9ea69e08ea2aed8e47ea1c5b8ea19ef7ea7dee6e57ea0de49ead8e47e17e57ea7de97e27eac9eb7e27ea61cc7ea7de48e27eab7e17e57e27ea5dee7ea5dee7e37ea4c588eab8e4ae37ea5ae17e57ea88ec7ea5de99ea5de67e07ea7de7a7eaa8e67e07ea17e67e57ea18ea7e07eae7e67e07e37e),([w291,w13,w0,w2,w3,w1,w4,w5],0xa98ef6ee6eaf8ef6ee6e17eaf8e77e47e17eab7ef6ee6e27eaa9e77e47e27eaf8eb7e17e27eae7ef6ee6e37ea09e77e47e37eaf8e09e17e37ea88ec7ea2def6ee6e07ea3de47e07ea6de28ea3de27e07ea0aee7e37ea6de4e6ea08e77e47eaeaef7ea3eea9e97e27ea3c1e7e37eaa6de82ca03de47eaa3deb9ea51eaa),([w0,w52,w2,w3,w1,w4,w5,w10],0xa58ef6ee6ea569e97ead8ef6ee6e47ea79ef7ea29ef6ee6e17ea29ed8e47ea9de97e27eab7ef6ee6e27ea9dea9e27ea29eb7e17e27eaa8def6ee6ea9c47ea8de29e17ea9dec7eaa82cf6ee6ea9c47ea11e229e17ea1de7cc7eaa9de67e07eaf6ee6e67e07eaa8e67e07ea28e67ea18ea7e07ea9de67e07ea3de6c67e),([w0,w72,w2,w3,w1,w4,w5,w474],0xa58ef6ee6eae8e08ea98ef6ee6ea79ef7ea49ef6ee6e17ea49e77e47e17ea7c27eab7ef6ee6e27ea48e77e47e27ea49eb7e27ea7ca4aef6ee6ea3de77e47ea49e3be17eaf9ec7eaa2de2cf6ea3deb8ea2debc49ea7c27eaa6de67e07eaf6ee6e67e07ea77e47e67e07ea28e67ea18ea7e07ea6de67e07ea6de67e07e),([w0,w73,w2,w3,w1,w4,w5,w476],0xac8e58ea569e97ead8ef6ee6e47ea19ef7ea38ef6ee6ead8e47e17e57ea7c27eab7ef6ee6e27ea7c48eab7e17e57e27ea9cae7ef6ee6e37eab8e89ea7de17e37ea88ec7eaa7de2ce6ea9c47ea7de49ea7c27eaa5de67e07eaf6ee6e67e07eaa8e67e07ea17e67e57ea18ea7e07eae7e67e07e37ea6de7de67e07e)]
noncomputable def mtop_G8x30:=[([w32,w12,w2,w3,w1,w4,w5,w6],0xac8e58ea69e08ea0bef6ee6ea19ef7ea38ef6ee6ea0de17e57ea0de97e27ead9ef6ee6ea0de39e27ea39e17e57e27ea5de59eaf6ee6e87e37eab8e89ea17e87e57eac7e87e37ea0de08ea0def6ee6eaa0de28ea1de618ea0de237ea5de99ea0c1f6ee6ea53a8ea17e67e57ea739e67e27ea767e87e37ea0de63),([w0,w7,w2,w3,w1,w56,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea648e77e27eab7e17e57e27ea1dee7ead7ef6ee6e37ea2d7e47e37ead7e17e57e37ea88ec7ea0fce97eafcec9eafce547ea7de49eaaafce97e07eaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37eafce0ae),([w0,w71,w2,w3,w1,w4,w5,w10],0xa58ef6ee6ea08e77e47ea98ef6ee6eaf7e17e57ea38ef6ee6ea77e47e17e57ea10ec7e97eab7ef6ee6e27eaa9e77e47e27eab7e17e57e27eaa59ee7ef6ee6ea09ee7e77e47ea09ee7e17e57ea88ec7eaa1de82caa2dee9eaaa1de67e07eaf6ee6e67e07ea77e47e67e07ea17e67e57ea18ea7e07ea59ee7e67e07ea1de0ae),([w0,w308,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1dee7eaf6ee6e87e37ead7e77e47e37ea17e87e57eac7e87e37eafce5c8ca1c4cc9ea53b8ea4c949eaaafce99eaf6ee6e67e07ea77e47e67e07ea17e67e57ea18ea7e07ea67e87e07e37eafce707e),([w0,w309,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1dee7eaf6ee6e87e37ead7e77e47e37ea17e87e57eac7e87e37eafce5c8cafce1c4cafce4c3a4de49eaaafce99eaf6ee6e67e07ea77e47e67e07ea17e67e57ea18ea7e07ea67e87e07e37eafce707e),([w0,w72,w2,w3,w1,w4,w5,w10],0xa58ef6ee6ea08e77e47ea98ef6ee6ea79ef7ea49ef6ee6e17ea49e77e47e17ea7c27eab7ef6ee6e27eaa9e77e47e27ea49eb7e27eaaebef6ee6ea3de77e47ea49e6be17ea7c27eaa82cf6ee6ea1de9cb8ea20e249e17ea7c27eaa6de67e07eaf6ee6e67e07ea77e47e67e07ea28e67ea18ea7e07ea6de67e07ea6de67e07e),([w0,w73,w2,w3,w1,w4,w5,w10],0xa58ef6ee6ea569e97ead8ef6ee6e47eaf7e17e57ea38ef6ee6ead8e47e17e57ea7c27eab7ef6ee6e27ea7ca9eab7e17e57e27eaa59ee7ef6ee6ea6ceb8ea9de17e57ea88ec7eaa82cc9ea9c47ea9de49ea7c27eaa5de67e07eaf6ee6e67e07eaa8e67e07ea17e67e57ea18ea7e07ea59ee7e67e07ea5de67e07e),([w0,w2,w19,w3,w1,w4,w15,w5],0xa7de82ca9aef6ee6e47eaa29ef6ee6e17eaa9ae29eab7ef6ee6e27ea07de27ea07de27ea29eb7e17e27ea4c9e97ea7de597ea5369ea79ef7eaad7ef6ee6e37ea09de7de2ab8ed7e37ea29ed7e17e37ea88ec7eae0e88e97eaf6ee6e67e07ea3defce67eaa8e67e07ea28e67ea18ea7e07eaede107ead7e67e07e37e),([w0,w317,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea79ef7eabaef6ee6ea4be77e47ea4de97e27eab7ef6ee6e27ea48e77e47e27ea4beb7e27ea2de09ea5aef6ee6ead7e77e47e87eae9e87ead7ec7e87ea4de5c8ca1c4cf6ee6ea53b8ea39e9eafce6c7eaa4de99eaf6ee6e67e07ea77e47e67e07ea28e67ea18ea7e07ea4de87e07ea4de707e),([w0,w52,w2,w3,w1,w4,w5,w477],0xa58ef6ee6ea569e97ead8ef6ee6e47ea79ef7ea29ef6ee6e17ea29ed8e47ea8de97e27eab7ef6ee6e27ea9de48e27ea29eb7e17e27ea9ca5aef6ee6eaabeb8ea29e17e87ea9de87e27eaa6de2cf6ee6ea9c47ea0debc29e17ea0dec7eaa9de67eaf6ee6e67e07eaa8e67e07ea28e67ea18ea7e07ea9de87e07ea6de0de67e)]
noncomputable def mtop_G8x31:=[([w0,w2,w3,w1,w39,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6eaacf7ea4def6ee6ea0de77e47eaacf7ea4def6ee6ea0de77e47eaaac97eab7ef6ee6e27ea48e77e47e27ea4de9b7ea4deb7e27ea2dee7eaf6ee6e87e37ead7e77e47e37ea2de9d7ea2de87eac7e87e37eaac97eaf6ee6e67e07ea77e47e67e07ea4de907ea4de67ea18ea7e07ea67e87e07e37e),([w0,w2,w3,w1,w49,w4,w5,w6],0xac8e58ea369ea3d8ea5c8cf7ea1c4cf6ee6ea347eaf0ef7ea0def6ee6ea347eaaf0e97eab7ef6ee6e27ea347ea4de6b7e27ea0deb7e27ea8dee7eaf6ee6e87e37ea3b8ea8de87eadee0de87eac7e87e37eaf0e97eaf6ee6e67e07ea3a8ea0de707ea0de67ea18ea7e07ea67e87e07e37e),([w0,w2,w3,w59,w1,w5,w10],0xa1de0c1f6ee6eaceef7e17e57eacee38ef6ee6eacde5c08e47eacde2cf6ee6e47ea7ee77e47e17e57ea7c18ea7c18ea7cb7ea7ca9eaa1de59ee7ef6ee6eacee09ee7e17e57eacde209ee7e47ea7c18ea6c07ea6c67ea6c07ea6c67ea7c18ea6c07e),([w20,w0,w2,w3,w45,w1,w5,w6],0xac8e58ea79ef7eaf8ef6ee6e17eae8e08ea0c4f6ee6ea9f8e47e17ea2dec7e97ead9ef6ee6eaf8e48ec7e17ea48ec7e77e47ea2dee7eaf6ee6e87e37eaf8e17e87eaf9e77e47e37eac7e87e37ea2de97e07eaf6ee6e67e07ea28e67ea747e67e07ea68e48ec7e07ea67e87e07e37ea2def7ea02dee6eaa0dea8eafce6b9ea2de237ea),([w0,w2,w95,w3,w1,w4,w5,w61],0xa0c1c8eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27eafce5c2a82cf6ee6eafce77e47ea2defce17e57ea7c218ea6ce7e97ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7ea7c2d7e37eafce0aea0aef6ee6e67ea0ae77e47e67ea17e67e57ea7ae18eaa0aed7e37e),([w0,w2,w98,w3,w1,w4,w5,w110],0xa0c1c8ea3e8ea3d8ea19ef7ea38ef6ee6ea347eafcec7eab7ef6ee6e27ea347eab7e17e57e27ea6de5c2a82cf6ee6ea3e8ea0de17e57eadde0de18ea6ce7e97eaf6ee6e87e37ea3e8ea17e87e57eac7e87e37ea29c87e37ea6de0aea68ef6ee6ea3e8ea3ae17e57ea0ae68e18eaa0ae87e37e),([w13,w0,w2,w18,w3,w1,w4,w5],0xa98ef6ee6ea38ef6ee6ea29e77e47eaa9eb7ef6ee6eaa9eb7e77e47ea49eb9ea82cc9eabde5de77e47eaaae7ef6ee6e37ea09e77e47e37eabde09e37eaa9e88ea1de288ea2def6ee6e07ea7ee77e47e07eabde57e07ea0bdefde07eabde6c07ea0aee7e37eabde4e6ea08e77e47eaf8ef7e57ea5ee6a9eb7eabdef7ea3c1e7e37ea),([w13,w0,w16,w2,w3,w1,w4,w5],0xa8f6ea8e6eabde77e17ea8f6eaa9e77e47e27eabdeb7e17ea82f6ea9de247ea2a209ea8e6eaedeb8eaa3dec7eaa8f6ea8de77e47e07ea6de28eafde18e07ea93e2a6de6c07ea6de84a08e77e47ea6def7eafdea9e97e27ea93ea6de6c9a)]
noncomputable def mtop_D8:=(BN (BN (BN (BN (BN (BL mtop_G8x0) (BN (BL mtop_G8x1) (BL mtop_G8x2))) (BN (BL mtop_G8x3) (BL mtop_G8x4))) (BN (BN (BL mtop_G8x5) (BL mtop_G8x6)) (BL mtop_G8x7))) (BN (BN (BL mtop_G8x8) (BL mtop_G8x9)) (BN (BN (BN (BL mtop_G8x10) (BL mtop_G8x11)) (BL mtop_G8x12)) (BN (BN (BL mtop_G8x13) (BL mtop_G8x14)) (BL mtop_G8x15))))) (BN (BN (BN (BL mtop_G8x16) (BN (BL mtop_G8x17) (BN (BL mtop_G8x18) (BL mtop_G8x19)))) (BN (BN (BL mtop_G8x20) (BN (BL mtop_G8x21) (BL mtop_G8x22))) (BL mtop_G8x23))) (BN (BN (BN (BL mtop_G8x24) (BL mtop_G8x25)) (BN (BL mtop_G8x26) (BL mtop_G8x27))) (BN (BL mtop_G8x28) (BN (BN (BL mtop_G8x29) (BL mtop_G8x30)) (BL mtop_G8x31))))))
set_option maxHeartbeats 0 in theorem mtop_C8x0 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x1 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x2 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x3 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x4 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x4 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x5 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x5 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x6 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x6 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x7 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x7 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x8 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x8 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x9 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x9 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x10 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x10 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x11 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x11 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x12 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x12 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x13 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x13 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x14 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x14 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x15 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x15 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x16 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x16 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x17 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x17 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x18 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x18 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x19 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x19 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x20 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x20 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x21 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x21 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x22 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x22 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x23 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x23 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x24 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x24 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x25 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x25 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x26 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x26 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x27 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x27 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x28 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x28 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x29 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x29 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x30 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x30 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x31 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x31 = true := rfl
theorem mtop_I8 : LevelNT false mtop_T 8 mtop_D8 := (LN (LN (LN (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x0) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x1) (LL mtop_B mtop_W mtop_I7 mtop_C8x2))) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x3) (LL mtop_B mtop_W mtop_I7 mtop_C8x4))) (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x5) (LL mtop_B mtop_W mtop_I7 mtop_C8x6)) (LL mtop_B mtop_W mtop_I7 mtop_C8x7))) (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x8) (LL mtop_B mtop_W mtop_I7 mtop_C8x9)) (LN (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x10) (LL mtop_B mtop_W mtop_I7 mtop_C8x11)) (LL mtop_B mtop_W mtop_I7 mtop_C8x12)) (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x13) (LL mtop_B mtop_W mtop_I7 mtop_C8x14)) (LL mtop_B mtop_W mtop_I7 mtop_C8x15))))) (LN (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x16) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x17) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x18) (LL mtop_B mtop_W mtop_I7 mtop_C8x19)))) (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x20) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x21) (LL mtop_B mtop_W mtop_I7 mtop_C8x22))) (LL mtop_B mtop_W mtop_I7 mtop_C8x23))) (LN (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x24) (LL mtop_B mtop_W mtop_I7 mtop_C8x25)) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x26) (LL mtop_B mtop_W mtop_I7 mtop_C8x27))) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x28) (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x29) (LL mtop_B mtop_W mtop_I7 mtop_C8x30)) (LL mtop_B mtop_W mtop_I7 mtop_C8x31))))))
noncomputable def mtop_G9x0:=[([w0,w2,w80,w3,w1,w4,w5,w6],0xa258ea208eafce1f6ee6e47ea2f7ea138ef6ee6eaede147e17e57ea297eafce1f6ee6e27ea0fce77e47e27ea4de117e57e27ea297eafce1c4cf6ee6eafce53a8ea04de928eaa2e7ea287ea237ea287ea237ea237ea72a767ea767ea767ea7a7ea7a7ea237e),([w0,w2,w131,w3,w1,w4,w5,w6],0xa258ea208ea13f6ea2f7ea138ef6ee6ea347ea297eafce1f6ee6e27ea347ea0de117e57e27ea5c3a1c3aa0328ea63a2e7ea287ea23a287ea237ea23a72a767ea73a767ea7a7ea73a237e),([w8,w0,w2,w18,w3,w1,w4,w5,w6],0xa1e6eae8e08ea1e6ea119ea1e6e57ea129ea82e6a1e6ea4ee677ea6adc1a1c9eafce147eaaafdee7ea1f6ead7e77e47e37ea157ea5ee637eafde87ea1a7ea1f6ea7ea1a7ea168e57ea6a17a7eafde137ea82e97ea1e6ea4eea8ea04de9aa17a7de2de87e37ea),([w20,w0,w2,w11,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea79ef7eaf8ef6ee6e17ea0de77e17ea0deaae97ead9ef6ee6ea0de1aeaf8eb9e17ea60edd08ea0c4f6ee6eaa4de9f8e17eaa3dee7eaf6ee6e87e37ea0de77e37eaf8e17e87ea39e87e37ea2def9ea3de99eaf6ee6e67e07ea0de77e67ea28e67ea3de68e07ea4de67e07ea67e87e07e37ea00e1df7ea00dee6ea0de53aafce6b9ea00de3acde0de87ea),([w12,w0,w2,w18,w3,w1,w4,w5,w6],0xa1e6ea69e08ea1e6ea119ea1e6e57ea129ea0deb7e97ea1e6ea0de48e47ea49eb9ea8d1a1c9ea15aaa7eee7ea1f6eab8ed7e37ea157ea39e87e37ea0de87ea167ea1f6e67ea1a167ea1a7ea167ea178ea82ec0e08ea1e6eaa00de9a4de648eb7ea0fce1a0de2ded7e37ea),([w0,w7,w2,w3,w1,w4,w15,w5,w6],0xac8e58ea5d2f7ea7de8e6ea69e08ea9aef6ee6e47eaa79ef7ea29ef6ee6e17eaa9ae29ea7de97e27eab7ef6ee6e27eafce648e27ea7de48e27ea29eb7e17e27eaedee7ead7ef6ee6e37ea09de7de2ab8ed7e37ea29ed7e17e37ea88ec7ea7dee1e97ea3d4c9ea07de5a53b8ea0dee9eaaaede99eaf6ee6e67e07ea3defce67eaa8e67e07ea28e67ea18ea7e07ead7e67e07e37ea7de167e07e),([w0,w2,w3,w45,w1,w4,w5,w6],0xa258ea208ea8f6ea2f7ea8e6ea0317ea5c3a1c3aa0317ea26a86a63a648ea63a2e7ea287ea23a287ea23a237ea297ea8f6ea0307ea0de17e67e57ea73a6c7ea237e),([w8,w0,w16,w2,w3,w1,w4,w5,w6],0xa1e6eae8e08ea1e6ea179ea1e6e17ea117ea4de97e27ea1e6ea6ee77e47e27ea117eafde09ea1f6ead7e77e47e87eae9e87ead7ec7e87eadc1a0c1e6eaedeb8eaa16aa1a7ea1f6ea7ea1a7ea117ea7ea1a0fde1a1768ea4de297ea1e6ea2ee4dea8ea128eaafde2d7ea04de9a),([w12,w0,w16,w2,w3,w1,w4,w5,w6],0xa1e6ea69e08ea1e6ea179ea1e6e17ea117eadee97e27ea1e6ea6ee48e47ea117ea8de09ea1f6eab8ed7e87eae9e87ead7ec7e87ea8d1a0c1e6ea15aa0dec7eaa167ea1f6e67ea1a167ea1a7ea178ea167ea62e208ea1e6eaa128ea9de4de18ea8de287ea08ee1a),([w0,w2,w38,w3,w1,w4,w5,w6],0xa0cc8ea577ea0c5ab1e1f7e57ea0ce6ea1557eafd97ea0cf6ea577ea04de117e57eafd97ea0cf6ea577ea04de917e57eaa0fde7ea0ce6ea5a8eadde117e87e57ea01eefce87e37ea01eefce287e37ea707ea7a7ea7a7ea707ea7a7ea7a7ea707e),([w0,w7,w2,w3,w1,w4,w109,w5,w6],0xac8e58ea5d208eafce8f6eacce08eafcef6ee6eaa19ef7ea38ef6ee6ea7de17e57ea7de17e57eafce97e27eab7ef6ee6e27ea2648e27eafce48e27eab7e17e57e27ea5dee7ead7ef6ee6e37ea26d7e37eab8ed7e37ead7e17e57e37ea88ec7ea0fce97eafcec9eaafceb8ea7de49eaaafce99eaf6ee6e67e07eafcea7e07eafce67e07ea17e67e57ea18ea7e07ead7e67e07e37eafce67e07e)]
noncomputable def mtop_G9x1:=[([w9,w0,w2,w11,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6eaede77e17e57ea3deaae97ead9ef6ee6ea3de1aeab9e17e57ea22d08ea16df6ee6eaa6de117e57eaa3de59eafcef6ee6e37ea3de77e37ea6ee17e57e37ea39e88ea3de237ea3de97e07ea78ef6ee6e07ea3de78e07ea78e17e57ea03de07ea1de778e07ea0aecaea3de1d97ea03deadee6ea3de53a0de17e57eafce639ea03de3aa),([w0,w2,w64,w11,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6eaede77e17e57eafceaae97ead9ef6ee6eafce1aeab9e17e57eafce08eab2e1f6ee6eaa4de117e57eaafce00e97eafce9de6eafce53a6ee17e57ea0fce6afce73addee7ea5aef6ee6eadde77e87ea17e87e57ea39ed7e87eafce287eaafce99ea68ef6ee6eafce77e67ea17e67e57eafcea7e67eafce767eaa0aecae),([w0,w2,w3,w59,w1,w4,w5,w6],0xa0cc8ea23e08ea0cf6ea23ef7ea0ce6ea0317ea5c3a1c3aa0317ea618ea0c6a63a1657ea63a023ee7ea0ce6ea03d7ea0de117e87e57ea23a618ea707ea767ea73a707ea73a7a7ea707e),([w0,w2,w18,w11,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea0de29ea6aaea648ea6a6a3cc0e08ea32e4f6ee6eaa4de94beaa00e1df7ea0dec9ea0de53aaa4de539a4eee7eaf6ee6e87e37ea0de77e37ea4ee87ea648ea2def9ea0de87ea4ee97e07eaf6ee6e67e07ea0de77e67eaf8e67e57ea4ee6a7ea4de67e07eafce67ea67e87e07e37e),([w0,w2,w11,w3,w1,w15,w5,w6],0xae2e58ea577ea577eae2ef7ea0de29ef6ee6e17eaae2e97ea0ded9ef6ee6ea577ea0de29eb9e17eae2e08ea0de43f6e47eaa0de929e47e17eaa0e2ee7ea6eeadef6ee6e87e37ea0587ea6ee0de29e17e87ea7de0de39e87e37eaedeb8ef9eae2e97eaadef6ee6e67e07ea0567ea0de28e67ea0ede48ea7e07eaede147e67e07eaede67e87e07e37e),([w0,w2,w100,w3,w1,w4,w5,w6],0xa03e58ea547ea547ea03ef7ea4de38ef6ee6ea577ea03e97eafced9ef6ee6ea577ea4deb9e17e57ea03ef7eafce1c4cf6ee6ea577ea4def1e617e57eaa003ee7ea1def6ee6e87e37ea547ea2de17e87e57ea1de39e87e37ea01de287ea03e97eafcef6ee6e67e07ea547ea4de17e67e57ea0fce48ea7e07ea0fce767ea1de67e87e07e37e),([w8,w20,w0,w2,w3,w1,w4,w5,w6],0xa0c1ae8e08ea0c1a179ea0ce6ea117ea4de97e27ea0c1a3de77e27ea117ea3dee7ea0c1ad7e77e47e37ea1f8eac7e87e37ea768ea0c7e6ea0de747ea7a7a3de737eadc1a00c1a3dea8eaa16a1de187eaa4de60e97ea0c1a3dea8ea128eaa5ee2de87e37eaa16),([w0,w16,w2,w11,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea79ef7eabaef6ee6ea6ee77e17ea6feaae97ead9ef6ee6ea9de1aea4eeb9e17ea62e208ea84f6ee6eaa4ee4de917eaa6fe09ea5aef6ee6ea9ded7e77e87eae9e87ea39ed7e87ea4de2f9ea6ee1d97ea0de9df6ee6ea6ee53aa6ee648ea06ee3aa6ee99eaf6ee6e67e07ea6ee67e07ea28e67ea6eea7e07ea4de67e07ea6ee87e07ea0defce67e),([w0,w2,w99,w3,w1,w4,w5,w6],0xa258ea25a85a2f7ea8e6ea577ea297ea8f6ea577ea2deb9e17e57ea208ea8f6ea577ea02de917e57eaa2e7ea82f6ea237ea2d7ea237ea237ea297ea8f6ea5b8ea2defce17e67e57ea0fce48ea7e07ea0fce7a7e07ea237e),([w0,w2,w11,w3,w1,w4,w5,w10],0xa1d97ea1d3acde98ef6ee6ea1d97ea3fecde38ef6ee6ea04ee9c77e17e57ea01dacded9ef6ee6ea7c1aea4ee7cb9e57ea1d3acde82cf6ee6eaa07ee17e57eaaacde59ee7ef6ee6ea0cde09ee7e77ea6fe09ee7e17e57eacdea9e88ea0cde2e7ea01d07eabeef6ee6e67e07ea03de77e67e07ea7ee3de17e67e57ea0dde7ca9ea7ea03de6c67e07ea3de59ee7e67e07e),([w0,w2,w19,w3,w1,w4,w5],0xa82cf6ee6ea82cf6ee6ea077e47e17e57ea82cf6ee6ea07c77e27ea07cb7e57e27ea82cc9ea05369ea079ef7eaa82d7ef6e37ea02d7e47e37ea02d7e17e37eaa2e288eaa2ea82cf6ee6ea077e47e67e07ea017e67e57ea07c18ea7ea0767e07ea02d7e07e37e)]
noncomputable def mtop_G9x2:=[([w0,w2,w11,w3,w1,w4,w5,w472,w6],0xa00e1d08eafce58eaa3e8ea398ea398ea19ef7ea0de17e57ea0de38ea0de317eafceaae97ea65d9ea9df6eafce1aeab9e17e57ea2c3aa3aa0de317eaacdee7eaaeefce87e37eaadef6e87e37ea377ea17e87e57ea39e87e37eacdef9eafce99eafce67e07ea9df6ea377ea17e67e57eafcea7e07ea13a67e87e07e37e),([w0,w2,w11,w3,w1,w4,w5,w42,w6],0xa00e1df7eac8e58eaae8e08ea5398ea2ae98eabbef7eaa9da0de29ea0deaae97ea0de648eac9ed9ea0de1aea49eb9ea82c08ea0de1c3a0de1c4caa4de4bae38eaa3fee7ea3de0de87ea9de6ea0de77e37eabae38e87ea39e87e37ea4de8f9ea6ee99ea0de67eaade67e07ea0de77e67eaf8e38e67ea6eea7e07ea4de67e07ea67e87e07e37e),([w12,w0,w2,w11,w3,w1,w5,w6],0xa83e58ea83ef7ea0de38ef6ee6ea83e97eafced9ef6ee6ea0deb9e17e57ea369ea13f6ea347eaa083ee7eaadefcef6ee6e87e37ea6ee0de17e87e57ea0defce39e87e37ea3b8ea83e97eafce6aef6ee6ea0de17e67e57ea0fce48ea7e67ea73a3de78e67e87e37ea3e8ea398ea0328ea63a6347ea377ea),([w9,w8,w2,w3,w1,w4,w5,w6],0xafc58eafc08eadde98ef6ee6eafcf7eafde38ef6ee6ea4eeede77e47e17e57eafc97ea1de8aef6ee6ea0dde77e47e27ea0fde17e57e27ea0fc59ea1de24ef6ee6e37eadde89e77e47ea0fde17e57e37ea1de88ec7eafc97ea1de78ef6ee6e07eaddea8e78e07eafde28e78eaa1de22be07ea01de1be97ea01de68ee6ea3de68e77e47ea7ea9ee3de68e17ea7e57ea01de6a7e27eaa1de26a7e07e),([w20,w0,w2,w3,w103,w1,w4,w5,w6],0xa4e6eae8e08ea4e6ea979ea49e6ea917ea4de60e97ea4e6ea0de77e47ea917ea4de97e18ea4e6eab9e77e47e18ea917eaa2dee7ea4f6ead7e77e47e37ea9f8ea2de87e37ea2de87e37ea107ea1467ea167ea167ea168ea168ea107ea4def7ea049a0dea8eaaa9a2de87ea),([w0,w16,w2,w3,w194,w1,w4,w5,w6],0xa4e6eae8e08ea4e6ea979ea49e6ea917ea4de297ea4de84a9de8de77e47ea917ea4dec7e97ea4e6ea6eec7e77e47ea917eaa2de09ea4f6ead7e77e47e87eae9e87ea2de2d7ead7ec7e87ea04de9a49e6ea5feb8eaaa9aa107ea1467ea167ea167ea168ea1a7ea107ea167e),([w0,w2,w101,w3,w1,w4,w5,w6],0xa1ce6ea2c97ea1ce6ea42c57ea32e1ca0de429e47eae4e2ca1ce6ea0de1ae77e47ea4de49eb9ea2c97ea1ce6ea0de5377e47ea32eaa2c97ea32e1ca0de2ded7e77e47e37ea2debae87e57ea2de39e87e37ea02de287eae4e2ca1ce6ea0de147e67e07ea1f8e67e57ea04de1a7e07ea04de767eadfe67e87e07e37e),([w0,w2,w188,w3,w1,w4,w5,w6],0xa1ce6ea577ea577ea42c57ea1cf6ea4557eac4e2ca1ce6ea577ea0deb9e17e57ea2c97ea1ce6ea577ea00de917e57eaa2c97ea1cf6ea5d8ea0de417e87e57ea0defce39e87e37ea0aee288eac4e2ca1ce6ea50bea117e67e57ea0fce1a7e07ea0fce767e07ea3de67e87e07e37e),([w0,w14,w2,w3,w1,w17,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea0de297ea0de8e6ea0de53a79ef7ea49ef6ee6e17ea49ed8e47e17eaa0de97e27ea8aef6ee6ea0deb9e27eaa49eb9ea3dee7eaf6ee6e87e37eab8e89ea03de2a49e17e87eac7e87e37ea0dea0e97ea4d42aeaa0de63a0dee9ea4de6c7eaa3de99eaf6ee6e67e07eaa8e67e07ea3de68e07ea28e67ea18ea7e07ea67e87e07e37ea0de168e07e)]
noncomputable def mtop_G9x3:=[([w0,w2,w3,w1,w26,w17,w4,w5,w6],0xac8e58eae8e08ea4f6ee6e47ea2de297ea2de8e6ea0de77e47ea3ca0ef7ea4d4f6ee6ea0ded8e47ea2de20e6ae9ef7eae9e49ef6ee6eae9e49e77e47eaaa2de97e27ea4f6ee6e27eab9e77e47e27eaa4de6b9ea49eb9ea2dee7eaf6ee6e87e37ea89e77e47ea2de3beaae9e87eac7e87e37ea2de199eaf6ee6e67e07ea147e67e07ea2fe68e07ea3de67e07ea0de67ea1a7e27e07ea67e87e07e37e),([w0,w2,w18,w3,w1,w4,w47,w5,w6],0xac8e58ea3cc0e08ea2de32e4ae8e08ea98ef6ee6eaa19ef7ea38ef6ee6ea2de957ea29eb8e77ea2deb7e97ea48eb7ef6ee6ea2de648eab8e48eb7e77ea49eb9ea2def7ea2dec9ea2de59a53b8e77eaaa2de09ea4aef6ee6eaab8e89ea2ded7e57eaf9e39ea2de2d7ea2de97e07eaf6ee6e67e07ea3ee178e07eab8e77e67e07eaf8e67e57eafdeb7ea7ea0ee67ea89ed7e67e07e),([w0,w2,w3,w1,w40,w4,w5,w6],0xa40e58ea40e08ea4de1f6ee6e47ea40e97ea04de1c4ce6ea0de5377e47ea40ef7ea0128ef6ee6ea00de28e77e47eaa40e97ea4de1f6ee6e27ea0deb9e77e47e27ea04de7627ea04de28eb9ea040ee7ea4de1f6ee6e87ea0de2ded7e77e47e37ea02de2d7e37ea02de28e87ea2dec7e87e37ea40e199ea168ef6ee6ea0de168e47e67ea4de7668e67ea128e67ea4de1a7e67e27ea9de78e67e87e37e),([w20,w0,w2,w3,w1,w4,w47,w5,w6],0xac8e58ea60edd08ea2de0c4ae8e08ea98ef6ee6eaa79ef7eaf8ef6ee6e17ea2de917eab8ef8e77e17ea2de97e27eab7ef6ee6e27ea2de48e27eab8e48e77e27eaf8eb7e17e27ea2de09ea4aef6ee6eaab8e89eaf8e89ed7e17eaf9ec7ea2de97e07eaf6ee6e67e07ea3ee778e07eab8e77e67e07ea28e67ea68e18e07ea89ed7e67e07ea2def7ea02dee6ea2de59a2de577eaa2de18ea2de2d7ea),([w0,w2,w3,w1,w31,w4,w27,w5,w6],0xac8e58eafceb0e97ea0c1f6ee6ea69e08ead8ef6ee6e47eaafcec1e97eafced0ee6ea0fce5a0fce5a19ef7ea38ef6ee6ea0de128ead8e28e47e57eaafce97e27eab7ef6ee6e27eaafce1aea0fce6a28eb7e57e27ea9dee7eaf6ee6e87e37ea7de4de87e37eab8ed7e37ea0cdefce37ea28e87e57eac7e87e37eafce99eadaef6ee6eafce7a7ea3aea8e67eaa28e67ea18ea7e67ea78e67e87e37e),([w0,w2,w3,w1,w17,w4,w5,w66,w6],0xa02e4a4f6eaae8e08ea0de447ea4d4a4de82ca04de4a4d4aade77e47ea479ea428ea449e17ea417eaa4de97e27ea4de627ea4d4ab9e77e47e27eaa4abeee7ea09fe4a4f6ead7e77e47e37ea6ded7e37ea449eac7e87e37ea107eaa168ea16aea168ea428ea168ea107e),([w0,w2,w3,w24,w1,w17,w4,w5,w6],0xa3c4a3c08ea4e6ea3c97ea0de92e4a53d8e77ea3cf7ea49e6ea4be9aeaaa0e9a42aeaaaa3c97ea4e6ead8eb9e77e27eaa9a69a7eee7ea4f6ead8ed7e77e37ea2ee0ded7e37ea949ea2de89eac7e87e37ea3c1a1467ea167ea168ea167ea13aea1a7ea107e),([w0,w2,w3,w24,w1,w141,w4,w5,w6],0xa3c4a3c08ea43a3c97ea4e6ea3d8ea3cf7ea49e6ea929ea949ea03c3a42aeaaaa3c97ea4e6ea3d8eaa949ea3a4eee7ea4f6ea377ea7de0de87e37ea957ea2de89eac7e87e37ea3c1a1467ea13a1a7ea957ea13aea1a7ea107e),([w0,w2,w3,w1,w31,w17,w4,w5,w6],0xa1e6eae8e08ea1e6ea4deb0e97ea4de0c1a0de77e47ea02e1a4d1e6ea00de1a4de40e6a4def7ea1f6ee6ea128eaaa4de97e27ea1e6eab9e77e47e27eaa04de1a1a9eee7ea1f6ead7e77e47e37ea6ded7e37ea09ee1a0de137eac7e87e37ea167ea1f6e67ea167ea13aeaa167ea1a7ea178e),([w0,w2,w3,w1,w30,w4,w5,w6],0xa0cc8eacd308ea0cf6ea5c3a1c3aacd1f7e57ea0ce6ea0328ea0328ea01e97ea0cf6ea0327ea63a0de128e57e27ea001ee7ea0ce6ea03d7ea23a0de128e87e57ea0defcec7e87e37ea767ea767ea73a73a767ea7a7ea778e),([w0,w2,w3,w1,w41,w4,w5,w6],0xa21e58ea21e08ea13f6e47ea21ef7ea00de1c4ce6ea00de7547ea21ef7ea0128ef6ee6ea0de39ae28eaa21e97ea0de1f6ee6e27ea00de48e47e27ea00de648e27ea00de28eb7e27ea021ee7ea8ee1f6ee6e87ea8deb8ed7e37ea08de287ea00de128e87ea7de0dec7e87e37ea21e199ea16aef6ee6ea133ae47ea0de7567ea128e67ea0fe1a7e67e27ea2ee78e67e87e37e),([w0,w2,w3,w1,w4,w27,w5,w66,w6],0xafcec1e97eafce58eaafce82ca0fce5ad0ef6ea69e08ea53a8ead0ef6eaa19ef7ea0de17e57eaade38eaade417ead8e47e17e57eafce97e27eafce627ead0ef6eaafce1aeab7e17e57e27eabeee7ea0feefce37eaadef6e87e37ea5de87e37eab8ed7e37ea17e87e57eac7e87e37eafce97e07eaad0ea0fce7a6aea8eadae17e57ea68e18e07ea68e87e07e37e),([w0,w2,w3,w1,w438,w4,w5,w6],0xa0c1ca2c3a1c3a5c3a1c3aa42c57ea0c1ca347ea0328eab6e2ca0c1ca347ea63a0de417e57e27ea2c97ea0c1ca3b8ea23a0de417e87e57ea0defcec7e87e37ea707ea767ea73a4c3a707ea7a7ea707e),([w0,w2,w3,w1,w26,w4,w27,w5,w6],0xac8e58ea0de297ea84f6ee6ea69e08ead8ef6ee6e47eaac1e91ef7ea0def6ee6ea00de5a53d8e47ea19ef7ea38ef6ee6ea0de49ea29ed8e47eaa0de97e27eab7ef6ee6e27eaa0de1aea0de6b7ea49eb7e27eaddee7eaf6ee6e87e37ea7de237eab8e89eaae9e87eac7e87e37eadde97e07eaf6ee6e67e07ea9dea7e07eaa8e67e07ea3de67e07eaf8e67e57ea18ea7e07ea67e87e07e37e)]
noncomputable def mtop_G9x4:=[([w9,w0,w2,w3,w74,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57ea1de297ea1def6ee6ea03de47eabde1def8e57ea1deaae97ead9ef6ee6ea3de77e47ea3de39e17e57eaa1de59ea1def6e37ea89e77e47ea1ee17e57e37ea1de237ea39e88ea1de97e07ea78ef6ee6e07ea78e77e47e07ea78e17e57ea1de207ea01de07ea0aecaea01de97ea01dee6eaaee77e47ea0de17e57eaa1de39eaa),([w0,w2,w3,w60,w1,w4,w47,w5,w6],0xac8e58eafce42e08ea0ee0c1ae8e08ea98ef6ee6eaa19ef7ea38ef6ee6ea0ee157eab8e77e17e57ea0ee297ea0eef6ee6ea00ee5a00ee5a0ee2def8e57ea0ee97e18eab7ef6ee6e18eafce648e18eab8e48e77e18eab7e17e18e57eaacde09ea4aef6ee6eaab8e89ea89ed7e17e57ea5de289ed7eaf9e39ea0ee99eaf6ee6e67e07ea1de778e07eab8e77e67e07ea17e67e57eaa7ae18ea89ed7e67e07e),([w0,w2,w3,w1,w4,w15,w5,w66,w6],0xae0e4a4f6eaa82cf7ea00de4a3d4a69e08ea4347ea3d4aa479ea428ea429e17eaa4aade97e27ea7de427ea3d4aade48e27eaade48e27ea417eabeee7ea07fe4a4f6eaafe887eab8ed7e37ea429eac7e87e37ea107eaa168ea16aea16aea428ea168ea107e),([w0,w2,w11,w3,w1,w31,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6eafce00e97eafce9de6eafce53a19ef7ea38ef6ee6ea0de28e57eaafceaae97ead9ef6ee6eafce1aea0fce6a28eb9e57ea90eb0e08ea0c1f6ee6eaafce73a4de128e57eaa7eee7eaf6ee6e87e37ea0de77e37ea0cdefce37ea28e87e57ea39e87e37ea8def9eafce99eadaef6ee6eafce77e67eaa28e67eafcea7e67eafce767ea78e67e87e37e),([w0,w2,w3,w1,w26,w4,w15,w5,w6],0xac8e58eaf4e2f7ea0de8e6ea69e08ea4f6ee6e47eaa3ce1ef7ea3d4f6ee6ea00de5a539aeae9ef7eae9e29ef6ee6eaa929eaa0de97e27ea4f6ee6e27ea0de48e27ea0de48e27ea0deb7e27eae9e29eb7e27ea8dee7eaf6ee6e87e37ea8de87eab8e89eaae9e87eac7e87e37ea8ee99eaf6ee6e67e07ea0de67ea147e67e07ea8ee67e07ea0de67ea1a7e27e07ea67e87e07e37e),([w8,w0,w2,w3,w1,w4,w5,w467,w6],0xafc1a0c1aae8e08eafce147ea0c1a119ea138ea138ea117ea35e97ea0ca0c1afce77e27ea117ea1dee7eafce1d7ea0c1ad7e77e47e37ea157eac7e87e37ea0ca7ea176a0cf6ea7ea0ca7ea0c117ea0ca1de0c37ea35e97eaa0cafcea8ea128eaa1de87e37ea),([w0,w2,w3,w1,w31,w4,w15,w5,w6],0xa1e6ea90eb0ef7ea0de0c1a69e08ea1e6eaae0e1a3d1e6ea00de5a013a0def7ea1f6ee6eaa1aa0de97e27ea1e6ea0de48e27ea0de48e27ea00de1a128ea8dee7ea1f6ea8de87eab8ed7e37ea08de1a0de137eac7e87e37ea167ea1f6e67ea167ea167eaa167ea1a7ea178e),([w12,w0,w2,w3,w1,w4,w5,w36,w6],0xaed1a0c1aa369ea0ca13a119ea138ea138ea117eafce97e27eafce127ea0c1a347ea117ea5dee7ea5de187ea0c1a3b8ea157eac7e87e37ea0c67ea175a0cf6e67ea0ca0c67ea0ca7ea0c78ea2c3aa3aa128eafce18ea0ee3d7ea),([w32,w2,w3,w1,w4,w5,w6],0xa258ea208ea8f6ea2f7ea8e6ea077e47e17e57ea26a86a639ea639ea259ea287ea237ea287ea237ea297ea8f6ea0577e47e67ea017e67e57ea627ea237e),([w0,w2,w11,w3,w1,w26,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea00e1df7ea0def6ee6ea0de53a19ef7ea38ef6ee6ea0de29eaa0deaae97ead9ef6ee6ea0de1aea0de648ea49eb9ea0de08ea84f6ee6eaa0de23a2de9e9e57eaaddee7eaf6ee6e87e37ea0de77e37eaae9e87ea39e87e37ea0de237eadde97e07eaf6ee6e67e07ea0de77e67ea3de67e07eaf8e67e57eadde48ea7ea2de167e07ea67e87e07e37e)]
noncomputable def mtop_G9x5:=[([w9,w0,w2,w3,w1,w4,w65,w5,w6],0xac8e58ea22d08ea5def6ee6eae8e08ea98ef6ee6eaa19ef7ea38ef6ee6eabde1def8e57eaede77e17e57ea3de97e27eab7ef6ee6e27ea3de48e27ea3de77e27eab7e17e57e27ea5de59ea0eef6ee6e37ea7289ea5de77e37ea2ee17e37ea88ec7ea5de97e07ea78ef6ee6e07ea7278e07ea5de78e07ea78e17e57ea3de27e07ea0aecaea05de97ea05dee6eaa05deaffeaee17e57eaaee0ee39eaa),([w8,w0,w7,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57ea627ea627eafce677ea5ee657ea1dee7ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea6afcedc97ea0c1c9eafceb8ea4de49eaaafce97ea7ea68ef6ee6ea68e77e47ea7ea68e17ea7e57ea6a1dea7e37eafce7a7eafce297eafcef6ee6eafcea8ea2de28eaafce237eafce7eca),([w8,w0,w14,w2,w3,w1,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea19ef7ea38ef6ee6ead8e47e17e57eadde97e27ea8aef6ee6ea0dde27ea9de57e27eaddee7eaf6ee6e87e37eab8e89ea17e87e57eac7e87e37eaddedc97ea0c12aeaa9de29eafcec7eaadde97ea7ea68ef6ee6eaa8e68ea7ea68e17ea7e57ea7ae18eadde87e37ea3de7a7eadde297ea7def6ee6ea53a8ea0de28eaa7de287e37ea0dde3a),([w12,w0,w7,w2,w3,w1,w4,w5,w6],0xac8e58ea69e08ea0bef6ee6ea19ef7ea38ef6ee6ea7de17e57eafce97e27eab7ef6ee6e27eafce48e27eab7e17e57e27ea5dee7ead7ef6ee6e37eab8ed7e37ead7e17e57e37ea88ec7eafce8d97ea0c1c9ea53b8ea0de49eaaafce99ea6aef6ee6eafaea8ea17e67e57ea18ea7e67ea78ed7e67e37eafce7a7ea5d208eafcef6ee6eaa7de28eafce627ea7de237ea0fce3a),([w0,w7,w2,w11,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea7de17e57ea94e6a648ea6a648ea5d208eafce8f6eaa7de17e57eaacdee7ead7ef6ee6e37ea7de77e37ead7e17e57e37ea6a10e2f9eafce1d97eafcec9eafce53a0de49eaa10e253aafce99eaf6ee6e67e07eafce67e07ea17e67e57eafce6a7eafce67e07ead7e67e07e37eafce67e07e),([w44,w8,w0,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27ea8aef6ee6eafce77e27ea5ee57e27ea1dee7ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7eafce97ea7ea68ef6ee6ea68e77e47ea7ea68e17ea7e57ea7ae18ea1dea7e37eafceec97eafcef6ee6eafcea8ea7de28eaa1def9eaafcedc97ea0fcee6ea0fce47ea04defce57eaaaa),([w8,w0,w2,w3,w1,w4,w5,w42,w6],0xafc1a0c1aae8e08ea4ee177ea0c1a1bbeaa0ca129ea4de97e27ea04de1a0c1a6ee77e47e27ea149eafdee7ea4de187ea0c1ad7e77e47e37ea138eac7e87e37ea0ca7ea0c68ea0c68ea0ca7ea0c68ea0cafde0c37ea4dee3e2ca0fce1a0c1a3fea8ea04de4aa7de2de87e37ea),([w8,w0,w2,w3,w1,w4,w5,w86,w6],0xafc1a0c1aa9ce08eaa0ca119ea117e57ea138ea117eafce97e27ea0fce1a0c1afce98e27ea117eaddee7eadde187ea0c1ad8e98ed7e37ea157eac7e87e37ea0ca7ea0ca7ea0cf6ea7ea0ca7ea0c117ea0cadde0c37eafce54e2ca0fce1a0c1a53d8e98ea128eaa5de87e37ea),([w12,w0,w2,w3,w1,w4,w5,w84,w6],0xaed1a0c1aa69e08ea13a0c1a119ea117e57ea138ea117eafceb7e97eaa0cafced9e47ea117ea7eee7eafce1d7ea0c1ab8ed7e37ea157ead9eb7e87e37ea0c67ea0ca7ea0cf6e67ea0ca0c67ea0ca7ea0c78eafce2c97ea13a0c1aa128eafce6d9ea0de1ded7e37ea),([w12,w0,w2,w3,w1,w4,w5,w42,w6],0xaed1a0c1aa69e08ea13a0c1a1bbeaa0ca129ea0de97e27ea0de148ea0c1a0de48e27ea149ea8dee7ea3de187ea0c1ab8ed7e37ea138eac7e87e37ea0c67ea0c67ea0c6aea0ca0c67ea0ca7ea0c78eae3e2c08ea13a0c1aa00de4a0de18ea0de2ded7e37ea),([w0,w7,w2,w3,w1,w4,w5,w219,w6],0xa858ea858eaa808eafce98eafce98ea8f7ea2de38ea8c9ea77e47e17e57ea897ea8a8c9ea48e77e47e27eab7e17e57e27ea8e7ea8d7ea8d7e37ea837ea8d7ea8afce82caa8afceb8ea2de49eaaa897eafcea7e07eafce807ea77e47e67e07ea17e67e57ea18ea7e07ea837eafce107e),([w0,w14,w2,w3,w1,w4,w5,w471,w6],0xa858ea858eaa808ea8a3d8ea8f7ea0de38ea82aea347ea897ea0dec7ea0de8b7ea347eab7e17e57e27ea8e7ea887ea887e37ea8a887ea837ea2c3aa3aa0de29ea0dec7eaa897ea5de67e07ea5de807ea3a8ea17e67e57ea18ea7e07ea837ea13),([w0,w2,w11,w3,w351,w1,w4,w5,w6],0xac8e58ea3e8ea398ea19ef7ea38ef6ee6eaede317eafce00e97eafcef6ee6ea377ea0def8e57eafceaae97ead9ef6ee6eafce1aeab9e17e57eafce65afce08ea13aa4de317eaaa3dee7eaf6ee6e87e37ea377ea17e87e57ea3de87e37ea39e87e37ea3def9eafce97e07ea7aef6ee6ea377eafce57e07eaafce7aea3a0ae87e37e),([w0,w2,w3,w1,w4,w15,w5,w84,w6],0xae0e4a4f6eaa82cf7ea00de4a3d4a69e08ea043a4c9eaa479ea0417ea4c9e17eaa4a0deb7e97eaac9ed9eafce6d9eb7ea0ded9e47ea417ea7eee7ea7fe4d7ea4f6ea9de887eab8ed7e37ea429ead9eb7e87e37ea107ea14a7ea1467ea167ea167ea167ea1a7ea107e),([w0,w2,w3,w1,w4,w15,w5,w42,w6],0xa3c497ea4e6eaa82cf7ea3da3d4a69e08ea043a4e6eaa42ceaa9baeaa4a0de97e27ea0de448ea4e6ea0de48e27ea0de48e27ea4baea8dee7eadee487ea3d4a8de87eab8ed7e37ea429eac7e87e37ea107ea167ea1467ea167ea167ea167ea1a7ea107e)]
noncomputable def mtop_G9x6:=[([w0,w2,w3,w35,w24,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea9ae29ea0de36e2a0de2aeaaa0ded3e97ea0de92e4a0de53a0de957ea0de63a0dec7e97ead9ef6ee6ead8e39ec7e77ea49e39ec7ea0de639eaa8de88ea88ef6ee6e87ead8ef9e77e87ea8de87ea0de287eaa88ec7ea8de97e07eaf6ee6e67e07ea0de77e67eaf8e67e57ea1ee3aea01fe0de1a39ec7ea7e07ea88e67e87e07e),([w0,w2,w3,w1,w17,w4,w5,w42,w6],0xa3c497ea4e6eaae8e08ea0de477ea4e6ea4de82ca4da4d4a0de77e47ea45ceaa9baea4baeaa4de97e27ea4deb9ea4e6eab9e77e47e27eaa4a2dee7ea4de487ea4d4ad7e77e47e37ea2de8d7ea449eac7e87e37ea107ea167ea1467ea167ea168ea167ea1a7ea107e),([w0,w2,w3,w1,w17,w4,w5,w86,w6],0xa3c497ea4f6eaa9ce08eaa2ae98ea0de82ca00de4a4d4a53d8e98ea479ea0417ea449e17ea417eaa0de97e27ea0de6b9ea42aead8eb9e98e27eaa4a7eee7eafee487ea4f6ead8e98ed7e37ea2ee8d7e37ea449eac7e87e37ea107ea1467ea1467ea167ea168ea167ea1a7ea107e),([w9,w0,w2,w3,w1,w4,w5,w25,w6],0xa12a1cc97eaae8e08ea5de147ea16da119ea117e57ea138ea117ea41e97ea1de127ea16da48e77e47e27ea117ea1de59ea17a16da89e77e47ea157ea88ec7ea107ea172a178e07ea178ea157e07ea1de127ea1a1de2c97eaa6da5de77e47ea157ea1de39eaa),([w0,w2,w3,w35,w1,w31,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea0de297ea0dee5ee6ea00de47ea19ef7ea38ef6ee6ea28e77e47e57eaa0deb0e97ea0de0c1a00de47ea00de6a0de157ea0dec7e97ead9ef6ee6ea39ec7e77e47ea00de6a28e39ec7e57eaa8de88ea88ef6ee6e87eaf9e77e47e87ea00de1de2a28e87e57eaa88ec7ea1ee99eadaef6ee6ea3ae77e47e67eaa28e67ea06de0de7a39ec7ea7e67ea78e88e67e87e),([w0,w14,w2,w3,w198,w1,w4,w5,w6],0xac8e58ea369ea3d8ea19ef7ea38ef6ee6ea347ea0de297ea0de8f6ea347ea0de17e57ea0dec7e97ea0def6ee6ea347ea0de17e57eaacdee7eaf6ee6e87e37eab8e89ea17e87e57ea2587e37eac7e87e37ea00de3a0de2aeaa0de29eaa3aacde97e99eaf6ee6e67e07ea3a8ea17e67e57ea3dea7e07ea0dec7e07ea67e87e07e37eafce368e),([w20,w0,w2,w3,w35,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea79ef7eaf8ef6ee6e17eaf8e77e47e17ea2de60e97ea2de0c4a00de47ea2de917ea2dec7e97ead9ef6ee6ea39ec7e77e47eaf8e39ec7e17eaa2de88ea88ef6ee6e87eaf9e77e47e87eaf8e17e87eaa88ec7ea2de97e07eaf6ee6e67e07ea77e47e67e07ea28e67ea06de2de7a68e39ec7e07ea88e67e87e07ea2def7ea02dee6ea0dea8eaa2de69a2de6c7ea2de87ea),([w32,w0,w2,w3,w1,w4,w5,w6],0xa258ea208ea8f6ea2f7ea8e6ea1fe77e47e17e57ea26a86a639ea639ea259ea287ea237ea287ea237ea297ea8f6ea05de77e47ea06de17e57ea627ea237ea297ea8f6ea5de5377e47ea06de917e57ea627ea237ea),([w170,w0,w2,w3,w1,w4,w5,w6],0xa258ea25a85a2f7ea8e6ea577ea297ea8f6ea577ea3eeb7e17e57e27ea259ea82f6ea237ea2d7ea237ea297ea8f6ea547ea3ee78e17e57ea01de78e18ea237ea208ea8f6ea547ea03ee917e57ea01de618ea237ea),([w91,w0,w2,w3,w1,w4,w5,w6],0xa21cabc2a0c1cabc2a0c1ca117eabc2a0c1ca0bfe48e77e47e27ea117ea22c37ea0c1ca237ea12a237eabc2a81ca0c78ea0c417ea00c27ea237eabc2a0c1ca1347ea117e57ea0127ea0ca),([w0,w2,w3,w35,w1,w4,w54,w5,w6],0xac8e58ea1ee297eaaeef6ee6eae8e08ea98ef6ee6eaa19ef7ea38ef6ee6ea0def8e57eaa8e77e17e57ea1eefd97ea1ee0c1a01ee5a01ee53a1ee157ea1eec7e97ead9ef6ee6ea01ee6aa8e39ec7e77ea39ec7e17e57eaa3de88ea88ef6ee6e87ea1de288e87eaa8ef9e77e87ea17e87e57eaa88ec7ea1ee97e07ea68ef6ee6eaafaea8ea3ae17e57ea01ee7a68e39ec7e07ea68e88e87e07e),([w0,w2,w3,w376,w1,w4,w5,w6],0xa21cabc2a81cabc9a1c9a917ea5c9a1c9a59aabc2a81ca0de48e77e47e27ea917ea69a3c2ca287ea237ea29a4c9a237eabc2a81ca167ea167ea79a1a7ea237e),([w0,w2,w3,w1,w4,w27,w5,w42,w6],0xac1e91ef7eac8e58eaa0de82ca00de5a1c4cc9ea69e08ea00de5a2aed8e47eaabbef7eaad0ea0de49ea29ed8e47ea0de97e27ea0de61aeac9eb7e27eaa0de1aea49eb7e27ea3fee7ea3de0de87ead0ee6ea7de837eab8ed7e37eabae38e87eac7e87e37ea3fe97e07ea0de67eaade67e07ea00ca7e07eaa8e67e07eaf8e38e67ea18ea7e07ea67e87e07e37e)]
noncomputable def mtop_G9x7:=[([w8,w0,w2,w11,w1,w4,w5,w6],0xa12e58ea12e08eafce98ef6ee6ea12ef7ea6ee38ef6ee6ea04eeede77e17e57ea12e08eafce0c1f6ee6eaa6ee117e57e27ea012ee7eaddef6ee6e87e37ea0dded7e77e37ea6eedde17e87e57eaddef9ec7ea12e97eafce68ef6ee6ea0fce68e77ea7ea3defce68e17ea7e57eafce77ae27ea03dea7e87e37ea12e97eafced9ef6ee6ea0fce5377ea0fe28eb9eafce75327eadde39e87e37ea),([w0,w2,w3,w1,w4,w28,w6],0xa1c8ca2c97ea1c347ea2c917ea71ca0938e47e17ea30e2ca1ce6ea048e77e47e27ea0938e17e27ea2c97ea1cf6ea0d7e77e47e37ea0938e17e87ea0c7e87e37ea30e2ca1ce6ea00c47e67e07ea0c917e67ea00c68e27e07ea00c67e07e37e),([w20,w0,w2,w3,w1,w4,w27,w5,w6],0xac8e58ea0de60e97ea0c4f6ee6ea69e08ead8ef6ee6e47eaa79ef7eaf8ef6ee6e17ea0de917ead8ef8e47e17ea0de97e27eab7ef6ee6e27eaa0de1aeaf8eb7e17e27ea3dee7eaf6ee6e87e37ea3de87e37eab8ed7e37eaf8e17e87eac7e87e37ea3de99eaf6ee6e67e07ea03de7aa8e67e07ea28e67ea68e18e07ea67e87e07e37eac1e91ef7ea00dee6ea0de59a53a8eaafce618eacde0de87ea),([w0,w2,w3,w1,w31,w4,w47,w5,w6],0xac8e58ea90eb0e08ea0ee0c1ae8e08ea98ef6ee6eaa0ee297ea0ee26ee6ea00ee5a00ee5a19ef7ea38ef6ee6ea0ee157eab8e28e77e57eaa0ee97e27eab7ef6ee6e27ea4defce48e27eab8e48e77e27ea00ee27ea28eb7e57e27ea8de09ea4aef6ee6eaab8e89ea05de0ee2a28e89ed7e57eaf9ec7ea0ee99eadaef6ee6ea3ee778e67ea3aeb8e77e67eaa28e67ea18ea7e67ea89e78ed7e67e),([w0,w16,w2,w3,w1,w17,w4,w5,w6],0xa3c4a3c08ea4e6ea3c97ea4de84a9dedee77e47ea3cf7ea49e6ea917eaa3c97ea4e6eab9e77e47e27eaa9a2de09ea4f6ead7e77e47e87ea2de2d7eae9e87ead7ec7e87eaa0e9a49e6ea5feb8eaaa69aa3c1a1467ea167ea168ea167ea1a7ea107ea167e),([w0,w2,w3,w1,w17,w4,w5,w10],0xaa0e97eaa0e97ea7ee98ef6ee6ea0a0e7ca87ca07c77eaa0e917ea2de49ef6ee6e17ea7ee49e77e47e17eaa7c27ea7c27ea7cb9eaa7cb9eaa2de59ee7ef6ee6ea3de09ee7e77e47ea07c09ea2de49e09ee7e17ea7c27ea0a0e07eabeef6ee6e67e07ea3de77e47e67e07ea07c68ea9ee2de28e67ea7c27ea3de59ee7e67e07e),([w9,w0,w2,w3,w1,w4,w27,w5,w6],0xac8e58ea3de297ea16df6ee6ea69e08ead8ef6ee6e47eaa19ef7ea38ef6ee6ea3de117e57ead8e47e17e57ea3de97e27eab7ef6ee6e27eaa3de1aeab7e17e57e27ea3de59eafcef6ee6e37ea5de88eab8e89ea9de17e37ea88ec7ea3de97e07ea78ef6ee6e07ea03de7aa8e78e07ea78e17e57eadde18e07ea0aecaea3de91e97ea03deadee6ea05de7de5a3de547ea0de17e57ea3de627eaa),([w0,w2,w64,w3,w1,w4,w27,w5,w6],0xac8e58eafce297eab2e1f6ee6ea69e08ead8ef6ee6e47eaa19ef7ea38ef6ee6ea3de117e57ead8e47e17e57eafce97e27eab7ef6ee6e27eaafce1aeab7e17e57e27eafcec1e97eafced0ee6ea0fce5a53a8ea9de17e57eafce627eaddee7ea5aef6ee6ea5dee7e87eab8ed7e87ea17e87e57ead7ec7e87eaafce99ea68ef6ee6eafce7a7eaa8e68e67ea17e67e57ea18ea7e67eaa0aecae),([w8,w0,w2,w3,w1,w26,w4,w5,w6],0xac8e58eae8e08ea1f6ee6e47eadcfcf7ea0c1f6ee6eadded8e47ea19ef7ea38ef6ee6ea129e47eaafde97e27ea1f6ee6e27eadde77e27ea0fde6a149e27eafdee7eaf6ee6e87e37ea89e77e47eaae9e87eac7e87e37eafde97ea7ea68ef6ee6ea68e77e47ea7ea0fde1de7af8e68ea7e57ea7ae18eafde87e37eafde297ea2de4f6ee6eaddea8ea07defce2a0fde57eaa7de287e37ea),([w20,w0,w2,w3,w1,w4,w28,w6],0xa4e6ea30e08ea4e6ea979ea74e6ea917ea30e97ea4e6ea0de48e77e47e27ea917ea030ee7ea4f6ea0de2ded7e77e47e37ea9f8ea2dec7e87e37ea107ea1767ea167ea0c67ea168ea107ea2c9aa09a8eaa0918ea0987ea),([w20,w0,w2,w3,w1,w17,w4,w5,w6],0xa4e6eae8e08ea4e6ea4de60e97ea4de0c4a0de77e47ea979ea49e6ea917eaa4de97e27ea4e6eab9e77e47e27eaa9a2dee7ea4f6ead7e77e47e37ea2ded7e37ea949eac7e87e37ea107ea1467ea167ea168ea167ea168ea107eaa0e9a049a0dea8eaaa69a2de87ea),([w0,w2,w22,w3,w1,w4,w5,w6],0xa0cc8ea0d50e08ea0cf6ea0d1f7e57ea0ce6ea0de128e47e57ea64e97ea0cf6ea0fce77e47ea04de128e57ea64e97ea0cf6eafce5377e47ea4de40e628e57eaa00d50ee7e97ea0ce6ea0de2ded7e77e47e37ea2de28e87e57ea02de87e37ea02de287e37ea767ea767ea767ea767ea7a7ea7a7ea778e),([w12,w0,w2,w3,w1,w26,w4,w5,w6],0xac8e58ea69e08ea1f6ee6e47eaed8df7ea0c1f6ee6ea0de53a19ef7ea38ef6ee6ea129e47eaa0de97e27ea1f6ee6e27ea0de48e27ea0deb7e27ea149e27ea8dee7eaf6ee6e87e37eab8e89eaae9e87eac7e87e37ea8ee99ea6aef6ee6eafaea8ea5de778eaf8e67e57ea1a7e67e27ea78e67e87e37ea0de08ea55e4f6ee6eaa0de23a00de57ea0de18ea0de237ea),([w9,w0,w2,w3,w1,w17,w4,w5,w6],0xac8e58eae8e08ea1f6ee6e47ea3de297ea3de6de6ea3de77e47ea79ef7ea49ef6ee6e17ea49e77e47e17eaa3de97e27ea1f6ee6e27eab9e77e47e27eaa49eb9ea3de59ea4def6ee6e37ea89e77e47ea03de2a149e17e37ea88ec7ea3de97e07ea78ef6ee6e07ea178e47e07ea03de7a28e78eafde127e07ea0aecaea3dea0e97ea03de4e6eaaee77e47ea06de3ee6a03de0de17ea3de627eaa),([w0,w2,w64,w3,w1,w17,w4,w5,w6],0xa1e6eae8e08ea1e6ea4de297ea4deb2e1a3de77e47ea179ea1e6e17ea117eaa4de97e27ea1e6eab9e77e47e27eaa1a02e1a4d1e6ea0de147ea04de6a128ea4de627ea2dee7ea1f6ead7e77e47e87ea2de2d7ea149ead7ec7e87eaa167ea1f6e67ea167ea168ea167ea1a7eaa0aecae),([w0,w2,w3,w60,w1,w4,w15,w5,w6],0xa1e6ea34e42ef7ea0de0c1a69e08ea1e6eaa179ea1e6e17eaa1ae0e1a1f6ee6ea00de5a013a129e17ea0de97e18ea1e6eafce648e18ea0de48e18ea117eaaedee7ea1f6ea9defce87eab8ed7e37ea129eaede137ea39e87e37ea107ea167e07ea167ea167ea167eaa7ae18ea107e),([w8,w0,w2,w3,w24,w1,w4,w5,w6],0xa1e6eae8e08ea1e6ea119ea1e6e57ea129eadc1a12aeaaa4ee97e27ea1e6ea4ee77e27ea149ea16a4eee7ea1f6ead8ed7e77e37ea157eafde89eac7e87e37ea1a7ea1f6ea7ea1a7ea168e57ea17a7ea1a4ee137ea4eed3e97ea1e6ea53d8e77ea04ee1a0fce1aa8de7de87e37ea),([w0,w16,w2,w3,w1,w4,w27,w5,w6],0xac8e58ea9de297ea84f6ee6ea69e08ead8ef6ee6e47eaa79ef7eabaef6ee6ea9de917ea2eed8e17ea9de97e27eab7ef6ee6e27eaa9de1aea9deb7e27ea9de09ea5aef6ee6ea09de2ab8ed7e87eae9e87ead7ec7e87ea9de91e97ea0ded0ef6ee6ea9de59a53b8eaafce6c7eaa9de99eaf6ee6e67e07ea9de1a7eaa8e67e07ea28e67ea18ea7e07ea9de87e07ea0defce67e),([w0,w2,w3,w1,w4,w27,w5,w10],0xa91e97ea091e9ca89ca9c47ea9c47eaa91e97ea3fecde38ef6ee6ea09c57ea9cd8ea7c27ea7c27eaa7c1aea7cb7eaacde59ee7ef6ee6ea09ce7ea9c47ea9de09ee7e17e57ea7c27ea091e07eabeef6ee6e67e07ea09ca7ea9c47ea9de17e67e57ea7c27ea3de59ee7e67e07e)]
noncomputable def mtop_G9x8:=[([w63,w0,w2,w3,w1,w4,w5,w6],0xa81e58ea3e8ea398ea81ef7ea4de38ef6ee6ea347ea81e97eafced9ef6ee6ea347ea4de48e17e57e27ea081ee7ea1def6ee6e87e37ea377ea2de17e87e57ea1dec7e87e37ea81e97eafce68ef6ee6ea377ea4de17e67e57eafce18ea7e67ea1de78e67e87e37ea5c3a1c3aa0328eaa23a),([w0,w16,w2,w3,w1,w4,w214,w5,w6],0xa4e6ea62e208eadee84acce08ea4e6eaa979ea49e6ea917ea917eadee97e27ea4e6ea9de2de48e27ea6eeb8e48ea917ea8de09ea4f6ea8de287eab8ed7e87eae9e87ead7ec7e87ea0dee9a49e6eaa9aa5fec7eaa107ea1467ea167ea167ea167ea1a7ea107ea167e),([w0,w16,w2,w3,w1,w4,w15,w5,w6],0xa3c4a3cf7eadee84a3c08ea4e6eaa3cf7ea49e6eaa9a3c97ea4e6ea9de4de48e27ea6ee48e47ea917ea8de09ea4f6ea8de87eab8ed7e87eae9e87ead7ec7e87eae1e9a49e6eaa59aa0dec7eaa3c1a1467ea167ea167ea167ea1a7ea107ea167e),([w0,w2,w3,w1,w4,w15,w5,w10],0xae1e97eae1e97ea89ca9c47ea9c47eaae1e917ea8de29ef6ee6e17eaa9c9aea0e1e27ea7eeb7ef6ee6e27ea09ca9ea09ca9ea7ee29eb7e17e27eaa8de59ee7ef6ee6ea09ca9c47ea8de29e09ee7e17eaede88ec7ea0e1e07eabeef6ee6e67e07ea09c67ea9c47eaede8de28e67eaede18ea7e07eaede59ee7e67e07e),([w70,w0,w2,w3,w1,w4,w5,w6],0xac2e58eac2e08ea4de1f6ee6e47eac2ef7ea1f8ef6ee6e17eaede1f8e47e17ea627ea627ea6b9ea6b9ea0c2ee7ea4de1f6ee6e87ea3ded7e77e47e37ea2fef8e17e87ea627eac2e97ea168ef6ee6ea03de68e77e47ea13ae28ea627ea03de68e87e37eac2e97ea4de1c4cf6ee6ea3de53a8ea4de40e728ea627ea01ee3ee287e37ea),([w48,w0,w2,w3,w1,w4,w5,w6],0xa53e58ea547ea547ea53ef7ea0fce38ef6ee6ea5d8ea627ea627ea61aea6b7ea053ee7ea0fcef6ee6e87e37ea547ea9de17e87e57ea627ea53e97ea0fcef6ee6ea7ea547ea03defce17ea7e57ea627ea03dea7e87e37ea53e97eafce1c4cf6ee6ea547ea09de928ea627ea03de287e37ea),([w9,w0,w2,w3,w1,w4,w15,w5,w6],0xac8e58ea22df7eaede6de6ea69e08ea1f6ee6e47eaa79ef7ea29ef6ee6e17eaa129eaede97e27ea1f6ee6e27ea3de48e27eaede48e27ea29eb7e17e27eaede59ea8eef6ee6e37ea0ede2ab8e89ea129e17e37ea88ec7eaede97e07ea78ef6ee6e07ea3de778ea178e47e07ea28e78eaede27e07ea0aecaeaedee1e97ea0ede4e6ea03de0de1de5aede547ea0ede0de17ea7de0de39eaa),([w0,w2,w64,w3,w1,w4,w15,w5,w6],0xa1e6ea6def7ea8eeb2e1a69e08ea1e6eaa179ea1e6e17eaa1a8ee97e27ea1e6ea3de48e27eaede48e27ea117eae0e1a3d1e6ea08ee5a1347ea128eaede127ea8dee7ea1f6ea8de87eab8ed7e87ea129ead7ec7e87eaa167ea1f6e67ea167ea167ea167ea1a7eaa0aecae),([w20,w12,w0,w2,w3,w1,w4,w5,w6],0xa0c1a69e08ea0c1a179ea0ce6ea117ea0de97e27ea0c1a0de48e27ea117ea3dee7ea0c1ab8ed7e37ea1f8eac7e87e37ea767ea767ea7a7a0de727ea778ea60edd08ea0c1aa128ea0de18ea0de2ded7e37eaa8d1a00c1a15aa0de18ea5de187eaa15),([w0,w2,w18,w3,w1,w4,w215,w5,w6],0xa3c4a3cf7ea4e6ea3c08ea4e6eaa3cf7ea49e6ea929ea929ea3c97ea4e6ea4de648eb7ea0de48e47ea49eb9ea3cf7ea4c9eaa9aaa4eee7ea4f6ea0de87eab8ed7e37ea957ea39e87e37ea0de87ea3c1a1467ea167ea167ea957ea1a7ea167ea107e),([w0,w2,w18,w3,w1,w4,w15,w5,w6],0xa3c4a3cf7ea0de32e4a3c08ea4e6eaa3cf7ea49e6eaa9a3c97ea4e6ea4de648eb7ea0de48e47ea4beb9ea3cf7ea4c9eaa59aaa7eee7ea4f6ea9de4de87eab8ed7e37ea929ea39e87e37ea0de87ea3c1a1467ea167ea167ea167ea1a7ea167ea107e),([w0,w2,w3,w1,w107,w4,w5,w6],0xa04e58ea3e8ea398ea5c3a1c3aa04ef7ea0de38ef6ee6ea0317ea0317ea627ea627ea63a63a648ea004ee7ea5def6ee6e87e37ea377ea23adee0de17e87e57ea627ea04e97eafcef6ee6e67e07ea377ea73a0de17e67e57ea627ea5de67e87e07e37e),([w0,w2,w3,w1,w50,w4,w5,w6],0xaf1e58eaf1e08ea0de398ef6eaf1ef7ea04de1c4ce6ea0de6577e47eaf1ef7ea4debaef6ee6ea0de377e47e17eaaf1e97ea4ded9ef6ee6ea0de377e47e27ea4de6548e27ea4de4be48e27ea0f1ee7ea2def6ee6e87e37ea2de3d7e77e47ea02de287ea2dee9e87ea2dec7e87e37eaf1e97ea4def6ee6e67e07ea4de377e47e07ea04de767ea4de28e67ea4de18ea7e07ea6de67e87e07e37e),([w0,w2,w3,w1,w211,w4,w5,w6],0xa1ce6ea2c3a1c3a5c3a1c3aa42c57ea1cf6ea0317ea0317ea6b7ea1ce6ea63a4c3a4657ea2c97ea1cf6ea377ea23a0de417e87e57ea6b7eaf5e2ca1ce6ea1307ea73a117e67e57ea68aea3de67e87e07e37e),([w0,w2,w3,w1,w108,w4,w5,w6],0xa1ce6ea2c3a1c3a5c3a1c3aa42c57ea92e1ca0329ea4c3a15e2ca1ce6ea0327ea63a0de449e27ea2c97ea92e1ca377ea23a0de4bae87e57ea7de0dec7e87e37ea15e2ca1ce6ea1307ea73a1f8e67e57ea4ee1a7e27e07eacfe67e87e07e37e)]
noncomputable def mtop_G9x9:=[([w9,w8,w0,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea1f6ee6e47ea19ef7ea38ef6ee6ea147e17e57eafc97ea1f6ee6e27ea3de77e27ea117e57e27ea1de59ea24ef6ee6e37ea89e77e47ea117e57e37ea88ec7eafc7a24e7e6ea3de747ea3de717ea7a7afc97ea16df6ee6ea3dea8ea9de28eaa2ec2beaa1dedc97ea01dee6ea3de77e47ea2fe17e57ea1de627eaaafce26ec),([w9,w12,w0,w2,w3,w1,w4,w5,w6],0xac8e58ea69e08ea1f6ee6e47ea19ef7ea38ef6ee6ea147e17e57eaed97ea1f6ee6e27ea3de48e27ea117e57e27ea5de59eafcef6ee6e37eab8e89ea117e57e37ea88ec7eaed7a778ea7a778ea3de727ea7a22d08ea16df6ee6eaa2ee28ea3de18ea7d28ceaa5de8d97ea05dee6ea5de53a0de17e57ea0defce39eaaa7d253),([w121,w8,w0,w2,w3,w1,w4,w5,w6],0xa1e6eae8e08ea1e6ea119ea1e6e57ea117eab3e97ea1e6eafce77e27ea117ea1dee7ea1f6ead7e77e47e37ea157eac7e87e37ea1a7ea1f6ea7ea1a7ea117e57ea1a1de137eab3e97ea1e6eafcea8ea128eaa1de87e37eaadc1a01e6eafcea8eaaa1de87eaa),([w0,w2,w3,w1,w17,w4,w54,w5,w6],0xa1e6ea02e1a1f6ee6eae8e08ea1e6eaa4defd97ea4de0c1a04de1a53a8e77ea179ea1e6e17ea149e17ea117eaa4de97e27ea1e6ea04de1aa8eb9e77e27eaa1a3dee7ea1f6eacee137eaa8ed7e77e37ea3ded7e37ea149eac7e87e37ea107ea1e6e07eaafaea8ea168ea128ea168ea107e),([w0,w2,w187,w3,w1,w4,w5,w6],0xa0c1ca2c97ea0c1ca42c57ea0c1ca7de447e17e57ea45e2ca0c1ca0fce77e47e27ea4de417e57e27ea45e2ca0c1cafce53a8ea04de928eaa2c97ea0c1cafde7ded7e77e47e37ea7de417e87e57ea1dec7e87e37ea01de287e37ea707ea7a7ea7a7ea707ea7a7ea7a7ea707e),([w68,w0,w2,w3,w1,w4,w5,w6],0xa33e58ea547ea547ea33ef7ea1f8ef6ee6e17ea15f8ea33e97ea0de1f6ee6e27ea0548ea0def8eb7e17e27ea033ee7ea8ee1f6ee6e87ea547ea0de1f8e17e87ea3dec7e87e37ea33e199ea16aef6ee6ea547ea128e67ea03de167e27ea3de78e67e87e37ea0de5c8cf7ea0de1c4cf6ee6ea547ea0de21e728ea00de618ea03de287ea),([w8,w0,w2,w3,w1,w4,w5,w10],0xa0cdcadc97eadde98ef6ee6eadc117eafde38ef6ee6ea4eeede77e47e17e57ea0dc27ea1de8aef6ee6ea0dde77e47e27ea0fde17e57e27eaa1de59ee7ef6ee6eadde09ee7e77e47eafde09ee7e17e57ea1de88ec7ea0dca1de68ef6ee6ea3de68e77e47ea7ea3de6c68e17ea7ea7c18ea01de59ee7ea7ea0dca1debd2cf6ee6ea0dde9ca8ea0fde28eaa01de2e7ea),([w20,w0,w2,w3,w1,w4,w142,w5,w6],0xa4e6ea60eddf7ea4e6ea0de08ea4e6eaa979ea49e6ea917ea917ea0de97e27ea4e6ea0de48e27ea0de48e27ea917ea3dee7ea4f6ea0de4de87ea2dea8ed7e37ea9f8eac7e87e37ea107ea1467ea167ea167ea167ea168ea107ea0def7ea049aa9aa0de18ea3de87ea),([w20,w0,w2,w3,w1,w4,w15,w5,w6],0xa4e6ea60eddf7ea0de0c4a69e08ea4e6eaa979ea49e6eaa9a0de97e27ea4e6ea0de48e27ea0de48e27ea917eaedee7ea4f6ea9de4de87eab8ed7e37ea929eac7e87e37ea107ea1467ea167ea167ea167ea168ea107eae1e9a049aa59aa0de18ea8ee987ea),([w12,w0,w2,w3,w1,w4,w5,w10],0xa0c8da8d3a5de0bef6ee6ea8d117ea8de38ef6ee6ea08de47e17e57ea08d27ea7eeb7ef6ee6e27ea03dea9e47e27ea7eeb7e17e57e27eaa5de59ee7ef6ee6ea5deb8e09ee7ea8de09ee7e17e57ea3de88ec7ea08da5de6aef6ee6ea9ca8ea3de6c17e67ea3de18ea7e67ea5de78e59ee7e67ea8d3a5debd2cf6ee6eaa08de28ea03de7c18ea05de209ee7ea),([w0,w2,w11,w3,w1,w4,w5,w66,w6],0xafce00e97eafce58eaae8e08eafce53a9df6ea19ef7ea0de17e57eaade38eaade17e57eafceaae97ea0fce6a9df6eafce1aeab9e17e57ea82c08eafce73a9df6eaa4de417e57eaabeee7ea0fce37eaadef6e87e37eaade77e37ea17e87e57ea39e87e37eafce837eafce97e07eaa9dafce6aeadae17e57eafce68e07eafce768ea68e87e07e37e)]
noncomputable def mtop_G9x10:=[([w44,w9,w0,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eaec97eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1de59eafcef6ee6e37ea89e77e47ea6de17e37ea88ec7eaec97ea78ef6ee6e07ea78e77e47e07ea78e17e57ea1de27e07ea0aecaea01de97ea01dee6ea0ee7de77e47ea3ee7de17e57ea1de39eaaa1de2d97ea01dee6ea05de47ea06de57eaaaa),([w55,w9,w0,w2,w3,w1,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea19ef7ea38ef6ee6ead8e47e17e57ea7d97eab7ef6ee6e27ea3de48e27eab7e17e57e27ea5de59ea5def6e37eab8e89ea9de17e37ea88ec7ea7d97ea78ef6ee6e07eaa8e78e07ea78e17e57ea3de27e07ea0aecaea05de97ea05dee6ea05dea0de17e57ea7de0de39eaaa5de22da05dee6eaa09de57ea03de27eaaa),([w0,w7,w14,w2,w3,w1,w4,w5,w6],0xa258ea208ea8f6ea2f7ea8e6ead8e47e17e57ea297ea8f6ea7de48e27eab7e17e57e27ea2e7ea82f6ea2a7de217ea2a7de5d2a82aeaa7de29ea10e6c7eaa7de61e2a8c9ea53b8ea0de49eaaa10e653a297ea8f6eaa8e67e07ea17e67e57ea18ea7e07ea237ea7defce68e07ea5de67e07e),([w8,w0,w2,w3,w1,w4,w47,w5,w6],0xac8e58eadcfc08eafde0ce6eae8e08ea98ef6ee6eaa19ef7ea38ef6ee6ea0fde57eab8e77e17e57eafde97e27ea8aef6ee6ea0fde6a0ee77e27eafde57e27eafde09ea4aef6ee6eaab8e89ea89ed7e17e57eaf9ec7eafde97ea7ea68ef6ee6ea0fde1de7ab8e68e77ea7ea68e17ea7e57ea7ae18eafde89ea7eafde297eafdef6ee6ea0fde5afde577ea2de28eaafde2d7ea),([w0,w2,w3,w1,w26,w4,w54,w5,w6],0xa1e6ea12a1f6ee6eae8e08ea1e6eaafd52ef7ea1f6ea0bde1a53d8e77ea119ea1e6e57ea1f8e57ea129eaabde97e27ea1e6ea0dde1aa8e48e77e27ea4defceb7e27ea149eabdee7ea1f6ea6de137eaa8e89e77eaa1ac7e87e37ea107ea1e6e07eaafaea8ea107ea157e07ea168ea107e),([w0,w71,w7,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57ea10e97eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1dee7ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7ea0fce97eafcec9eafceb8ea4de49eaaafce5d2a0fce8aa2dee9eaaaa10e97eaf6ee6e67e07ea77e47e67e07ea17e67e57ea18ea7e07ead7e67e07e37eafce67e07eafce0ae)]
noncomputable def mtop_G9x11:=[([w0,w7,w2,w3,w24,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea9ae29ea7de5d2a7de2aeaaa7de97e27eab7ef6ee6e27ead8e48e77e27ea49eb7e27ea7de6b7ea2eee7ead7ef6ee6e37ead8ed7e77e37ea2eed7e37eafce289ea88ec7ea7ded1e97ea0de4c9ea7de53a0de49ea07de3aaa2ee99eaf6ee6e67e07ea7de77e67eaf8e67e57eafce3aea18ea7e07ead7e67e07e37ea7de107e),([w0,w2,w3,w1,w411,w4,w5,w6],0xa258ea208ea8f6ea5c3a1c3aa2f7ea8e6ea39aea0329ea297ea8f6ea3d8ea63a0de49eb7e27ea2e7ea287ea23a23a287ea237ea297ea8f6ea3d8ea73a0def8e67e57eadde0de18ea7e07ea237e),([w0,w2,w3,w1,w46,w4,w5,w6],0xa11e58ea11e08ea0de3d8ef6e47ea11ef7ea0de1c4cf6ee6ea0de25d8e47ea11ef7ea0dee9e29ef6ee6ea0de29ed8e47eaa11e97ea0deb7ef6ee6e27ea00de48e47e27ea00de6b7e27ea0dee9e29eb7e27ea011ee7ea8eeadef6ee6e87e37ea8deb8e89ea8de2587eadee0dee9e87ea7de0dec7e87e37ea11e97eaadef6ee6e67e07ea8eea8e67e07ea00de767ea00de29e67ea9de18ea7e07ea9de67e87e07e37e),([w0,w2,w3,w1,w17,w4,w47,w5,w6],0xac8e58ea3ca0e08ea2de4de6eae8e08ea98ef6ee6eaa2de297ea2de8e6ea02de5a53b8e77ea79ef7ea49ef6ee6e17ea02de17ea49eb8e77e17eaa2de97e27ea8aef6ee6ea2de6b9eab8eb9e77e27eaa49eb9ea2de09ea4aef6ee6eaab8e89ea2de2d7ea49e89ed7e17eaf9ec7ea2de97e07eaf6ee6e67e07ea3ee178e07eab8e77e67e07ea3de68e07ea28e67ea18ea7e07ea89ed7e67e07e),([w0,w2,w3,w1,w439,w4,w5,w6],0xa21cabc3a1c3a5c3a1c3aabc2a81ca347ea0329eabc2a81ca347ea63a0de417e57e27ea22c37ea287ea23a4c3a287ea237eabc2a81ca1307ea73a117e67e57eadde1a7e27e07ea237e),([w44,w0,w2,w3,w1,w4,w5,w6],0xaec58eaec08eafce98ef6ee6eaecf7ea7de38ef6ee6ea7de77e47e17e57eaec97eafceb7ef6ee6e27eafce48e77e47e27ea7deb7e17e57e27ea0ece7ea1ded7ef6ee6e37eafde7ded7e77e47e37eafded7e17e57e37ea1de88ec7eaec97eafcef6ee6ea7e07eafce77e47ea7e07ea5ee17ea7e57e07eafce18ea7e07ea1ded7ea7e07e37ea0fce2c8c97ea0fce1c4ce6ea0fce5347ea07de957eaaa),([w55,w0,w2,w3,w1,w4,w5,w6],0xa7d58ea369ea3d8ea7df7ea0de38ef6ee6ea347ea7d97ea0deb7ef6ee6e27ea347ea0deb7e17e57e27ea07de7ea5def6ee6e87e37ea3b8ea8de17e87e57ea7de0dec7e87e37ea7d97ea5def6ee6e67e07ea3a8ea0de17e67e57ea3de18ea7e07ea5de67e87e07e37ea5c3a1c3aa03a63aa),([w0,w7,w2,w95,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27eafce297eafce8f6eafce77e47ea2defce17e57ea2618ea1dee7ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7ea26d7e37ea0fce97ea0c1c9eafceb8ea4de49eaaaafce99ea0aef6ee6e67ea0ae77e47e67ea17e67e57ea7ae18eaa0aed7e37eafce0ae),([w0,w2,w3,w1,w53,w4,w5,w6],0xa20e58ea20e08ea0de98ef6ee6ea20ef7ea4de1c4cf6ee6ea0de5377e47ea20ef7ea4dee9e49ef6ee6ea0dee9e49e77e47eaa20e97ea4deb7ef6ee6e27ea0de48e77e47e27ea4de26b7e27ea4de49eb7e27ea020ee7ea2def6ee6e87e37ea0de2ded7e77e47e37ea2de26d7e37ea2dee9e87ea2dec7e87e37ea20e97ea4def6ee6e67e07ea0de4de77e47e67e07ea04de767e07ea04de49e67ea4de18ea7e07ea6de67e87e07e37e),([w0,w14,w2,w98,w3,w1,w4,w5,w6],0xac8e58ea369ea3d8ea19ef7ea38ef6ee6ea347ea3de97e27eab7ef6ee6e27ea347eab7e17e57e27ea5de297ea5de8f6ea3a8ea0de17e57eadde0de18ea5dee7eaf6ee6e87e37eab8e89ea17e87e57eac7e87e37ea2587e37ea06de3a13aa8ee29eafcec7eaaa5de68e97ea68ef6ee6ea3a8ea3ae17e57ea0ae68e18eaa0ae87e37ea3),([w0,w2,w3,w1,w4,w25,w6],0xa1c8ca2c97ea1c347ea42c57ea1c917ea0447e17e57ea41e2ca1ce6ea048e77e47e27ea0417e57e27ea2c97ea71ca0cc4ae47e37ea4cc17e37ea0cc88e27ea41e2ca21ca031e78e47e07ea31e478e17ea031e68e27e07ea41ecc5ae),([w9,w0,w2,w3,w1,w4,w25,w6],0xa1ccc8e97ea41e08ea5def6ee6e77e47ea41ef7ea1f6ee6e17e57eaede147e17e57ea41e97ea1de1f6ee6e27ea3de48e77e47e27ea3de117e57e27ea0cc59e97ea01de172a5de89e77e47ea1cc17e37ea1de88ec7ea41e97ea1de7278e07ea5de78e77e47e07ea6de78e17e57ea01de18e07eacccaea041e2caa05de77e47ea06de417e57ea01de39eaa),([w0,w7,w2,w3,w1,w31,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6eafce297eafce14ee6ea0fce47ea19ef7ea38ef6ee6ea28e77e47e57eaafce97e27eab7ef6ee6e27ea48e77e47e27ea0fce6a28eb7e57e27ea6dee7ead7ef6ee6e37ead7e77e47e37ea01defce2a28ed7e57e37ea88ec7eafce90e97ea0c1c9eafceb8ea0fce7a04defce1aaafce99eadaef6ee6ea3ae77e47e67eaa28e67ea18ea7e67ea78ed7e67e37eafce7a7e),([w0,w14,w2,w3,w1,w31,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea0de297ea0de16ee6ea0de53a19ef7ea38ef6ee6ead8e28e47e57eaa0de97e27eab7ef6ee6e27ea0de48e27ea00de27ea28eb7e57e27ea8dee7eaf6ee6e87e37eab8e89ea05de0de2a28e87e57eac7e87e37ea0de90e97ea0c12aeaa0de73a00de1afcec7eaa8ee99eadaef6ee6ea3aea8e67eaa28e67ea18ea7e67ea78e67e87e37ea0de767e),([w0,w14,w2,w11,w3,w1,w5,w6],0xa63e58ea63ef7ea0de38ef6ee6ea63e97ea0ded9ef6ee6ea0deb9e17e57ea369ea3d8ea347eaa063ee7eacdef6ee6e87e37ea9de17e87e57ea7de0de39e87e37ea23a3e8ea398ea0329ea63a6347eaa63e97eaadef6ee6e67e07ea0de17e67e57ea0dde0de48ea7e07ea3a8ea3de67e87e07e37ea377e)]
noncomputable def mtop_G9x12:=[([w9,w20,w0,w2,w3,w1,w4,w5,w6],0xa1e6eae8e08ea1e6ea179ea1e6e17ea117ea3de97e27ea1e6ea48e77e47e27ea117ea6de59ea1f6ea89e77e47ea1f8ea88ec7ea707ea17e6ea778ea7a3de727ea7a12da01e6ea3dea8eaa3de18ea12aa6dedd97ea1e6eaaee77e47ea1eaea5ee0de39eaaa12),([w8,w0,w2,w3,w1,w4,w5,w67,w6],0xafc1a0c1aae8e08eadde147ea0c1a119ea117e57ea0ce6ea117ea1de97e27eafce127ea0c1adde77e27ea117ea1de59eaa0ca4ae77e47e37ea157ea88ec7ea0ca7ea017a0c68ea0ca7ea0c117ea0ca1de0c37ea1de22ca0fce1a0c1acde1dea8ea128eaa1de237ea),([w166,w0,w2,w3,w1,w4,w5,w6],0xa4e6ea3e8ea43a919ea49e6ea917ea95e97ea4e6ea347ea917ea01dee7e97ea4f6ea377ea957ea1dec7e87e37ea107ea1467ea13a957ea1a7ea107ea5c3a1c3aaa63a23a),([w12,w0,w2,w3,w1,w4,w5,w67,w6],0xaed1a0c1aa69e08ea13a0c1a119ea117e57ea0ce6ea117eaade97e27eafce127ea0c1aade48e27ea117ea5de59eaa0cab8e4ae37ea157ea88ec7ea0c67ea0c78ea0c6aea0ca0c67ea0ca7ea0c78ea22c08ea13a0c1aa128eaade18ea5de237ea),([w123,w0,w2,w3,w1,w4,w5,w6],0xa258ea208ea8f6ea2f7ea8e6ea8ee147e17e57ea297ea8f6ea3de48e77e47e27ea3de117e57e27ea2e7ea287ea237ea287ea237ea297ea8f6ea5de178e47e07ea178e17e57ea01de127e07ea237ea2f7ea081ca5de5377e47ea6de780e17e57ea01de618ea237ea),([w171,w0,w2,w3,w1,w4,w5,w6],0xa0c1ca2c97ea0c1ca12ca0c1ca117ea627ea0c6a6d9ea16a2c97ea0c1cadded7e77e47e37ea157ea627ea0ca7ea0c1ca7ea0ca7ea0c417ea627ea00c37ea18ca0c1ca1347ea138ea0ca0137ea),([w297,w0,w2,w3,w1,w4,w5,w6],0xa0c1ca2c97ea0c1ca12ca0c1ca117eac5e2ca0c1ca0de48e77e47e27ea117ea2c97ea0c1ca0de2ded7e77e47e37ea138ea2dec7e87e37ea0c67ea0c1c67ea0c67ea0c67ea0c68ea0c78ea18ca0c1ca1347ea0ca0127ea0137ea),([w298,w0,w2,w3,w1,w4,w5,w6],0xa0c1ca547ea0c5a12ca0c1ca15aa5e2ca0c1ca598ea117ea2c97ea0c1ca547ea157ea0defcec7e87e37ea0c67ea0c1c67ea0c67ea0c67ea0ca7ea0c78ea18ca0c1ca0ca138ea0127ea0137ea),([w0,w2,w96,w3,w1,w4,w5,w6],0xa42a208ea4e6ea2f7ea49e6ea917ea297ea4e6ea6ee9de48e77e47e27ea917ea5c9a1c9a59aa69a2e7ea287ea287ea29a2d7ea29a72a767ea767ea79a7a7ea79a707e),([w8,w0,w2,w11,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6eaede77e17e57ea12e6afce6e6ea6a4ee657eadcfc08ea0c1f6ee6eaa4de117e57eaaddee7eaf6ee6e87e37eadde77e37ea17e87e57eafce637eafdef9ea12e97ea68ef6ee6eafce77ea7ea68e17ea7e57ea6a81e77aeadde87e37ea12e97eafcef6ee6eafce53a0de28eaa81e753adde87e37ea),([w20,w0,w2,w3,w1,w4,w5,w10],0xa0cddadd97ea2ee2de98ef6ee6eadd9a2def8ef6ee6e17eaedebdef8e77e47e17ea0dd27ea2deb7ef6ee6e27ea3dea9e77e47e27ea2def8eb7e17e27eaa2de59ee7ef6ee6ea3de09ee7e77e47ea2def8e09ee7e17ea2de88ec7ea0dd07ea2de6ce6e67e07ea3de77e47e67e07ea6c67ea3de68e18e07ea6de59ee7e67e07eadd9a02debd2ce6ea03de9ca8eaa02de7c18ea02de259ee7ea)]
noncomputable def mtop_G9x13:=[([w9,w0,w16,w3,w1,w4,w5,w6],0xa1e6ea93e08ea1e6ea179ea1e6e17ea117ea93e97ea1e6ea6ee9de48e77e47e27ea117ea159ea1f6e37ea189eaa188ea107ea1e6e07ea178ea178ea0127ea1737ea06de09e97ea1e6ea2eed7e77e47e87ea0187ea1ee6de39ed7e87ea17a),([w9,w0,w16,w2,w3,w1,w4,w5,w6],0xa12a208ea1e6ea2f7ea1e6e17ea117ea297ea1e6ea48e77e47e27ea117ea0297ea1f6ea9de247ea2a6de227ea12da1f6ee6eaedeb8eaa3dec7eaa12a1e6e07ea178ea178eafde127ea2a1707ea6de62e2a1e6ea2ee77e47ea06de9a1eefde39eaa17a),([w9,w0,w2,w3,w1,w4,w5,w10],0xa297ea297ea5de98ef6ee6ea1217ea6de38ef6ee6eaedebde77e47e17e57ea0227ea1deb7ef6ee6e27ea3dea9e77e47e27eabde3deb7e17e57e27eaa76e2f6ea259ea0217ea259ea13e2a1de78ef6ee6e07ea5de78e77e47e07ea6de78e17e57ea01de18e07ea2aa01debd2ce6ea05de9c77e47ea06de17e57ea01de7ca9eaa),([w20,w0,w2,w97,w3,w1,w4,w5,w6],0xa4e6eae8e08ea4e6ea979ea49e6ea917ea2de97e27ea4e6ea48e77e47e27ea917ea60eddf7ea4f6ea0de4de77e47ea9f8ea2de18ea2dee7ea4f6ea3be77e47e87ea9f8eae7ec7e87eaa107ea1467ea167ea167ea168ea107ea107ea2def7ea049a3dea8eaa2de18eaa9a),([w0,w21,w3,w1,w4,w5,w6],0xa0cc8ea70e08ea0cf6eaad1f7e57ea0ce6ea0147e17e57ea70e97ea0cf6ea048e77e47e27ea0117e57e27ea070e5ca0ce6ea0577e47e37ea0117e87e57ea06c7e37ea707ea767ea767ea707ea7a7ea707e),([w0,w21,w2,w3,w1,w4,w5,w6],0xa0cc8ea70e08ea0cf6eaad1f7e57ea0ce6ea8de147e17e57ea70e97ea0cf6eacde48e77e47e27ea9ee117e57e27ea070ea0ce6ea05de77e47ea06de117e57ea01dec7ea070e5ca0ce6ea5de5377e47ea6de80e217e57ea01de6c7eaa707ea767ea767ea707ea7a7ea707ea707e),([w0,w175,w2,w3,w1,w4,w5,w6],0xa4e6ea3e8ea43a919ea49e6ea917eac6e97ea4e6ea347ea917ea01dee7e97ea4f6ea377ea957ea1dec7e87e37ea5c3a1c3aaa63aa107ea1467ea13a957ea1a7ea107ea73),([w0,w16,w2,w3,w1,w4,w5,w145],0xa3c4a3c08ea4e6ea3cf7ea49e6ea917ea3c97ea4e6ea6ee9de48e77e47e27ea917ea62e97ea4f6ea8ded7e77e47e87ea287ea2de2d7e87e27eaa2c9a09b8eaa09c7eaa107ea1467ea167ea167ea1a7ea107ea167e),([w0,w16,w2,w3,w24,w4,w5,w6],0xa3c4a3c08ea4e6ea979ea9baeaa3c97ea4e6ea4eed8e48e77e27ea917ea03c09ea4f6ea8ded8ed7e77e87ea29a2ee8ded7ec7e87ea919ea49e6ea59a539a949eaa3c1a1467ea167ea928ea1a7ea107ea957e),([w0,w2,w3,w1,w4,w15,w5,w67,w6],0xa3c497ea4e6eaabc2f7ea00de4a3d4a69e08ea4347ea4e6eaa479ea429e17ea4e6e17eaa4aade97e27ea7de427ea4e6eaade48e27eaade48e27ea417ea8de59eaa3da8de5aeab8e4ae37ea429ea88ec7ea107ea1478ea1467ea167ea167ea167ea1a7ea107e),([w0,w2,w18,w3,w1,w4,w5,w10],0xac0e97eac0e97ea4ee98ef6ee6eac0e9a2de3c38ee6ea7ee3c29e47ea0c0eb7ea2dea9eb7ef6ee6ea4eea9eb7e77e47ea7cb9eac0e9a2de82cc9ea04ee9c77e47eaaaa2de59ee7ef6ee6ea9de2de09ee7e77e47ea02de09ee7e57ea2dea9e88ea02de288ea0c0e07eabdef6ee6e67e07ea7eebde77e47e67e07eabdef8e67e57ea0fde7cb7ea7ea0bde6c67eabde59ee7e67e07e),([w0,w177,w2,w3,w1,w4,w5,w6],0xa1cf6ea82ca81ca82ca81ca7fe447e17e57ea86a86a648ea4657ea2c97ea1cf6ea8e7ea8417ea627ea82ca81cafce5398ea02de938ea8aa82ca81cafce147e67e07ea117e67e57ea627ea0807ea0fce767e07e),([w0,w94,w2,w3,w1,w4,w5,w6],0xa1ce6ea82ca81ca82ca81cadee38e77e47e17ea82ca81ca3de48e77e47e27ea4de38eb7e17e27ea82c87ea81c87ea887ea887ea8d7ea82ca81ca3de5398ea8a04de6c7eaa82ca81ca3de147e67e07ea138e17e67ea4de1a7e27e07ea0807ea04de767e),([w0,w178,w2,w3,w1,w4,w5,w6],0xa1cf6ea85a85a82ca81ca4557ea82ca81ca598eafee417e57e27ea82c87ea81c87ea887ea887ea8e7ea82ca81ca8a08ee938ea0cde6c7eaa82ca81ca547ea117e67e57eadde1a7e27e07ea0807ea05de768e07e)]
noncomputable def mtop_G9x14:=[([w89,w0,w2,w3,w1,w4,w5,w6],0xa51e58ea51e08ea0de98ef6ee6ea979ea9f8ea917ea51e97ea4deb7ef6ee6e27ea0de48e77e47e27ea917ea051e59ea2def6ee6e87e37ea0de2ded7e77e47e37ea9f8ea2dec7e87e37ea51e97ea4def6ee6e67e07ea0de4de77e47e67e07ea928ea4de68e18e07ea6de67e87e07e37ea5c9a1c9a59aa69aa),([w89,w9,w0,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea79ef7eaf8ef6ee6e17eaf8e77e47e17ea51e97eab7ef6ee6e27ea48e77e47e27eaf8eb7e17e27ea6de59ea4def6ee6e37ea89e77e47ea4def8e17e37ea88ec7ea51e97ea78ef6ee6e07ea78e77e47e07ea28e78ea3de27e07ea0aecaea06de97ea6de4e6eaaee77e47ea0deeaea3ee0de39eaaa6de22da06dee6ea03de47eaa03de27eaaa),([w9,w0,w2,w3,w1,w4,w5,w37],0xa2d97ea2d97ea5de98ef6ee6ea12d17ea6de38ef6ee6eaedebde77e47e17e57ea02d27ea1deb7ef6ee6e27ea3dea9e77e47e27eabde3deb7e17e57e27ea72daa3e2f6e37ea5de89e77e47ea06de217e37ea1de88ec7ea13eaa3e6ce6e07ea5de78e77e47e07ea6de78e17e57ea01de18e07ea2caeaa01dea3e2ce6ea05de77e47ea06de17e57ea01dea9eaa),([w9,w0,w2,w18,w3,w1,w4,w5,w6],0xa1e6eae8e08ea1e6ea119ea1e6e57ea129eabdeb7e97ea1e6ea48eb7e77e47ea49eb9ea12da1c9ea5de147eaaabde59ea1f6ea89e77e47ea157ea39e88ea12a107ea1e6e07ea178ea157e07ea0fde1a1707ea1abdec0e97ea1e6eaaee77e47ea157ea7de639ea0bde9aa),([w121,w0,w2,w3,w1,w4,w5,w6],0xa4e6eab3e08ea4e6ea919ea49e6ea917eab3e97ea4e6eafce48e77e47e27ea917ea01dee7e97ea4f6ea0de2ded7e77e47e37ea957ea1dec7e87e37ea107ea1467ea167ea957ea1a7ea107ea5c9a1c9a59aaa29a),([w0,w92,w2,w3,w1,w4,w5,w6],0xa4e6ea71e08ea4e6ea919ea49e6ea917ea71e97ea4e6eafce48e77e47e27ea917ea01dee7e97ea4f6ea0de2ded7e77e47e37ea957ea1dec7e87e37ea5c9a1c9a59aaaa107ea1467ea167ea957ea1a7ea107ea79),([w0,w7,w2,w3,w1,w4,w5,w42,w6],0xa8f7ea858eaa808ea7de77e47ea82aea8f7eaa8a29e77e47ea897ea2de648ea8c9ea48e77e47e27ea49eb7e27ea8e7ea8d7ea8d7e37ea837ea8d7ea8a2de82ca02de1ca8c9ea7deb8ea4de49eaaa897ea2defce67ea5ee807ea77e47e67e07eaf8e38e67ea18ea7e07ea837ea7de0c07e),([w0,w7,w2,w3,w1,w4,w5,w86,w6],0xa808ea858eaa808eaa8a8f7ea7de17e57ea82aea9ae17e57ea897eafce648ea8f6ead8e48e98e27eab7e17e57e27ea8e7ea8e7ea8f6e37ea837ea8d7ea8afce82ca0fce5afce1c4cafce598ea0de49eaaa897eafce67e07ea8f6ea0be98e67e07ea17e67e57ea18ea7e07ea837eafce0c07e),([w0,w16,w2,w3,w1,w4,w5,w10],0xa82f6ea297ea8f6ea29a8e6ea08de77e47e17ea0227ea8f6ea6fea9e77e47e27ea02deb7e17e27eaa82f6ea0247ea2a209eaa8e6ea08de9cb8eaa02de7cc7eaa0207ea8f6ea8debde77e47e67e07ea6de28e67eaceefde18ea7e07ea0207ea06de6c67e),([w0,w14,w2,w3,w1,w4,w5,w84,w6],0xa897ea858eaa808ea0de53a8f6ea8f7ea0de17e57ea8c9ead8e47e17e57ea897eaa8a0ded9e47ea8aeb7e17e57ea8e7ea8e7ea887e37ea8a887ea837ea0de82ca0de63a0de1c4caa0de29ea0de6b7eaa897eadde0dea7e07ea8f6eaa8e67e07ea17e67e57ea8aeb7ea7e07ea837ea0de0c07e),([w0,w14,w2,w3,w1,w4,w5,w42,w6],0xa8f7ea858eaa808ea0de53a82aea8f7eaa8a29ed8e47ea897ea0de48e27ea8c9ea0de48e27ea49eb7e27ea8e7ea887ea887e37ea8a887ea837ea0de82ca0de1c3a82aeaa0de29ea0dec7eaa897ea0de67eaade807eaa8e67e07eaf8e38e67ea18ea7e07ea837ea0de0c07e),([w0,w2,w3,w83,w4,w5,w6],0xabc2a25a85abc8c9a41c4c9e6ea5957ea297ea8f6ea577ea06957e27ea209ea287ea287ea287ea2d7ea1299ea8f6ea5b8ea1717e67ea01a7e27e07ea289e),([w0,w2,w183,w3,w1,w4,w5,w6],0xa3c4a3c08ea43a3cf7ea49e6ea929ea3c97ea4e6ea3d8ea949ea5c3a1c3aaaa03ce7ea4f6ea377ea957ea7de0de39e87e37ea23a3c1a1467ea13a957ea1a7ea73a107e),([w0,w2,w11,w3,w196,w1,w4,w5,w6],0xac8e58ea3e8ea398ea19ef7ea38ef6ee6eaede317ea00e1d08eacde9de6ea377ea06eecde57eacdeaae97ead9ef6ee6eacde1aeab9e17e57ea6539eabc3acde3f6eaa2de317eaaa0cde97eaadef9ef6ee6ea377ea0def9e17e57eaaf9e39ea3acde97e99eaf6ee6e67e07ea377ea17e67e57ea3de78e07eadde48ea7ea3de307ea3de67e07e)]
noncomputable def mtop_G9x15:=[([w0,w7,w2,w3,w1,w4,w54,w5,w6],0xac8e58eafce297eafcef6ee6eae8e08ea98ef6ee6eaa19ef7ea38ef6ee6ea5eef8e57eaa8e77e17e57eafce97e27eab7ef6ee6e27ea0fce6aa8e48e77e27eab7e17e57e27ea5dee7ead7ef6ee6e37ea1de2d7e37eaa8ed7e77e37ead7e17e57e37ea88ec7eafce52e97ea0c1c9ea0fce5afce577ea4de49eaaafce97e07ea68ef6ee6eaafaea8ea3ae17e57ea68e18e07ea68ed7e07e37eafce707e),([w0,w2,w38,w1,w4,w5,w6],0xa0cc8ea577ea0c5ab1e1f7e57ea0ce6ea1557eafd97ea0cf6ea577ea0117e57e27ea0fde7ea0ce6ea5a8ea0117e87e57ea0287e27e37ea707ea7a7ea7a7ea707ea7a7ea707e),([w0,w2,w3,w24,w1,w26,w4,w5,w6],0xa3c4a3c08ea4e6ea3cf7ea4f6ea53d8e77ea3cf7ea49e6ea929eaaf4e9a42aeaaaa3c97ea4e6ead8e48e77e27ea0deb7e27ea949ea2de927eabdee7ea4f6ead8e89e77eaa9a29ac7e87e37ea3c1a1467ea167ea107ea957ea13aea1a7ea107e),([w0,w2,w3,w24,w1,w413,w4,w5,w6],0xa3c4a3c08ea43abde3cd1ea4f6ea377ea3cf7ea49e6ea929ea957eabc3a42aeaaaa3c97ea4e6ea3d8ea7de0deb7e27ea949ea2de327eabde6bea4f6ea377eaa957ea3a0de89ec7ea3c1a1467ea13a107ea957ea13aea1a7ea107e),([w8,w0,w2,w3,w1,w40,w4,w5,w6],0xac8e58eae8e08ea1f6ee6e47ea40e97ea4de0ce6ea9defce77e47ea40ef7ea4def6ee6ea4ee28e77e47eaa40e97ea1f6ee6e27ea0fe77e27ea4de76a04de27eafdee7eaf6ee6e87e37ead7e77e47e37eafded7e37eafde87eac7e87e37ea40e97ea68ef6ee6ea68e77e47ea7ea7668ea7ea28e68ea7ea7ae18eafde87e37ea40e97ea4def6ee6ea0fea8eaa128eaa7de2de87e37ea),([w12,w0,w2,w3,w24,w1,w5,w6],0xa1e6ea119ea1e6e57ea369ea30beaa85e97ea1e6ea149ea347ea0bdee7e97ea1f6ea157ea3b8ea7de0dec7e87e37ea167ea1f6e67ea167ea73a1a7ea178ea3e8ea43a39aea739a3d8ea377ea),([w0,w2,w3,w1,w4,w27,w5,w67,w6],0xac1e91e58eac8e58eaaadebc2a05de7de5a1c4cc9ea69e08ea53b8ea2aed8e47eaa19ef7ea0de17e57ead0ee6eaade417ead8e47e17e57eaade97e27eafce6c7eac9eb7e27eaaade1aeab7e17e57e27eacde59eaad0ea5de88eab8e4ae37ea5ae17e57ea88ec7eacde97e99ea0fce78e07eaade67e07ea00ca7e07eaa8e67e07ea17e67e57ea18ea7e07ea5ae67e07e37e),([w8,w0,w2,w18,w1,w4,w5,w6],0xa1e6ea82e08ea1e6ea119ea1e6e57ea129ea17bea1c9ea127eaa082ee7ea1f6ea9defded7e77e47e37ea157ea1c7ea1a7ea1f6ea7ea1a7ea168e57ea1727ea0137ea82e97ea1e6ea4eea8e48eb7ea01b9ea17afde39e87e37ea),([w0,w2,w3,w60,w1,w4,w5,w10],0xa42e0ca42e97eacde98ef6ee6ea42e1acee38ef6ee6eaedebde77e47e17e57ea042e7cabd7ca07ca07cf8ea7c18ea7c18ea7ca9ea7cb7eaaa1de59ee7ef6ee6eacde09ee7e77e47eacee09ee7e17e57ea07c59ea7c18ea6c07ea6c67ea6c67ea6c07eaa7c18ea6c07e),([w12,w0,w2,w3,w353,w1,w4,w5,w6],0xac8e58ea369ea30bea19ef7ea38ef6ee6ea347eafceed97ea0c1f6ee6ea347ea0de17e57eafce97e18eab7ef6ee6e18ea347eab7e17e18e57eaa3dee7eaf6ee6e87e37ea3b8ea17e87e57ea7de0de87e37ea0de18e87eafce99ea6aef6ee6ea3a8ea17e67e57ea75a7e67ea18ea7e67ea78e67e87e37eafce08eafce3f6eaa0de28eaa3a0ee3d7ea),([w12,w0,w2,w3,w1,w41,w4,w5,w6],0xac8e58ea369ea13f6eaed8df7ea0de0ce6ea347ea21ef7ea0def6ee6ea347eaa21e97ea1f6ee6e27ea347ea0de48e27ea0deb7e27ea8dee7eaf6ee6e87e37ea3b8ea8de87ea0de28e87eac7e87e37ea21e199ea6aef6ee6ea3a8ea7567ea28e67ea1a7e67e27ea78e67e87e37ea21e08ea13f6eaaa3a0de18ea8de3d7ea),([w0,w2,w3,w82,w4,w5,w6],0xa258ea208ea8f6ea2f7ea41c4c9e6ea05947e57ea26a86a648ea6957ea288ea287ea287ea287ea6c7ea1299ea8f6ea0147e67e07ea1717e67ea6c7ea288e),([w0,w2,w3,w1,w17,w4,w5,w67,w6],0xa3c497ea4e6eaae8e08ea0de447ea4e6ea2debc2a02de4a4d4aade77e47ea479ea449e17ea4e6e17ea417eaa2de97e27ea2de627ea4e6eab9e77e47e27eaa4a2de59eaa4da4ae77e47e37ea2de24aea449ea88ec7ea107ea1478ea1467ea167ea168ea167ea1a7ea107e),([w0,w2,w3,w1,w31,w26,w4,w5,w6],0xa1e6eae8e08ea1e6ea90eb0ef7ea1f6ea0ded8e47ea12a55e1e6ea00de1a0de780ea119ea1e6e57ea0de147eaaa0de97e27ea1e6ea48e77e47e27ea4defceb7e27ea02de1a0de127ea6dee7ea1f6ea89e77e47eaa06de1a1ac7e87e37ea167ea1f6e67ea167ea178eaa167ea1a7ea178e),([w0,w2,w3,w375,w1,w4,w5,w6],0xa0c1ca2c97ea0c1ca2c9a1c9a917ea5c9a1c9a59aaa6e2ca0c1ca0de48e77e47e27ea917ea69a2c97ea0c1ca0de2ded7e77e47e37ea9e9ea29a2dec7e87e37ea707ea767ea767ea79a4c9a768ea707e),([w0,w2,w11,w3,w1,w50,w4,w5,w6],0xac8e58ea3e8ea398ea00e1df7ea0de9de6ea0de65a79ef7eabaef6ee6ea0de317eaaf1e97ead9ef6ee6ea0de1aea65b9ea4beb9eaf1e08ea0de3f6eaaa3aa7eee7eaf6ee6e87e37ea377ea6eefce87eae9e87ea39e87e37ea2def9eaf1e97eaf6ee6e67e07ea377ea0de67ea28e67ea6eea7e07ea4de307ea67e87e07e37e)]
noncomputable def mtop_G9x16:=[([w8,w0,w2,w3,w1,w4,w213,w5,w6],0xac8e58ea73e97ea0c1f6ee6ea73e08ead8ea8ef6ee6eaa19ef7ea38ef6ee6ea9de117e57ead8ea8e17e57ea73e97ea8aef6ee6eafce76a0fce27ea4ee57e27eaddee7eaf6ee6e87e37eadde87e37eafdea8ed7e37ea17e87e57eac7e87e37ea73e97ea68ef6ee6ea7668ea7eaa8e68ea7ea68e17ea7e57ea7ae18eadde87e37ea73e97eafcef6ee6eaafcea8ea0fe28eaadde87e37ea),([w0,w2,w3,w60,w1,w26,w4,w5,w6],0xa1e6eae8e08ea1e6ea0def7ea1f6ea0ded8e47ea119ea1e6e57ea129eaa12a1f6ee6ea00de1a00de6a1f8e57ea0de97e18ea1e6ea48e77e47e18ea4de6b7e18ea149eaaceee7ea1f6ea89e77e47eaa1a6de137ea39e87e37ea107ea167e07ea167ea107ea157e07eaa7ae18ea107e),([w0,w2,w3,w1,w30,w5,w6],0xa0cc8eacd38c08ea0cf6eacd1f7e57ea0ce6ea03928e47e57ea01e97ea0cf6ea06377e27ea0128e57e27ea001ee7ea0ce6ea023d7e47ea0128e87e57ea0c7e87e37ea767ea767ea767ea767ea7a7ea778e),([w0,w7,w16,w2,w3,w1,w4,w5,w6],0xa258ea208ea8f6ea2f7ea8e6ea2ee77e17ea297ea8f6ea48e77e47e27ea2deb7e27ea209ea82f6ea7de247ea2a2a2de5d2a8e6eaedeb8eaa71e6c7eaa2de62e2a8c9ea2eeb8ea4dee9eaaa2de69a297ea8f6ea77e47e67e07ea28e67ea18ea7e07ea6de207ea2defce67eafde107e),([w0,w2,w3,w82,w1,w4,w5,w6],0xa42a208ea84a2f7ea49e6ea0947ea5c9a1c9a59aa26a86a648ea69a69a288ea287ea287ea29a29a6c7ea12a84a167ea167ea79a1a7ea107e),([w0,w2,w3,w138,w1,w4,w5,w6],0xa0c4a0dee8e08ea0c4a9acea0ce6ea929ea5c9a1c9a59aa618ea0c6a648ea69a69a02dee7e97ea0c4a0de2ded7e77e47e37ea9f8ea29a618ea707ea767ea767ea79a79a618ea707e),([w44,w0,w7,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57eafce97e27eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1dee7ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7ea0fce97eafcec9eafceb8ea7de49eaaafce97e07eaf6ee6ea7e07ea77e47ea7e07ea17ea7e57e07ea18ea7e07ead7ea7e07e37eafce0aeafce5d2a0fce8a0fce47ea02defce57eaaaa),([w0,w7,w2,w18,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea29e77e47ea6b7ea648ea648ea6a5d2f7ea2dec9ea7de77e47eaaa2dee7ead7ef6ee6e37ead7e77e47e37ea2ded7e37ea6a71e288ea2dec0e97ea4de4c9ea7deb8ea4de49eaa4de71e2aa2de97e07eaf6ee6e67e07ea77e47e67e07eaf8e67e57ea5ee6a7eafce67ead7e67e07e37ea7de107e),([w0,w14,w2,w18,w3,w1,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea19ef7ea38ef6ee6ea29ed8e47ea0deb7e97ea48eb7ef6ee6ea0de48e47ea49eb9ea61e2f7ea0dec9ea53d8e47eaaa9dee7eaf6ee6e87e37eab8e89ea9de87ea39e87e37ea0de237ea0de3cc0ea4de42aeaa0de29ea0de6b7ea00de3aa9de99eaf6ee6e67e07eaa8e67e07eaf8e67e57ea9dea7e07ea0de67ea67e87e07e37ea0de107e),([w0,w2,w18,w3,w361,w1,w4,w5,w6],0xa3c4a3c08ea4e6ea3cf7ea49e6ea929ea3cf7ea4f6ea0ded8e47ea957ea3c97ea4e6ea48eb7e77e47ea49eb9ea4de639eabc9a4c9ea0de947eaaaa2de88ea4f6ea2de77e87ea957eaa39e88ea9a3c1a1467ea167ea957ea107ea1a7ea167ea107e),([w8,w0,w2,w130,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57ea1de97e27ea8aef6ee6eadde77e27eafde57e27ea1defc97ea1ded6ee6ea4defce77e47eafce117e57ea76c7ea01de87ea5aef6ee6eaf9e77e47e87ea17e87e57eaf9ec7eaa1de97ea7ea68ef6ee6ea68e77e47ea7ea68e17ea7e57ea7ae18ea1de76a1de2bea1de297ea1def6ee6eaddea8ea2de28eaaa1def9ea),([w8,w0,w2,w3,w1,w4,w15,w5,w6],0xac8e58eadcfcf7eaede0ce6ea69e08ea1f6ee6e47eaa79ef7ea29ef6ee6e17eaa129eaede97e27ea1f6ee6e27ea0ede6a0ede27ea129e17e27eaedee7eaf6ee6e87e37ea9defce87eab8ed7e37ea29e17e87eac7e87e37eaede97ea7ea68ef6ee6ea03de0de7a168e47ea7ea28e68ea7ea7ae18eaede87e37eaedee0e97ea3d4f6ee6ea09de0defce5a53a8ea0de28eaa8de7de87e37ea),([w0,w93,w2,w3,w1,w4,w5,w6],0xa0cc8ea5dee8e08ea0cf6ea6de19ef7ea0ce6eaede147e17e57ea627ea0c6a648ea1657ea01de59e97ea0ce6ea5de89e77e47ea6de117e57e37ea627ea01de5c8c97ea0cc9ea5de5377e47ea06de917e57ea627eaa707ea767ea767ea707ea627ea707ea707e),([w12,w0,w2,w132,w3,w1,w4,w5,w6],0xac8e58ea369ea30bea19ef7ea38ef6ee6ea347ea0ee97e27eab7ef6ee6e27ea347eab7e17e57e27eaed8d08ea0ee0ce6ea3b8eafce117e57ea0defce18ea5de09ea4aef6ee6ea3b8ea3be17e57eaf9ec7eaa0ee99ea6aef6ee6ea3a8ea17e67e57ea18ea7e67ea7578e67ea8ce78e67ea0ee08ea0ee3f6eaa8de28ea0ee18eaa3a),([w0,w128,w2,w3,w1,w4,w5,w6],0xa0cc8ea547ea0c5a65ef7ea0ce6ea1557ea65e97ea0cf6ea577eacee117e57e27ea01de59e97ea0ce6ea547ea6de117e57e37ea1de88ec7ea01de5c8c97ea0c2aea547ea06de917e57ea01de6c7eaa707ea0c7e6ea547ea707ea768ea707ea707e),([w0,w29,w2,w3,w1,w4,w5,w6],0xa0c1ca82ca0c1ca82ca0c1ca7fe447e17e57ea82ca0c1ca0fee48e77e47e27ea9fe417e57e27ea2c97ea0c1ca0847ea8417ea0827ea82ca0c1ca5de5377e47ea06de917e57ea01de639eaa87a87a778ea707ea768ea707ea8),([w0,w16,w2,w18,w3,w4,w5,w6],0xa3c4a3c08ea4e6ea3c97ea4e6ea4ee48eb7e77e47ea3cf7ea4c9ea917eaa03c09ea4f6ea9de2ded7e77e47e87ea2de39ed7e87ea29a919ea49e6ea929ea69a6957eaa3c1a1467ea167ea1a7ea167ea107ea957e),([w0,w2,w185,w3,w1,w4,w5,w6],0xa258ea208ea8f6ea2f7ea8e6ea0de29e77e47ea297ea8f6ea0de48eb7e77e47ea4de49eb9ea2f7ea8c9ea0de5377e47ea4de20e649eaa2e7ea287ea237ea287ea237ea237ea297ea8f6ea0de4de77e47e67e07ea4def8e67e57ea04deb7ea7e07ea04de767e07ea237e)]
noncomputable def mtop_G9x17:=[([w0,w7,w2,w3,w1,w53,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea5d2f7ea2de8e6ea7de77e47eae9ef7eae9e49ef6ee6eae9e49e77e47eaa20e97eab7ef6ee6e27ea48e77e47e27ea26b7e27ea49eb7e27ea2dee7ead7ef6ee6e37ead7e77e47e37ea26d7e37eae9ed7e37ea88ec7ea02de97ea2dec9ea7deb8eaa4de49eaaa20e97eaf6ee6e67e07ea77e47e67e07ea5ee67e07eafce49e67ea18ea7e07ead7e67e07e37ea7de4de67e07e),([w0,w2,w18,w3,w1,w26,w4,w5,w6],0xa3c4a3c08ea4e6ea3cf7ea4f6ea0ded8e47ea3cf7ea49e6ea929eaa3c97ea4e6ea48eb7e77e47ea4de639ea49eb9ea3cf7ea4c9ea0de947eaaaa2dee7ea4f6ea89e77e47eaa9a39e87e37ea29a3c1a1467ea167ea107ea957ea1a7ea167ea107e),([w0,w2,w3,w24,w1,w4,w5,w10],0xad1e97ead1e3a8de98ef6ee6ead1e9abde3c38ee6ea9c9aead1e3abde82c2aeaaa0d1e27ea4eeb7ef6ee6e27ea4eed8ea9e77e27ea7ee3c49e27ea04ee7cb7e27eaabde59ee7ef6ee6ea8ded8e09ee7e77ea0bde09ee7e57ea0bde26bea2ee8de88ec7ea0d1e07eabdef6ee6e67e07ea08de9c77e67eabdef8e67e57ea0bde6c3aea4eebde18ea7e07eabde59ee7e67e07e),([w0,w2,w3,w1,w43,w4,w5,w6],0xa80e58ea80e08ea0de98ef6ee6ea80ef7ea0de1c4cf6ee6ea0de53d8e47ea80ef7ea0de38ef6ee6ea00de77e47e57eaa80e97ea0deb7ef6ee6e27ea0de48e77e47e27ea00de6b7e27ea00deb7e57e27ea080ee7ea6def6ee6e87e37ea8de89e77e47ea06de7237ea06de87e57ea7de0dec7e87e37ea80e97ea6def6ee6e67e07eabde0de77e47e67e07ea6deb0e267e07ea0deeae67ea2fe18ea7e07ea6de67e87e07e37e),([w9,w0,w2,w3,w1,w43,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea22df7ea6def6ee6ea2eed8e47ea19ef7ea38ef6ee6eaede77e47e57eaa80e97eab7ef6ee6e27ea48e77e47e27ea9deb7e27ea3deb7e57e27ea6de59ea6def6e37ea89e77e47ea6de72a06de37ea88ec7ea80e97ea78ef6ee6e07ea78e77e47e07ea7278eaeae78ea9ee18e07ea0aecaea06de97ea06dee6eaffe77e47eaa0deeaea7de0de39eaa),([w9,w0,w2,w3,w24,w1,w4,w5,w6],0xa1e6eae8e08ea1e6ea119ea1e6e57ea129ea12da12aeaaabde97e27ea1e6ead8e48e77e27ea149ea1de127eabde59ea1f6ead8e89e77ea157ea12a88ec7ea107ea1e6e07ea178ea157e07ea1707ea4ee127ea1abded1e97ea1e6ea53d8e77ea157ea0bde3a7de0de39eaa),([w0,w2,w3,w1,w4,w54,w5,w10],0xa52e0ca052e9cabd9ca9ca8ea9c77eaa52e1abde38ef6ee6ea09cf8ea9c77ea052e27ea000fb7ef6ee6e27ea09ca9c77eabde3deb7e17e57e27eaa5de59ee7ef6ee6ea09c59ea9ca8eabde09ee7e17e57ea3de88ec7ea6c07ea6c68eaa9ca8ea6c07ea6c68ea6c07e),([w0,w2,w3,w104,w1,w4,w5,w6],0xa0c4a577ea0c5a9acea0ce6ea59a5c9a1c9a59aa66e97ea0c4a577ea949ea69a0bdee7e97ea0c4a5a8ea9f8ea29a5ee0dec7e87e37ea707ea767ea767ea79a79a768ea707e),([w0,w14,w2,w3,w1,w46,w4,w5,w6],0xac8e58ea369ea3d8ea61e2f7ea0de8e6ea347eae9ef7eae9e29ef6ee6ea347eaa11e97eab7ef6ee6e27ea347ea0deb7e27eae9e29eb7e27ea8dee7eaf6ee6e87e37eab8e89ea2587eae9e87eac7e87e37ea011e3a0de2aeaaa3a0dec7eaa11e97eaf6ee6e67e07ea3a8ea0de67ea0de67ea18ea7e07ea67e87e07e37ea8ee368e),([w0,w2,w3,w83,w1,w4,w5,w6],0xabc2a25a85abc9a49e6ea59a5c9a1c9a59aabc2a84a577ea0927ea69a209ea287ea287ea29a29a2d7eabc2a84a167ea167ea79a1a7ea107e),([w0,w2,w11,w3,w1,w4,w5,w67,w6],0xa00e1d58eac8e58eaae8e08eaade53a2ae98ea19ef7ea0de17e57ea9de6eaade17e57eaadeaae97eafce639eac9ed9eaade1aeab9e17e57eabc208eaaee1de1c3aade1c4caa2de417e57eaacde59eaa9daade77e37ea5ae17e57ea39e88eaade237eacde97e99eabfe78e07eaade67e07eaade77e67ea17e67e57eadde48ea7ea1de0c67e07ea5ae67e07e37e),([w0,w2,w340,w3,w1,w4,w5,w6],0xa21cabc2a81cabc2a81ca7de447e17e57eabc2a81cafce48e77e47e27ea2de417e57e27eabc2a81cafce53b8ea02de949eaa22c37ea2d7ea237ea4217ea237ea237eabc2a81cafce147e67e07ea117e67e57eafce1a7e27e07ea0fce7a7e07ea237e),([w0,w2,w3,w199,w1,w4,w5,w6],0xa3c4a3c5a547ea3cf7ea49e6ea59a5c9a1c9a59aa3c6a627ea577ea69a69a03ce7ea4f6ea547ea957ea29a627ea3c1a1467ea167ea957ea79a627ea107e),([w0,w2,w3,w200,w1,w4,w5,w6],0xa3c1ca3c2ca1cc9ea2c9a1c9a0947ea5c9a1c9a59aa3c6a648ea648ea69a4c9a3c2ca1cf6ea0de2ded7e77e47e37ea957ea29a6b7ea3c2ca11c67ea167ea957ea79a1a7ea107e),([w0,w2,w3,w24,w1,w4,w5,w221],0xa3c4a3c5a43a3cf7ea49e6ea929eaa2c3aaa3c97ea4e6ea3d8ea949ea0327ea3cd1ea4f6ea377ea957eabc3a7de0dec7e87e37ea3c1a1467ea13a957ea13aea1a7ea107e),([w0,w2,w3,w201,w1,w4,w5,w6],0xa3c1ca3c5a577ea2c9a1c9a59a5c9a1c9a4c9aa3c2ca1c2aea577ea0927ea69a3c2ca1cf6ea5d8ea957ea29a7de0dec7e87e37ea3c2ca11c67ea167ea957ea79a1a7ea107e)]
noncomputable def mtop_G9x18:=[([w20,w0,w2,w3,w1,w26,w4,w5,w6],0xa4e6eae8e08ea4e6ea60eddf7ea4f6ea0ded8e47ea9e9ea49e6ea929eaa2de97e27ea4e6ea48e77e47e27ea2deb7e27ea949ea2dee7ea4f6ea89e77e47eaa9ac7e87e37ea107ea1467ea167ea107ea167ea168ea107ea2def7ea049a0dea8eaaa2de18ea29a),([w12,w0,w2,w3,w1,w17,w4,w5,w6],0xac8e58ea69e08ea1f6ee6e47ea0deed97ea0de0ce6ea0de53a79ef7ea49ef6ee6e17ea149e47e17eaa0de97e27ea1f6ee6e27ea0deb9e27eaa49eb9ea3dee7eaf6ee6e87e37eab8ed7e37ea3ded7e37ea49e17e87eac7e87e37ea3de99ea6aef6ee6eafaea8ea03de7a28e67ea1a7e67e27ea78e67e87e37ea02ea0e08ea4d4f6ee6eaa0de63a0de28ea4de618ea0de2ded7e37ea),([w0,w2,w3,w1,w17,w4,w15,w5,w6],0xac8e58ea3ca0ef7ea0de4de6ea69e08ea4f6ee6e47eaa0dee0e97ea0de3de6ea00de5a00de5a79ef7ea9baee6eaa4be9aeaa0de97e27ea4f6ee6e27ea4de6b9ea0deb9e27eaa4beb9ea7eee7eaf6ee6e87e37ea9de4de87eab8ed7e37ea2ee0ded7e37eae9e87eac7e87e37ea0fe99eaf6ee6e67e07ea0de67ea147e67e07eaede168e07ea28e67ea1a7e27e07ea67e87e07e37e),([w0,w2,w3,w1,w31,w4,w5,w10],0xa90e0ca90e97ea8de98ef6ee6ea090e6cabd6ca06ca90e1a6de38ef6ee6ea8de28e77e47e57eaa090e27ea9eeb7ef6ee6e27ea7eea9e77e47e27ea06ca9ee28eb7e57e27eaa6de59ee7ef6ee6ea8de09ee7e77e47ea06ca6de28e09ee7e57ea8de6de88ec7ea090e6ca6c67ea6c67eaa6c67ea6ca7ea6c78e),([w0,w2,w22,w1,w4,w5,w6],0xa0cc8ea0d50e08ea0cf6ea0d1f7e57ea0ce6ea0128e47e57ea64e97ea0cf6ea05377e47ea0128e57e27ea00d50ee7e97ea0ce6ea0d7e77e47e37ea0128e87e57ea0287e27e37ea767ea767ea767ea767ea7a7ea778e)]
noncomputable def mtop_G9x19:=[([w63,w8,w0,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57ea81e97ea8aef6ee6eafce77e27ea4de57e27ea1dee7eaf6ee6e87e37ead7e77e47e37ea17e87e57eac7e87e37ea81e97ea68ef6ee6ea68e77e47ea7ea68e17ea7e57ea7ae18ea1de87e37ea81e97eafcef6ee6eafcea8ea4de28eaa1de87e37eaadcfc08ea0c1f6ee6eaa4de28eaa1def9eaa),([w12,w0,w2,w3,w35,w1,w4,w5,w6],0xac8e58ea69e08ea0bef6ee6ea19ef7ea38ef6ee6ea0de17e57ea0deed97ea0de0ce6ea0de53a00de57ea0dec7e97ead9ef6ee6ea0de39e47ea39ec7e17e57eaa3de88ea88ef6ee6e87eab8ef9e87ea17e87e57eaa88ec7ea3de99ea6aef6ee6eafaea8ea17e67e57ea05de0de7a39ec7ea7e67ea78e88e67e87ea0de08ea0def6ee6eaa0de28ea0de63a0de6c7ea0de287ea),([w8,w12,w0,w2,w3,w1,w4,w5,w6],0xa0cc8ea69e08ea0cf6ea19ef7ea0ce6ea147e17e57eafce97e27ea0cf6ea0fce27ea117e57e27ea3dee7ea0ce6eab8ed7e37ea17e87e57eac7e87e37ea7a7ea7a7ea7a0de717ea7a3de737eadcfc08ea0cf6eaa0fe28ea81e618ea3ded7e37eaafceed97ea0cf6ea53a8ea0de28eaa5de87e37eaa81e653),([w0,w14,w2,w3,w60,w1,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea19ef7ea38ef6ee6ead8e47e17e57ea0de297ea0def6ee6ea0de53a0def8e57ea0de97e18eab7ef6ee6e18ea0de48e18eab7e17e18e57eaacdee7eaf6ee6e87e37eab8e89ea17e87e57ea5de287e37ea39e87e37ea0de42e97ea0c12aeaa0de29ea0de63a0de618eaacde97e99eaf6ee6e67e07eaa8e67e07ea17e67e57eaa7ae18ea67e87e07e37ea0de707e),([w9,w0,w2,w3,w1,w4,w5,w84,w6],0xa12a1f6eaae8e08ea3de177ea1c9ea119ea117e57ea138ea117ea1deb7e97eaac9ed9ead9eb7e77e47ea117ea1de59ea01de1a1f6ea89e77e47ea157ead9eb7e88ea107ea017a178e07ea178ea157e07ea1de18aea1a1de2c97ea01de1a1f6ea0ee0de77e47ea157eafce6d9eb7eaa),([w9,w0,w2,w3,w1,w4,w5,w42,w6],0xa12a1e6eaae8e08eacfe177ea1e6ea1bbeaa138ea129eabde97e27eadfe148ea1e6ea48e77e47e27ea149ea6de59ea06de1a16da89e77e47ea138ea88ec7ea107ea178ea1e6e07ea178ea138e07eafde127ea1a6de2c97ea06de1a1e6eaaee77e47ea138ea7de0de39eaa),([w9,w0,w2,w3,w1,w4,w5,w86,w6],0xa12a1f6eaa9ce08eaa2ae98ea119ea117e57ea138ea117ea2ee97e27ea3de148ea12aead8e48e98e27ea117ea5de59ea05de1a1f6ead8e89e98ea157ea88ec7ea107ea1778ea178e07ea178ea157e07eadde127ea1a5de2c97ea05de1a1f6ea53d8e98ea157ea0defce39eaa)]
noncomputable def mtop_G9x20:=[([w0,w7,w2,w3,w1,w4,w5,w66,w6],0xafce297eafce58eaae8e08eafce77e47ea14ef6ea19ef7ea2defce17e57ea5ee38ea77e47e17e57eafce97e27eafce627ea14ef6ea48e77e47e27eab7e17e57e27ea1dee7ea01de2accd7ef6e37ead7e77e47e37ead7e17e57e37ea88ec7eafce2c97ea0fce7afce1c4cafceb8ea4de49eaaafce97e07eaa14ea6ae77e47eadae17e57ea68e18e07ea68ed7e07e37eafce707e),([w0,w14,w2,w3,w1,w4,w5,w66,w6],0xa897ea858eaa808ea53a8ea8f6ea8f7ea0de17e57eaade38ead8e47e17e57ea897ea7de0de18ea8f6eaade48e27eab7e17e57e27ea8e7ea05de2a887e37ea8a887ea837ea5de82ca5de73a5de1c4caaade29eafcec7eaa897eaa8a6aea8eadae17e57ea68e18e07ea837ea5de707e),([w0,w71,w2,w3,w1,w4,w5,w6],0xa10e58ea3e8ea398ea10ef7ea4de38ef6ee6ea347ea10e97eafceb7ef6ee6e27ea347ea4deb7e17e57e27ea010ee7ea1def6ee6e87e37ea377ea2de17e87e57ea1dec7e87e37ea5c3a1c3aa03e9eaaa10e97eafcef6ee6e67e07ea377ea4de17e67e57eafce18ea7e07ea1de67e87e07e37ea73),([w0,w7,w2,w3,w1,w4,w5,w10],0xa82f6ea297ea8f6ea297ea8e6ea2ee77e47e17e57eaa2e2a8f6eacdea9e77e47e27ea2deb7e17e57e27eaa82f6ea2e7ea209ea2aa8c9ea05de9cb8ea02de49eaaa0207ea8f6ea5de77e47e67e07ea6de17e67e57ea1de18ea7e07ea259ea01de6c67e07e),([w0,w16,w14,w2,w3,w1,w4,w5,w6],0xa258ea208ea8f6ea2f7ea8e6ea8ded8e17ea297ea8f6ea9de48e27ea9deb7e27ea0287ea287ea2a2a7de227ea8de62e2a82aeaadeee9ea9dec7eaa8de61e2a8e6ea53b8eaa0dec7eaa8de53a297ea8f6eaa8e67e07ea28e67ea18ea7e07ea9de207ea8de107ea5de0de67e),([w0,w14,w2,w3,w1,w4,w5,w10],0xa82f6ea23a8f6ea297ea8e6ea8ded8e47e17e57ea0227ea8f6ea0cdea9e47e27ea9deb7e17e57e27eaa82f6ea2a0217ea2e7eaa82aeaa08de29ea0cde7cc7eaa0207ea8f6ea5dea8e67e07ea8de3de17e67e57eaddecde18ea7e07ea259ea05de6c68e07e),([w0,w72,w2,w3,w1,w4,w5,w6],0xad2e58ead2e08ea2ee2de98ef6ee6ead2ef7ea2de49ef6ee6e17ea2ee49e77e47e17ea627ea627ea648ea6b7ea0d2e09ea2de4aef6ee6ea03ded7e77e47ea2de49e3be17ea627ea0d2e5ca2de1c4cf6ee6ea3de53b8ea2de20e249e17ea627eaad2e97ea6def6ee6e67e07ea3de77e47e67e07ea6de28e67ea627ea06ded7e67e07ea06de767e07e),([w0,w73,w2,w3,w1,w4,w5,w6],0xa43e58ea547ea547ea43ef7ea7de38ef6ee6ea5d8ea627ea627ea648ea6b7ea043ee7ea5dee7ef6ee6e37ea547ea09de17e57e37ea627ea043e5ca7de1c4cc9ea547ea07de949ea627eaa43e97ea5def6ee6e67e07ea547ea3de7de17e67e57ea627ea5dee7e67e07e37ea05de767e07e),([w9,w0,w7,w2,w3,w1,w4,w5,w6],0xa258ea208ea98ef6ee6ea2f7ea38ef6ee6ea77e47e17e57ea297eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea259eafce2f6ea237ea6de217ea2a1de22da16dc9ea5deb8ea6de49eaaa297ea78ef6ee6e07ea78e77e47e07ea78e17e57ea1de27e07ea2a7ec0aea1de5d2a01dee6ea0ee7de77e47ea7de2de17e57eafce639eaafce76eca),([w9,w0,w14,w2,w3,w1,w4,w5,w6],0xa258ea208ead8ef6ee6e47ea2f7ea38ef6ee6ead8e47e17e57ea297eab7ef6ee6e27ea3de48e27eab7e17e57e27ea259ea5de2f6ea2a9de217ea237ea5de22da16d2aeaa9de29ea3dec7eaa297ea78ef6ee6e07eaa8e78e07ea78e17e57eadde18e07ea2a7d70aea5de61e2a05dee6ea5de53a0de17e57ea7de0de39eaa7d753a),([w0,w92,w7,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea19ef7ea38ef6ee6ea77e47e17e57ea71e97eab7ef6ee6e27ea48e77e47e27eab7e17e57e27ea1dee7ead7ef6ee6e37ead7e77e47e37ead7e17e57e37ea88ec7ea0fce97eafce4e6eafceb8ea4de49eaaafce5d2afcec9eafceb8eaaaaa71e97eaf6ee6e67e07ea77e47e67e07ea17e67e57ea18ea7e07ead7e67e07e37eafce107eafce67e),([w0,w7,w2,w3,w1,w4,w5,w61],0xa85de6ea5d97eafce98ef6ee6ea5d97ea2de38ef6ee6ea7de77e47e17e57eaa2ea87cb7ee6eafce48e77e47e27ea2deb7e17e57e27ea5d6a82d7ef6e37ea7de2d7e47e37ea2de2d7e17e37ea288eaafce82cc9ea0fceb8ea02de49eaaa05d07eafcef6ee6e67e07eafce77e47e67e07ea2defce17e67e57eafce18ea7e07ea1ded7e67e07e37ea0fce67e07e),([w0,w2,w3,w45,w1,w5,w6],0xa258ea2f7ea8e6ea208ea8f6ea03947e17e57ea26a86a648ea6377ea2e7ea287ea287ea237ea237ea297ea8f6ea017e67e57ea07347e07ea6c7ea237e),([w0,w2,w3,w35,w1,w4,w15,w5,w6],0xac8e58ea44e2f7ea0de8e6ea69e08ea9aef6ee6e47eaa79ef7ea29ef6ee6e17eaa9ae29ea0dee0e97ea0de3de6ea00de5a00de5a00de17ea0dec7e97ead9ef6ee6ea1de639ec7ea0de39e47ea29e39ec7e17eaa8de88ea88ef6ee6e87ea8de87eab8ef9e87ea29e17e87eaa88ec7ea8de97e07eaf6ee6e67e07ea0de67eaa8e67e07ea28e67ea01fe0de07ea39ec7ea7e07ea88e67e87e07e),([w0,w14,w2,w3,w1,w4,w5,w110],0xa861ee6ea369ea3d8ea61e97ea0de38ef6ee6ea347ea061e27ea0deb7ef6ee6e27ea347ea0deb7e17e57e27ea61e5a82f6e87e37ea289ea8de217e87ea7de287e27e37eaa2c3aa0329ea03c7eaa061e07ea5def6ee6e67e07ea3a8ea0de17e67e57eadde0de18ea7e07ea5de287e07e37ea0368e),([w0,w52,w2,w3,w1,w4,w5,w6],0xaf2e58ea547ea547eaf2ef7ea8de29ef6ee6e17ea5d8eaf2e97ea9de8deb7ef6ee6e27ea0548ea9de29eb7e17e27ea0f2ea8de5aef6ee6ea547ea8de29e17e87ea09dec7e87ea0f2e5ca8de1c4cf6ee6ea547ea8de11e229e17ea09de6c7eaaf2e97eaafe8def6ee6e67e07ea547ea9de28e67ea9de18ea7e07ea09de67e87e07ea09de767e)]
noncomputable def mtop_G9x21:=[([w20,w0,w7,w2,w3,w1,w4,w5,w6],0xac8e58eae8e08ea98ef6ee6ea79ef7eaf8ef6ee6e17eaf8e77e47e17ea2de97e27eab7ef6ee6e27ea48e77e47e27eaf8eb7e17e27ea2dee7ead7ef6ee6e37ead7e77e47e37eaf8ed7e17e37ea88ec7ea2dedd97ea0c4c9eaaeeb8ea4de49eaaa2de97e07eaf6ee6e67e07ea77e47e67e07ea28e67ea68e18e07ead7e67e07e37ea5ee707ea5d2f7ea02dee6ea3dea8eaafce618ea2de237ea02de9a),([w20,w0,w14,w2,w3,w1,w4,w5,w6],0xac8e58ea69e08ead8ef6ee6e47ea79ef7eaf8ef6ee6e17ead8ef8e47e17ea0de97e27eab7ef6ee6e27ea0de48e27eaf8eb7e17e27ea3dee7eaf6ee6e87e37eab8e89eaf8e17e87eac7e87e37ea0dedd97ea0c42aeaa0de29ea0dec7eaa3de99eaf6ee6e67e07eaa8e67e07ea28e67ea68e18e07ea67e87e07e37ea0de707ea61e2f7ea00dee6ea53a8eaa0de18ea0de287ea00de3a),([w0,w29,w3,w1,w4,w5,w6],0xa0c1ca2c97ea0c1ca42c57ea0c1ca0447e17e57ea86e2ca0c1ca048e77e47e27ea0417e57e27ea2c97ea0c1ca0577e47e37ea0417e87e57ea0639e37ea707ea768ea778ea707ea768ea707e),([w0,w2,w3,w59,w1,w5,w6],0xa0cc8ea23ef7ea0ce6ea23e08ea0cf6ea03947e17e57ea618ea0c6a1657ea6377ea023ee7ea0ce6ea0117e87e57ea023d7e47ea618ea707ea767ea707ea767ea7a7ea707e),([w13,w0,w2,w3,w1,w4,w5],0xa82cf6ee6ea82cf6ee6ea077e47e17e57ea82cf6ee6ea0a9e77e47e27ea0b7e17e57e27ea82e7ef6e37ea0209e47e37ea0209e17e37ea0288e27ea82cf6ee6ea06c47e07ea06c17e57e07ea06c27e07ea13e2e7ea082c1ce6ea05377e47ea0f7e17e57ea06a9e27ea13ea)]
noncomputable def mtop_D9:=(BN (BN (BN (BN (BN (BL mtop_G9x0) (BL mtop_G9x1)) (BL mtop_G9x2)) (BN (BL mtop_G9x3) (BL mtop_G9x4))) (BN (BN (BL mtop_G9x5) (BL mtop_G9x6)) (BN (BL mtop_G9x7) (BN (BL mtop_G9x8) (BL mtop_G9x9))))) (BN (BN (BN (BL mtop_G9x10) (BL mtop_G9x11)) (BN (BN (BL mtop_G9x12) (BN (BL mtop_G9x13) (BL mtop_G9x14))) (BL mtop_G9x15))) (BN (BN (BL mtop_G9x16) (BN (BL mtop_G9x17) (BL mtop_G9x18))) (BN (BL mtop_G9x19) (BN (BL mtop_G9x20) (BL mtop_G9x21))))))
set_option maxHeartbeats 0 in theorem mtop_C9x0 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x0 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x1 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x1 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x2 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x2 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x3 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x3 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x4 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x4 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x5 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x5 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x6 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x6 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x7 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x7 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x8 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x8 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x9 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x9 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x10 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x10 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x11 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x11 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x12 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x12 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x13 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x13 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x14 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x14 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x15 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x15 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x16 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x16 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x17 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x17 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x18 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x18 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x19 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x19 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x20 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x20 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x21 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x21 = true := rfl
theorem mtop_I9 : LevelNT false mtop_T 9 mtop_D9 := (LN (LN (LN (LN (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x0) (LL mtop_B mtop_W mtop_I8 mtop_C9x1)) (LL mtop_B mtop_W mtop_I8 mtop_C9x2)) (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x3) (LL mtop_B mtop_W mtop_I8 mtop_C9x4))) (LN (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x5) (LL mtop_B mtop_W mtop_I8 mtop_C9x6)) (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x7) (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x8) (LL mtop_B mtop_W mtop_I8 mtop_C9x9))))) (LN (LN (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x10) (LL mtop_B mtop_W mtop_I8 mtop_C9x11)) (LN (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x12) (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x13) (LL mtop_B mtop_W mtop_I8 mtop_C9x14))) (LL mtop_B mtop_W mtop_I8 mtop_C9x15))) (LN (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x16) (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x17) (LL mtop_B mtop_W mtop_I8 mtop_C9x18))) (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x19) (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x20) (LL mtop_B mtop_W mtop_I8 mtop_C9x21))))))
noncomputable def mtop_G10x0:=[([w0,w2,w3,w1,w4,w5,w67,w6],0xa1c8ca1c4caabc2a01c47ea1c4cabc2a01c17ea1c4ca0447e17e57eabc2a01c27ea1c4ca048e77e47e27ea0417e57e27ea22c37eaa4ca237ea4217ea237eabc2a01c78ea1c4ca00c47e67e07ea0c417e67ea00ca7e27e07ea237e),([w0,w2,w11,w3,w1,w4,w5,w6],0xa9d1d58ee6ea53e8ea5398ea00ef7ea09d38ef6ee6ea05377e17ea00e97ea9d6d9ee6ea61aea06b9e57ea1d38c08ea01c4c3f6eaa0317e57eaa000ee7ea09df6ee6e37ea05377e37ea017e87e57ea0639e37ea023f9ea00e97ea09df6ee6e07ea05377e67ea017e67e57ea0648ea7ea07367e07ea067e87e07e37e),([w0,w2,w3,w1,w4,w47,w5,w6],0xabc2a58ca4c5a25a85aabc2a8e6ea05a577ea297ea8f6ea0548ea577ea0b7e17e57e27ea209ea82f6eaa289ea2d7ea2d7ea297ea8f6ea0578ea5b8ea017e67e57ea018ea7e07ea289e),([w0,w2,w3,w1,w4,w27,w5,w6],0xad0e91e58ee6ea58ca4c5a547ea547eaac1ef7ea0d0e38ef6ee6ea0557ea5d8ea627ea627eaa61aea6b7ea0c1ee7ea0d0ef6ee6e37ea0537ea547ea017e87e57ea627eac1e97ea0d0ef6ee6e07ea05a7ea547ea017e67e57ea627ea067e87e07e37e),([w0,w2,w3,w35,w1,w4,w5,w6],0xa258ea208ea8f6ea2f7ea8e6ea077e47e17e57ea68ca64ca06a06a26a86a639ea639eaa288ea287ea287ea287eaa6c7ea297ea8f6ea077e47e67e07ea017e67e57ea06a6c7ea288e),([w8,w0,w2,w3,w1,w4,w5,w6],0xa0cdc58ee6eadcfc08ea00c98ef6ee6eadcfcf7ea00c38ef6ee6ea077e47e17e57eaa4e97ea0c68aee6ea0677e27ea0657e27ea0dcfce7e97ea00cf6ee6e37ea0d7e77e47e37ea017e87e57ea06c7e37eaa4e97ea0c68ef6ee6ea0768e47ea7ea0768e17ea7ea618ea07a7e37eaa4e97ea00c1cf6ee6ea05a8ea028eaa0287e37ea),([w12,w0,w2,w3,w1,w4,w5,w6],0xa0c8d58ee6ea5369ea530beaed8df7ea00c38ef6ee6ea05347e57ea75e97ea00cb7ef6ee6ea05348e47ea0b7e17e57e27ea0ed8de7e97ea00cf6ee6e37ea53b8ea017e87e57ea0c7e87e37ea75e799ea0c6aef6ee6ea5a8ea0717e67ea07a7e67e27ea0778e67e37ea8d38c08ea01c4c3f6eaa0328ea06318ea023d7e37ea),([w0,w2,w3,w1,w17,w4,w5,w6],0xa4da0e58ee6ea02e08ea04d98ef6ee6ea68ca64ca0677ea02ef7ea04d49ef6ee6ea049e77e47e17eaa627ea627ea6b9eaa6b9ea002ee7ea04df6ee6e37ea0d7e77e47e37ea06d7ea049e17e87ea627ea02e97ea04df6ee6e07ea077e47e67e07ea0668ea028e67ea627ea067e87e07e37e),([w0,w2,w3,w1,w4,w15,w5,w6],0xa3de1e58ee6ea58ca4c5a547ea547eaae0ef7ea03d29ef6ee6eaa59aeae0e97ea03db7ef6ee6ea0548ea0548ea029eb7e17e27ea0e0ee7ea03df6ee6e37ea0587ea547ea029e17e87ea0c7e87e37eae0e97ea03df6ee6e07ea0567ea547ea028e67ea018ea7e07ea067e87e07e37e)]
noncomputable def mtop_G10x1:=[([w20,w0,w2,w3,w1,w4,w5,w6],0xa0c4c8ea60e08ea0c4f6ee6eadd9f7e17ea49f8ee6e17ea09f8e47e17ea60e97ea0c4f6ee6ea048e77e47e27ea09f8e17e27ea060ee7ea0c4f6ee6ea0d7e77e47e37ea09f8e17e87ea0c7e87e37ea60e799ea0c7e6e67e07ea0747e67e07ea767ea0768e27e07ea0767e07e37eadd8c9f7ea041c4c9a059a8eaa06918ea02987ea),([w0,w2,w3,w1,w4,w54,w5,w6],0xa0cc8ea58ca4c5a577ea0c5aa52e1f7e57ea0ce6ea05f8ea1557ea56e97ea0cf6ea05a577ea0117e57e27ea0fd52ee7e97ea0ce6ea0537ea5a8ea0117e87e57ea0c7e87e37ea707ea0c7e6eaa5a8ea707ea768ea707e),([w0,w2,w3,w1,w26,w4,w5,w6],0xa258ea208ea8f6ea5c28ca24ca02d8ea2f7ea8e6ea029e77e47eaa297ea8f6ea048e77e47e27ea02b7ea049eb7e27ea2e7ea287ea237eaa287ea237ea297ea8f6ea077e47e67e07ea0207ea0f8e67e57ea018ea7e07ea237e),([w0,w2,w3,w60,w1,w4,w5,w6],0xa0cc8ea34e08ea0cf6ea42e1f7e57ea0ce6ea0147e17e57ea68ca64ca06a06f8ea618ea0c6a648ea1657eaa034ee7ea0ce6ea0d7e77e47e37ea0117e87e57ea0637ea618ea707ea767ea767ea707eaa618ea707e),([w0,w2,w3,w1,w4,w5,w66,w6],0xa78ca1c4caa2c97ea0747ea1c4ca42c57ea0717ea1c4ca0447e17e57ea96e2ca0727ea1c4ca048e77e47e27ea0417e57e27ea2c97ea07a1c4ca08d7e47e37ea8417e87ea0887e27e37ea707eaa4ca76aea707ea768ea707e),([w0,w16,w2,w3,w1,w4,w5,w6],0xa42c8e97ea62e208ea84f6ee6ea3c79ef7ea49baee6ea0977e47e17ead4e97ea84f6ee6ea048e77e47e27ea09b7e17e27ea0209e97ea84f6ee6e87ea02d7e47e87ea287ea02d7e87e27ea03c5c8c9a41c4c9e6ea059b8eaa069c7eaad4e199ea84f6ee6ea0147e67e07ea128e67ea01a7e27e07ea0287e07ea01767e),([w0,w2,w3,w1,w4,w5,w10],0xa5c4ca5c97ea82cf6ee6ea5c97ea82cf6ee6ea077e47e17e57ea05c27ea82cf6ee6ea0a9e77e47e27ea0b7e17e57e27eaa82ce7ef6ee6ea0209ee7e47ea0209ee7e17ea0288e27ea05c07ea82cf6ee6ea077e47e67e07ea017e67e57ea018ea7e07ea0259ee7e07e),([w0,w2,w3,w1,w31,w4,w5,w6],0xa0cc8eab0e08ea0cf6ea78ca74ca07ab0ef7ea0ce6ea0128e47e57eaab0e97ea0cf6ea048e77e47e27ea07a0128e57e27ea0b0ee7ea0ce6ea0d7e77e47e37ea07a0128e87e57ea0c7e87e37ea767ea767ea767eaa767ea7a7ea778e),([w0,w2,w3,w1,w4,w5,w84,w6],0xa68ca1c4caa2c97ea0677ea1c4ca42c57ea0657ea1c4ca0447e17e57ea6b7eaa4ca6d9ea4657ea2c97ea06d7ea1c4ca08d7e47e37ea8417e87ea6b7ea06e2ca06a7ea1c4ca00c47e67e07ea0c417e67ea68aea0887e07e37e),([w0,w2,w3,w1,w4,w5,w42,w6],0xa1c8ca1c4caa2c97ea01c77ea1c4ca2c97eaa4ca0429e47eae3e2ca01c48ea1c4ca048e77e47e27ea0449e27ea2c97ea01c87ea1c4ca08d7e47e37ea84bae87ea0887e27e37eae3e2ca01c67ea1c4ca00c47e67e07ea0c4f8e67ea00ca7e27e07ea0887e07e37e),([w0,w2,w3,w1,w4,w5,w86,w6],0xa58ca1c4caa2c97eaa4ca42c57ea0557ea1c4ca4557ea54e2ca0548ea1c4ca598ea0417e57e27ea2c97ea0587ea1c4ca5d8ea8417e87ea0887e27e37ea54e2ca0567ea1c4ca50bea0c417e67ea00ca7e27e07ea0887e07e37e),([w0,w2,w3,w24,w1,w4,w5,w6],0xa3c4c8e97ea53e8ea43f6e77ea3c19ef7ea4938ee6ea59aea03c5c38ca41c4c2aeaaad3e97ea92e4f6ee6ea53d8e77ea0949e27ea063b7e27ea03cd1ee7e97ea92e4f6ee6ea53d8e77ea0987e57ea02389ea0c7e87e37ead3e199ea1f6ee6e67e07ea01367e07ea1f8e67e57ea0173aea01a7e27e07ea0167e07e37e),([w0,w7,w2,w3,w1,w4,w5,w6],0xa8c8e58ea5d208ea0898ef6ee6ea5d2f7ea0838ef6ee6ea077e47e17e57eaa2e97ea86b7ee6ea0648e77e27ea06b7e57e27ea02e7e97ea82d7ef6e37ea02d7e47e37ea02d7e17e37ea6c7ea05d5c297ea081cc9ea05b8ea049eaaaa2e97ea08f6ee6e07ea077e47e67e07ea017e67e57ea0618ea7ea02d7e07e37ea0767e07e),([w0,w14,w2,w3,w1,w4,w5,w6],0xa8c8e58ea5369ea53d8e47ea61e2f7ea0838ef6ee6ea53d8e47eab4e97ea08b7ef6ee6ea05348e47ea0b7e17e57e27ea02e7e97ea82f6e87e37ea289ea0217e87ea0287e27e37ea061e5c38ca01c4c32aeaa0329ea063c7eaab4e97ea08f6ee6e07ea53a8ea017e67e57ea018ea7e07ea0287e07e37ea07368e07e),([w9,w0,w2,w3,w1,w4,w5,w6],0xa22d58ea22d08ea06d98ef6ee6ea22df7ea06d38ef6ee6ea077e47e17e57ea13e97ea06db7ef6ee6ea048e77e47e27ea0b7e17e57e27ea0259e97ea6d2f6e37ea0289e47ea0217e37ea0288e27ea13e97ea6d7e6e07ea0778e47e07ea0778e17ea0727e07ea2caea05c22d97ea06d1ce6ea0577e47ea017e57ea0639eaa),([w0,w2,w64,w3,w1,w4,w5,w6],0xa258ea208eab2e1f6ee6ea2f7ea138ef6ee6ea0147e17e57ea297eab2e1f6ee6ea048e77e47e27ea0117e57e27ea78ca74ca0747ea0717ea0727ea2e7ea287ea287ea287ea2d7eaa72a767ea767ea767ea7a7eaa2cae),([w0,w2,w18,w3,w1,w4,w5,w6],0xa3c4c8e97ea3cc0e08ea32e4f6ee6ea3c19ef7ea4938ee6ea0929e47ea05e97ea32e4f6ee6ea0648eb7e77ea6b9ea3c5c8cf7ea41c4cc9ea05977e47eaaa03cc0ee7e97ea32e4f6ee6ea0d7e77e47e37ea0987e57ea0639e37ea02987ea05e199ea1f6ee6e67e07ea0147e67e07ea1f8e67e57ea01a7e07ea01767ea0167e07e37e)]
noncomputable def mtop_D10:=(BN (BL mtop_G10x0) (BL mtop_G10x1))
set_option maxHeartbeats 0 in theorem mtop_C10x0 : K false mtop_T mtop_t 9 mtop_D9 mtop_G10x0 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C10x1 : K false mtop_T mtop_t 9 mtop_D9 mtop_G10x1 = true := rfl
theorem mtop_I10 : LevelNT false mtop_T 10 mtop_D10 := (LN (LL mtop_B mtop_W mtop_I9 mtop_C10x0) (LL mtop_B mtop_W mtop_I9 mtop_C10x1))
noncomputable def mtop_G11x0:=[([w0,w2,w3,w1,w4,w5,w6],0xa8c58ea8c08ea04c98ef6ee6ea8cf7ea04c38ef6ee6ea077e47e17e57ea8c97ea04cb7ef6ee6ea048e77e47e27ea0b7e17e57e27ea08ce7ea04cf6ee6e37ea0d7e77e47e37ea017e87e57ea0c7e87e37ea8c97ea04cf6ee6e07ea077e47e67e07ea017e67e57ea018ea7e07ea067e87e07e37e)]
noncomputable def mtop_D11:=(BL mtop_G11x0)
theorem mtop_C11x0 : K false mtop_T mtop_t 10 mtop_D10 mtop_G11x0 = true := rfl
theorem mtop_I11 : LevelNT false mtop_T 11 mtop_D11 := (LL mtop_B mtop_W mtop_I10 mtop_C11x0)
theorem mtop_L : LowN false mtop_R mtop_T 12 := lowSearchT mtop_B mtop_I11 53 (rfl)

def target (x : Fin 7 → Bool) : Bool := (4439806708777170072865003352513542015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graphF : Sig := W 4439806708777170072865003352513542015
def graph : Sig := W stop_T
theorem sameT : mtop_T = stop_T := rfl
theorem neg_graphF : neg graphF = graph := by decide +kernel
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem graphF_1 : bit ⟨127, by omega⟩ graphF = false := by decide +kernel
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
def sample (r : Row) (i : Fin 7) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 7 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList,List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graphF = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl

theorem inputs_0 : ∀ i : Fin 7, bit ⟨0, by omega⟩ (theInputs.getD i.val zero) = false := by decide +kernel
theorem inputs_1 : ∀ i : Fin 7, bit ⟨127, by omega⟩ (theInputs.getD i.val zero) = true := by decide +kernel

theorem inputs_le0 (r : Row) : wiresLe ⟨0, by omega⟩ r theInputs := by
  intro i h
  by_cases hi : i < 7
  · rw [inputs_0 ⟨i, hi⟩] at h; exact Bool.noConfusion h
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show theInputs.length ≤ i by simp [theInputs, rootsW]; omega), Option.getD_none, bit_zero] at h
    exact Bool.noConfusion h

theorem inputs_le1 (r : Row) : wiresLe r ⟨127, by omega⟩ theInputs := by
  intro i h
  by_cases hi : i < 7
  · exact inputs_1 ⟨i, hi⟩
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show theInputs.length ≤ i by simp [theInputs, rootsW]; omega), Option.getD_none, bit_zero] at h
    exact Bool.noConfusion h

theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega

theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)

theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  have ng : nrm true graphF = graph := by
    change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
    rw [graphF_0]
    simpa using neg_graphF
  rw [ng] at out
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

theorem physical_one_not (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (h1 : C.gates.countP isNot = 1)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k < C.gates.length ∧ Live false graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  obtain ⟨gs1, hlen, hsub, h1not, idx, hidx⟩ :=
    one_not_collapse (fun g hg => (legal g hg).1) h1 inputs_le0 inputs_le1 graphF_0 graphF_1 geq
  rw [neg_graphF] at hidx
  have out := get_rep (u:=false) (execute gs1 theInputs) idx
  rw [hidx] at out
  unfold Repr at out
  rw [nrm_false] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=false) gs1 theInputs
    (fun g hg => legal g (hsub g hg)) (fun _ => h1not) graph_proper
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
  have hkl : k ≤ gs1.length := Nat.le_trans hk List.countP_le_length
  exact ⟨k, Nat.lt_of_le_of_lt hkl hlen, eq ▸ run⟩

theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] stop_T L) :
    ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega

theorem tooSmall (h : PEqualNP.MetaComplexity.HasCircuitSize 7 target 12) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  have hs' : C.gates.length ≤ 12 := hs
  rcases Nat.lt_trichotomy (C.gates.countP isNot) 1 with h0 | h1 | h2
  · have hzero : C.gates.countP isNot = 0 := by omega
    have hnot : ∀ g ∈ C.gates, isNot g = false := by
      intro g hg
      cases hng : isNot g
      · rfl
      · have : 0 < C.gates.countP isNot := List.countP_pos_iff.mpr ⟨g, hg, hng⟩
        omega
    have hfin := mono_exec C.gates theInputs (fun g hg => (legal g hg).1) hnot (inputs_le0 ⟨127, by omega⟩) C.output
    rw [goal_eq C legal correct, graphF_0, graphF_1] at hfin
    exact Bool.noConfusion (hfin rfl)
  · obtain ⟨k, hk, run⟩ := physical_one_not C legal h1 correct
    exact excludes (u:=false) (L:=12) mtop_L k (by omega) run
  · have hpart := countP_part isNot C.gates
    obtain ⟨k, hk, run⟩ := physical_true C legal correct
    exact excludes (u:=true) (L:=11) stop_L k (by omega) run

open PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [2, 13]⟩, ⟨.and, [12, 1]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [16, 17]⟩, ⟨.not, [18]⟩], 19⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

theorem lower (t : ℕ) (h : HasCircuitSize 7 target t) : 13 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  apply tooSmall
  exact ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_95897__k13

theorem PEqualNP.Outside.V_meta_95897__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439806708777170072865003352513542015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439806708777170072865003352513542015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_95897__k13.upper, PEqualNP.Outside.V_meta_95897__k13.lower⟩
