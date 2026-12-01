import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96015__k13_aux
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
def sepPair (u : Bool) (T : Nat) (posRows : List (Nat × Nat)) (rest : List Nat) : List (Nat × Nat × Nat) :=
  posRows.filterMap fun pm =>
    let m := sepFold u pm.2 (Nat.xor full T) rest
    bif Nat.beq m 0 then none else some (pm.1, pm.2, m)
def sepFast (u : Bool) (pm m a b z : Nat) (ka kb : Bool) : Bool :=
  let m0 := sepStep u pm m z
  bif Nat.beq m0 0 then false else
    let m1 := bif ka then sepStep u pm m0 a else m0
    bif Nat.beq m1 0 then false else
      let m2 := bif kb then sepStep u pm m1 b else m1
      !(Nat.beq m2 0)
theorem sepFast_sound {u T posRows k rest a b o ka kb} (hTlt : T < 2 ^ 128)
    (hpos : posRows.all (posOK T) = true)
    (h : (sepPair u T posRows rest).any (fun r => sepFast u r.2.1 r.2.2 a b (nb o a b) ka kb) = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨⟨p, pm, m⟩, hmem, hf⟩ := List.any_eq_true.mp h
  simp only [sepPair, List.mem_filterMap] at hmem
  obtain ⟨⟨p', pm'⟩, hp', hfm⟩ := hmem
  cases hm0 : Nat.beq (sepFold u pm' (Nat.xor full T) rest) 0
  · rw [hm0, Bool.cond_false] at hfm
    have heq := Option.some.inj hfm
    have hp_eq : p' = p := (Prod.mk.inj heq).1
    have hpm_eq1 : pm' = pm := (Prod.mk.inj (Prod.mk.inj heq).2).1
    have hm_eq : sepFold u pm' (Nat.xor full T) rest = m := (Prod.mk.inj (Prod.mk.inj heq).2).2
    subst hp_eq; subst hpm_eq1; subst hm_eq
    have hp_ok := List.all_eq_true.mp hpos (p', pm') hp'
    simp only [posOK, Bool.and_eq_true, Nat.blt_eq] at hp_ok
    obtain ⟨⟨hp1, hp2⟩, hpm_eq⟩ := hp_ok
    have hpm_sh := Nat.eq_of_beq_eq_true hpm_eq
    subst hpm_sh
    dsimp only [sepFast] at hf
    cases h0z : Nat.beq (sepStep u (Nat.shiftLeft 1 p') (sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest) (nb o a b)) 0
    · rw [h0z, Bool.cond_false] at hf
      cases h1z : Nat.beq (bif ka then sepStep u (Nat.shiftLeft 1 p') (sepStep u (Nat.shiftLeft 1 p') (sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest) (nb o a b)) a else sepStep u (Nat.shiftLeft 1 p') (sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest) (nb o a b)) 0
      · rw [h1z, Bool.cond_false] at hf
        let mBase := sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest
        let m0 := sepStep u (Nat.shiftLeft 1 p') mBase (nb o a b)
        let m1 := bif ka then sepStep u (Nat.shiftLeft 1 p') m0 a else m0
        let m2 := bif kb then sepStep u (Nat.shiftLeft 1 p') m1 b else m1
        have hnz : m2 ≠ 0 := by intro hz; change !(Nat.beq m2 0) = true at hf; rw [hz, Nat.beq_refl] at hf; exact Bool.noConfusion hf
        have hex : ∃ n, m2.testBit n = true := by
          by_contra hnone; apply hnz; apply Nat.eq_of_testBit_eq; intro n
          rw [Nat.zero_testBit]
          cases hb : m2.testBit n
          · rfl
          · exact False.elim (hnone ⟨n, hb⟩)
        obtain ⟨n, hn_bit⟩ := hex
        have hlt_m : m2 < 2 ^ 128 := by
          have hb0 : Nat.xor full T < 2 ^ 128 := Nat.xor_lt_two_pow (by decide) hTlt
          have hb1 : mBase < 2 ^ 128 := sepFold_lt rest _ hb0
          have hb2 : m0 < 2 ^ 128 := sepStep_le hb1
          have hb3 : m1 < 2 ^ 128 := by cases ka <;> [exact hb2; exact sepStep_le hb2]
          cases kb <;> [exact hb3; exact sepStep_le hb3]
        have hn128 : n < 128 := by
          by_contra hge
          have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
          rw [this] at hn_bit; exact Bool.noConfusion hn_bit
        have ⟨hm1, hb_ok⟩ : m1.testBit n = true ∧ (!kb || same u (p', n) b) = true := by
          cases kb
          · exact ⟨hn_bit, by simp⟩
          · obtain ⟨h1, h2⟩ := sepStep_bit hn128 hn_bit; exact ⟨h1, by simp [h2]⟩
        have ⟨hm0, ha_ok⟩ : m0.testBit n = true ∧ (!ka || same u (p', n) a) = true := by
          cases ka
          · exact ⟨hm1, by simp⟩
          · obtain ⟨h1, h2⟩ := sepStep_bit hn128 hm1; exact ⟨h1, by simp [h2]⟩
        obtain ⟨hmB, hz_ok⟩ := sepStep_bit hn128 hm0
        obtain ⟨hxt, hrest⟩ := sepFold_bit hn128 rest _ hmB
        rw [tb_xor, full_testBit, decide_eq_true hn128, Bool.true_xor, Bool.not_eq_true'] at hxt
        have hsepOK : sepOK T (p', n) = true := by simp [sepOK, Nat.blt_eq, hp1, hn128, hp2, hxt]
        have hsepEv : sepEval u rest a b (nb o a b) ka kb (p', n) = true := by
          simp [sepEval, hz_ok, ha_ok, hb_ok, hrest]
        exact sep_sound hsepOK hsepEv
      · rw [h1z, Bool.cond_true] at hf; cases hf
    · rw [h0z, Bool.cond_true] at hf; cases hf
  · rw [hm0, Bool.cond_true] at hfm; cases hfm
abbrev PCutV := CutV × Nat × Bool × Bool × Nat × Nat
def prepCuts (u : Bool) (shCuts : List CutV) (rest : List Nat) (a b : Nat) : List PCutV :=
  shCuts.filterMap fun c =>
    bif rest.all (av u c.1 c.2.2.2) then
      some (c, sumc c.1 rest, av u c.1 c.2.2.2 a, av u c.1 c.2.2.2 b, cn c.1 a, cn c.1 b)
    else none
def pCutEval (u : Bool) (k z : Nat) (ka kb : Bool) (pc : PCutV) : Bool :=
  let c := pc.1
  let sr := pc.2.1
  let ava := pc.2.2.1
  let avb := pc.2.2.2.1
  let ca := pc.2.2.2.2.1
  let cb := pc.2.2.2.2.2
  (!ka || ava) && (!kb || avb) &&
  (bif av u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add sr (cn c.1 z)) (Nat.add (bif ka then ca else 0) (bif kb then cb else 0))))
  else ava && avb &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add sr (cn c.1 z)) (Nat.add (bif ka then ca else 0) (bif kb then cb else 0)))))
theorem pCutEval_sound {u k rest a b z ka kb} {shCuts : List CutV}
    (h : (prepCuts u shCuts rest a b).any (pCutEval u k z ka kb) = true) :
    ∃ c ∈ shCuts, cutEval u k rest a b z ka kb c = true := by
  obtain ⟨pc, hmem, hpe⟩ := List.any_eq_true.mp h
  simp only [prepCuts, List.mem_filterMap] at hmem
  obtain ⟨c, hc, hfm⟩ := hmem
  cases hall : rest.all (av u c.1 c.2.2.2)
  · rw [hall, Bool.cond_false] at hfm; cases hfm
  · rw [hall, Bool.cond_true] at hfm
    have heq := Option.some.inj hfm
    subst heq
    refine ⟨c, hc, ?_⟩
    unfold cutEval
    rw [hall, Bool.true_and]
    dsimp only [pCutEval] at hpe
    have hka : keepB u c.1 c.2.2.2 ka a = (!ka || av u c.1 c.2.2.2 a) := by cases ka <;> rfl
    have hkb : keepB u c.1 c.2.2.2 kb b = (!kb || av u c.1 c.2.2.2 b) := by cases kb <;> rfl
    have hca : keepC c.1 ka a = (bif ka then cn c.1 a else 0) := by cases ka <;> rfl
    have hcb : keepC c.1 kb b = (bif kb then cn c.1 b else 0) := by cases kb <;> rfl
    rw [hka, hkb, hca, hcb]
    exact hpe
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
def KWIndep (S : Finset Sig) (T : Sig) (P : Finset Sig) : Prop :=
  ∃ own : Sig → Row → Row → Prop,
    (∀ v p n, own v p n → v ∈ P ∧ bit p v = true ∧ bit n v = false) ∧
    (∀ v w p n, own v p n → own w p n → v = w) ∧
    (∀ v p n p' n', own v p n → own v p' n' → own v p n') ∧
    (∀ v ∈ P, ∀ p n, bit p T = true → bit n T = false →
      bit p v = true → bit n v = false →
      (∀ u ∈ S, u ≠ v → ¬(bit p u = true ∧ bit n u = false)) → own v p n)
def KWCover (m : Nat) (S : Finset Sig) (T : Sig) : Prop :=
  ∃ col : Sig → Fin m, ∀ c : Fin m, KWIndep S T (S.filter fun v => col v = c)
theorem kwIndep_singleton (S : Finset Sig) (T a : Sig) : KWIndep S T {a} := by
  refine ⟨fun v p n => v = a ∧ bit p a = true ∧ bit n a = false, ?_, ?_, ?_, ?_⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨by simp, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn'⟩; exact ⟨rfl, hp, hn'⟩
  · intro v hv p n _ _ hp hn _; rw [Finset.mem_singleton.mp hv] at *; exact ⟨rfl, hp, hn⟩
private lemma mono_bin_no_sep {d : Nat} (d01 : d = 0 ∨ d = 1) {a b : Sig} {p n : Row}
    (ha : ¬(bit p a = true ∧ bit n a = false)) (hb : ¬(bit p b = true ∧ bit n b = false)) :
    ¬(bit p (bin d a b) = true ∧ bit n (bin d a b) = false) := by
  rw [bit_bin, bit_bin]
  rcases d01 with rfl | rfl <;>
    cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
private lemma kwIndep_drop {T a b : Sig} {U P : Finset Sig} {d : Nat} (d01 : d = 0 ∨ d = 1)
    (haP : a ∉ P) (hbP : b ∉ P)
    (h : KWIndep (insert (bin d a b) U) T P) :
    KWIndep (insert a (insert b U)) T P := by
  obtain ⟨own, hval, huniq, hrect, hcov⟩ := h
  refine ⟨own, hval, huniq, hrect, ?_⟩
  intro v hv p n hpT hnT hpv hnv honly
  apply hcov v hv p n hpT hnT hpv hnv
  intro u hu huv
  rcases Finset.mem_insert.mp hu with rfl | huU
  · apply mono_bin_no_sep d01
    · exact honly a (by simp) (fun h => haP (h ▸ hv))
    · exact honly b (by simp) (fun h => hbP (h ▸ hv))
  · exact honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
private lemma kwIndep_subset {S P Q : Finset Sig} {T : Sig} (hQP : Q ⊆ P) (h : KWIndep S T P) : KWIndep S T Q := by
  obtain ⟨own, hval, huniq, hrect, hcov⟩ := h
  refine ⟨fun v p n => v ∈ Q ∧ own v p n, ?_, ?_, ?_, ?_⟩
  · rintro v p n ⟨hvQ, ho⟩; exact ⟨hvQ, (hval v p n ho).2⟩
  · rintro v w p n ⟨_, ho1⟩ ⟨_, ho2⟩; exact huniq v w p n ho1 ho2
  · rintro v p n p' n' ⟨hvQ, ho1⟩ ⟨_, ho2⟩; exact ⟨hvQ, hrect v p n p' n' ho1 ho2⟩
  · intro v hvQ p n hpT hnT hpv hnv honly; exact ⟨hvQ, hcov v (hQP hvQ) p n hpT hnT hpv hnv honly⟩
private lemma kwIndep_fork2 {T a b : Sig} {U P' : Finset Sig} {d k : Nat} (d01 : d = 0 ∨ d = 1)
    (hab : a ≠ b) (haU : a ∉ U) (hbU : b ∉ U)
    (hP' : P' ⊆ insert (bin d a b) U) (hzP' : bin d a b ∈ P')
    (tail : Live false T k (insert (bin d a b) U))
    (h : KWIndep (insert (bin d a b) U) T P') :
    KWIndep (insert a (insert b U)) T (insert a (insert b (P'.erase (bin d a b)))) := by
  classical
  obtain ⟨own', hval', huniq', hrect', hcov'⟩ := h
  have hPU : P'.erase (bin d a b) ⊆ U := by
    intro v hv; obtain ⟨hnz, hvP⟩ := Finset.mem_erase.mp hv
    exact (Finset.mem_insert.mp (hP' hvP)).resolve_left hnz
  let pick : Row → Row → Sig := fun p n => if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)
  have pick_not : ∀ p n, pick p n ∉ P'.erase (bin d a b) := by
    intro p n hm; have := hPU hm; simp only [pick] at this
    split at this <;> split at this <;> contradiction
  let own : Sig → Row → Row → Prop := fun v p n =>
    (v ∈ P'.erase (bin d a b) ∧ own' v p n) ∨ (own' (bin d a b) p n ∧ v = pick p n)
  refine ⟨own, ?_, ?_, ?_, ?_⟩
  · intro v p n ho
    rcases ho with ⟨hv, ho⟩ | ⟨ho, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), (hval' v p n ho).2⟩
    · obtain ⟨_, hpz, hnz⟩ := hval' (bin d a b) p n ho
      rw [bit_bin] at hpz hnz
      refine ⟨by simp only [pick]; split <;> split <;> simp, ?_⟩
      simp only [pick]
      rcases d01 with rfl | rfl <;>
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
        simp [pa, na, pb, nb'] at hpz hnz ⊢
  · intro v w p n h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, rfl⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, rfl⟩
    · exact huniq' v w p n ho1 ho2
    · exact absurd (huniq' v (bin d a b) p n ho1 ho2 ▸ hv) (Finset.notMem_erase (bin d a b) P')
    · exact absurd (huniq' (bin d a b) w p n ho1 ho2 ▸ hw) (Finset.notMem_erase (bin d a b) P')
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, e1⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, e2⟩
    · exact Or.inl ⟨hv, hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ hv) (pick_not p' n')
    · exact absurd (e1 ▸ hw) (pick_not p n)
    · refine Or.inr ⟨hrect' (bin d a b) p n p' n' ho1 ho2, ?_⟩
      simp only [pick] at e1 e2 ⊢
      by_cases hd0 : d = 0
      · rw [if_pos hd0] at e2 ⊢; exact e2
      · rw [if_neg hd0] at e1 ⊢; exact e1
  · intro v hv p n hpT hnT hpv hnv honly
    rcases Finset.mem_insert.mp hv with hva | hv1
    · subst v; have hnoU : ∀ u ∈ U, ¬(bit p u = true ∧ bit n u = false) := fun u hu =>
        honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)) (fun h => haU (h ▸ hu))
      obtain ⟨w, hw, hpw, hnw⟩ := mono_row_difference tail rfl hpT hnT
      have hwz : w = bin d a b := (Finset.mem_insert.mp hw).resolve_right (fun hu => hnoU w hu ⟨hpw, hnw⟩)
      subst hwz
      have hoz : own' (bin d a b) p n := hcov' (bin d a b) hzP' p n hpT hnT hpw hnw
        (fun u hu huz => hnoU u ((Finset.mem_insert.mp hu).resolve_left huz))
      refine Or.inr ⟨hoz, ?_⟩
      simp only [pick]; rcases d01 with rfl | rfl <;> simp [hpv, hnv]
    · rcases Finset.mem_insert.mp hv1 with hvb | hv2
      · subst v; have hnoU : ∀ u ∈ U, ¬(bit p u = true ∧ bit n u = false) := fun u hu =>
          honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)) (fun h => hbU (h ▸ hu))
        have hnoa : ¬(bit p a = true ∧ bit n a = false) := honly a (by simp) hab
        obtain ⟨w, hw, hpw, hnw⟩ := mono_row_difference tail rfl hpT hnT
        have hwz : w = bin d a b := (Finset.mem_insert.mp hw).resolve_right (fun hu => hnoU w hu ⟨hpw, hnw⟩)
        subst hwz
        have hoz : own' (bin d a b) p n := hcov' (bin d a b) hzP' p n hpT hnT hpw hnw
          (fun u hu huz => hnoU u ((Finset.mem_insert.mp hu).resolve_left huz))
        refine Or.inr ⟨hoz, ?_⟩
        rw [bit_bin] at hpw hnw
        simp only [pick]
        rcases d01 with rfl | rfl <;>
          cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
          simp [pa, na, pb, nb'] at hpw hnw hnoa ⊢
      · refine Or.inl ⟨hv2, ?_⟩
        have hvU : v ∈ U := hPU hv2
        apply hcov' v (Finset.mem_of_mem_erase hv2) p n hpT hnT hpv hnv
        intro u hu huv
        rcases Finset.mem_insert.mp hu with rfl | huU
        · exact mono_bin_no_sep d01 (honly a (by simp) (fun h => haU (h ▸ hvU))) (honly b (by simp) (fun h => hbU (h ▸ hvU)))
        · exact honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
private lemma kwIndep_fork1 {T a b : Sig} {U P' : Finset Sig} {d k : Nat} (d01 : d = 0 ∨ d = 1)
    (hab : a ≠ b) (hbU : b ∉ U)
    (hP' : P' ⊆ insert (bin d a b) U) (hzP' : bin d a b ∈ P')
    (tail : Live false T k (insert (bin d a b) U))
    (h : KWIndep (insert (bin d a b) U) T P') :
    KWIndep (insert a (insert b U)) T (insert b ((P'.erase (bin d a b)).erase a)) := by
  classical
  obtain ⟨own', hval', huniq', hrect', hcov'⟩ := h
  let Q := (P'.erase (bin d a b)).erase a
  have hQU : Q ⊆ U := by
    intro v hv
    obtain ⟨hnz, hvP⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)
    exact (Finset.mem_insert.mp (hP' hvP)).resolve_left hnz
  have hbQ : b ∉ Q := fun hb => hbU (hQU hb)
  let pickB : Row → Row → Prop := fun p n => if d = 0 then bit n a = true else bit p a = false
  let own : Sig → Row → Row → Prop := fun v p n =>
    (v ∈ Q ∧ own' v p n) ∨ (own' (bin d a b) p n ∧ v = b ∧ pickB p n)
  refine ⟨own, ?_, ?_, ?_, ?_⟩
  · intro v p n ho
    rcases ho with ⟨hv, ho⟩ | ⟨ho, hveq, hpb⟩
    · exact ⟨Finset.mem_insert_of_mem hv, (hval' v p n ho).2⟩
    · subst v
      obtain ⟨_, hpz, hnz⟩ := hval' (bin d a b) p n ho
      rw [bit_bin] at hpz hnz
      refine ⟨Finset.mem_insert_self _ _, ?_⟩
      simp only [pickB] at hpb
      rcases d01 with h0 | h1
      · rw [h0] at hpz hnz hpb
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
          simp [pa, na, pb, nb'] at hpz hnz hpb ⊢
      · rw [h1] at hpz hnz hpb
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
          simp [pa, na, pb, nb'] at hpz hnz hpb ⊢
  · intro v w p n h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, hv, _⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, hw, _⟩
    · exact huniq' v w p n ho1 ho2
    · have hv' : v ∈ P'.erase (bin d a b) := Finset.mem_of_mem_erase hv
      rw [huniq' v (bin d a b) p n ho1 ho2] at hv'; exact absurd hv' (Finset.notMem_erase (bin d a b) P')
    · have hw' : w ∈ P'.erase (bin d a b) := Finset.mem_of_mem_erase hw
      rw [←huniq' (bin d a b) w p n ho1 ho2] at hw'; exact absurd hw' (Finset.notMem_erase (bin d a b) P')
    · rw [hv, hw]
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, e1, hpb1⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, e2, hpb2⟩
    · exact Or.inl ⟨hv, hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ hv) hbQ
    · exact absurd (e1 ▸ hw) hbQ
    · refine Or.inr ⟨hrect' (bin d a b) p n p' n' ho1 ho2, e1, ?_⟩
      simp only [pickB] at hpb1 hpb2 ⊢
      by_cases hd0 : d = 0
      · rw [if_pos hd0] at hpb2 ⊢; exact hpb2
      · rw [if_neg hd0] at hpb1 ⊢; exact hpb1
  · intro v hv p n hpT hnT hpv hnv honly
    rcases Finset.mem_insert.mp hv with hvb | hvQ
    · subst v; have hnoU : ∀ u ∈ U, ¬(bit p u = true ∧ bit n u = false) := fun u hu =>
        honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)) (fun h => hbU (h ▸ hu))
      have hnoa : ¬(bit p a = true ∧ bit n a = false) := honly a (by simp) hab
      obtain ⟨w, hw, hpw, hnw⟩ := mono_row_difference tail rfl hpT hnT
      have hwz : w = bin d a b := (Finset.mem_insert.mp hw).resolve_right (fun hu => hnoU w hu ⟨hpw, hnw⟩)
      subst hwz
      have hoz : own' (bin d a b) p n := hcov' (bin d a b) hzP' p n hpT hnT hpw hnw
        (fun u hu huz => hnoU u ((Finset.mem_insert.mp hu).resolve_left huz))
      refine Or.inr ⟨hoz, rfl, ?_⟩
      rw [bit_bin] at hpw hnw
      simp only [pickB]
      rcases d01 with rfl | rfl <;>
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
        simp [pa, na, pb, nb'] at hpw hnw hnoa ⊢
    · refine Or.inl ⟨hvQ, ?_⟩
      have hvU : v ∈ U := hQU hvQ
      have hva : v ≠ a := (Finset.mem_erase.mp hvQ).1
      apply hcov' v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvQ)) p n hpT hnT hpv hnv
      intro u hu huv
      rcases Finset.mem_insert.mp hu with rfl | huU
      · exact mono_bin_no_sep d01 (honly a (by simp) hva.symm) (honly b (by simp) (fun h => hbU (h ▸ hvU)))
      · exact honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
theorem kwCover_live {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) :
    KWCover (k + 2 - S.card) S T := by
  classical
  induction run using Live.ind with
  | stop hp =>
    refine ⟨fun _ => ⟨0, by simp⟩, fun c => ?_⟩
    have hc0 : c.val = 0 := by have := c.isLt; simp at this; omega
    have hfilt : ({T} : Finset Sig).filter (fun _ => (⟨0, by simp⟩ : Fin (0 + 2 - ({T} : Finset Sig).card)) = c) = {T} := by
      ext v; simp [Fin.ext_iff, hc0]
    rw [hfilt]; exact kwIndep_singleton {T} T T
  | @binary k U a b d hd ha hb hab hfresh tail ih =>
    have hzU : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have d01 : d = 0 ∨ d = 1 := by rcases hd with h | ⟨h, _⟩; omega; exact Bool.noConfusion h
    have hcard' : (insert (bin d a b) U).card = U.card + 1 := Finset.card_insert_of_notMem hzU
    have hsz : (insert (bin d a b) U).card ≤ k + 1 := live_size tail
    obtain ⟨col', hcol'⟩ := ih
    have hm'_eq : k + 2 - (insert (bin d a b) U).card = k + 1 - U.card := by omega
    by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
    · have hS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem haU]
      have hcardS : (insert a (insert b U)).card = U.card := by rw [hS]
      let col : Sig → Fin ((k + 1) + 2 - (insert a (insert b U)).card) := fun v =>
        if v = a then ⟨k + 2 - (insert (bin d a b) U).card, by omega⟩
        else if v = b then ⟨k + 2 - (insert (bin d a b) U).card + 1, by omega⟩
        else ⟨(col' v).val, by have := (col' v).isLt; omega⟩
      refine ⟨col, fun c => ?_⟩
      by_cases hca : c.val = k + 2 - (insert (bin d a b) U).card
      · have hfilt : (insert a (insert b U)).filter (fun v => col v = c) = {a} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton, col, Fin.ext_iff, hca]
          constructor
          · rintro ⟨_, hv⟩; split_ifs at hv with h1 h2
            · exact h1
            · dsimp at hv; omega
            · dsimp at hv; have := (col' v).isLt; omega
          · rintro rfl; simp
        rw [hfilt]; exact kwIndep_singleton _ T a
      · by_cases hcb : c.val = k + 2 - (insert (bin d a b) U).card + 1
        · have hfilt : (insert a (insert b U)).filter (fun v => col v = c) = {b} := by
            ext v; simp only [Finset.mem_filter, Finset.mem_singleton, col, Fin.ext_iff, hcb]
            constructor
            · rintro ⟨_, hv⟩; split_ifs at hv with h1 h2
              · dsimp at hv; omega
              · exact h2
              · dsimp at hv; have := (col' v).isLt; omega
            · rintro rfl; simp [hab.symm]
          rw [hfilt]; exact kwIndep_singleton _ T b
        · have hclt : c.val < k + 2 - (insert (bin d a b) U).card := by have := c.isLt; omega
          let c' : Fin (k + 2 - (insert (bin d a b) U).card) := ⟨c.val, hclt⟩
          let P := (insert a (insert b U)).filter (fun v => col v = c)
          have hPsub : P ⊆ (insert (bin d a b) U).filter (fun v => col' v = c') := by
            intro v hv; simp only [P, Finset.mem_filter, col, Fin.ext_iff, c'] at hv ⊢
            obtain ⟨hvS, hvcol⟩ := hv
            have hva : v ≠ a := by rintro rfl; simp at hvcol; exact hca hvcol.symm
            have hvb : v ≠ b := by rintro rfl; simp [hab.symm] at hvcol; exact hcb hvcol.symm
            simp only [hva, hvb, ↓reduceIte] at hvcol
            exact ⟨Finset.mem_insert_of_mem (hS ▸ hvS), hvcol⟩
          have haP : a ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, ↓reduceIte, Fin.ext_iff] at hm; exact hca hm.2.symm
          have hbP : b ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, hab.symm, ↓reduceIte, Fin.ext_iff] at hm; exact hcb hm.2.symm
          exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
    · have hcardS : (insert a (insert b U)).card = U.card + 1 := by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem haU), Finset.card_insert_of_notMem hbU]
      let col : Sig → Fin ((k + 1) + 2 - (insert a (insert b U)).card) := fun v =>
        if v = a then ⟨k + 2 - (insert (bin d a b) U).card, by omega⟩
        else if v = b then ⟨(col' (bin d a b)).val, by have := (col' (bin d a b)).isLt; omega⟩
        else ⟨(col' v).val, by have := (col' v).isLt; omega⟩
      refine ⟨col, fun c => ?_⟩
      by_cases hca : c.val = k + 2 - (insert (bin d a b) U).card
      · have hfilt : (insert a (insert b U)).filter (fun v => col v = c) = {a} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton, col, Fin.ext_iff, hca]
          constructor
          · rintro ⟨_, hv⟩; split_ifs at hv with h1 h2
            · exact h1
            · dsimp at hv; have := (col' (bin d a b)).isLt; omega
            · dsimp at hv; have := (col' v).isLt; omega
          · rintro rfl; simp
        rw [hfilt]; exact kwIndep_singleton _ T a
      · have hclt : c.val < k + 2 - (insert (bin d a b) U).card := by have := c.isLt; omega
        let c' : Fin (k + 2 - (insert (bin d a b) U).card) := ⟨c.val, hclt⟩
        by_cases hcz : col' (bin d a b) = c'
        · have hczv : (col' (bin d a b)).val = c.val := Fin.ext_iff.mp hcz
          have hfilt : (insert a (insert b U)).filter (fun v => col v = c) =
              insert b ((((insert (bin d a b) U).filter (fun v => col' v = c')).erase (bin d a b)).erase a) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, col, Fin.ext_iff, c']
            constructor
            · rintro ⟨hvS, hvcol⟩
              by_cases hva : v = a
              · subst hva; simp at hvcol; exact absurd hvcol.symm hca
              · by_cases hvb : v = b
                · exact Or.inl hvb
                · simp only [hva, hvb, ↓reduceIte] at hvcol
                  have hvU : v ∈ U := by rcases hvS with rfl | rfl | h; exact absurd rfl hva; exact absurd rfl hvb; exact h
                  exact Or.inr ⟨hva, fun h => hzU (h ▸ hvU), Or.inr hvU, hvcol⟩
            · rintro (rfl | ⟨hva, hvz, hv', hvcol⟩)
              · exact ⟨Or.inr (Or.inl rfl), by simp [hab.symm, hczv]⟩
              · have hvU : v ∈ U := hv'.resolve_left hvz
                have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
                exact ⟨Or.inr (Or.inr hvU), by simp [hva, hvb, hvcol]⟩
          rw [hfilt]
          exact kwIndep_fork1 d01 hab hbU (Finset.filter_subset _ _) (Finset.mem_filter.mpr ⟨by simp, hcz⟩) tail (hcol' c')
        · let P := (insert a (insert b U)).filter (fun v => col v = c)
          have hPsub : P ⊆ (insert (bin d a b) U).filter (fun v => col' v = c') := by
            intro v hv; simp only [P, Finset.mem_filter, col, Fin.ext_iff, c'] at hv ⊢
            obtain ⟨hvS, hvcol⟩ := hv
            have hva : v ≠ a := by rintro rfl; simp at hvcol; exact hca hvcol.symm
            have hvb : v ≠ b := by rintro rfl; simp [hab.symm] at hvcol; exact hcz (Fin.ext hvcol)
            simp only [hva, hvb, ↓reduceIte] at hvcol
            have hvU : v ∈ U := by rcases Finset.mem_insert.mp hvS with rfl | h; exact absurd rfl hva; exact (Finset.mem_insert.mp h).resolve_left hvb
            exact ⟨Finset.mem_insert_of_mem hvU, hvcol⟩
          have haP : a ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, ↓reduceIte, Fin.ext_iff] at hm; exact hca hm.2.symm
          have hbP : b ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, hab.symm, ↓reduceIte, Fin.ext_iff] at hm; exact hcz (Fin.ext hm.2)
          exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
    · have hcomm : bin d a b = bin d b a := by rcases d01 with rfl | rfl <;> simp [bin, BitVec.and_comm, BitVec.or_comm]
      have hcardS : (insert a (insert b U)).card = U.card + 1 := by
        rw [Finset.insert_eq_of_mem hbU, Finset.card_insert_of_notMem haU]
      let col : Sig → Fin ((k + 1) + 2 - (insert a (insert b U)).card) := fun v =>
        if v = b then ⟨k + 2 - (insert (bin d a b) U).card, by omega⟩
        else if v = a then ⟨(col' (bin d a b)).val, by have := (col' (bin d a b)).isLt; omega⟩
        else ⟨(col' v).val, by have := (col' v).isLt; omega⟩
      refine ⟨col, fun c => ?_⟩
      by_cases hcb : c.val = k + 2 - (insert (bin d a b) U).card
      · have hfilt : (insert a (insert b U)).filter (fun v => col v = c) = {b} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton, col, Fin.ext_iff, hcb]
          constructor
          · rintro ⟨_, hv⟩; split_ifs at hv with h1 h2
            · exact h1
            · dsimp at hv; have := (col' (bin d a b)).isLt; omega
            · dsimp at hv; have := (col' v).isLt; omega
          · rintro rfl; simp
        rw [hfilt]; exact kwIndep_singleton _ T b
      · have hclt : c.val < k + 2 - (insert (bin d a b) U).card := by have := c.isLt; omega
        let c' : Fin (k + 2 - (insert (bin d a b) U).card) := ⟨c.val, hclt⟩
        by_cases hcz : col' (bin d a b) = c'
        · have hczv : (col' (bin d a b)).val = c.val := Fin.ext_iff.mp hcz
          have hfilt : (insert a (insert b U)).filter (fun v => col v = c) =
              insert a ((((insert (bin d a b) U).filter (fun v => col' v = c')).erase (bin d a b)).erase b) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, col, Fin.ext_iff, c']
            constructor
            · rintro ⟨hvS, hvcol⟩
              by_cases hvb : v = b
              · subst hvb; simp at hvcol; exact absurd hvcol.symm hcb
              · by_cases hva : v = a
                · exact Or.inl hva
                · simp only [hvb, hva, ↓reduceIte] at hvcol
                  have hvU : v ∈ U := by rcases hvS with rfl | rfl | h; exact absurd rfl hva; exact absurd rfl hvb; exact h
                  exact Or.inr ⟨hvb, fun h => hzU (h ▸ hvU), Or.inr hvU, hvcol⟩
            · rintro (rfl | ⟨hvb, hvz, hv', hvcol⟩)
              · exact ⟨Or.inl rfl, by simp [hab, hczv]⟩
              · have hvU : v ∈ U := hv'.resolve_left hvz
                have hva : v ≠ a := fun h => haU (h ▸ hvU)
                exact ⟨Or.inr (Or.inr hvU), by simp [hvb, hva, hvcol]⟩
          rw [hfilt, Finset.insert_comm a b U]
          have hmem' : bin d b a ∈ (insert (bin d b a) U).filter (fun v => col' v = c') := by
            rw [←hcomm]; exact Finset.mem_filter.mpr ⟨by simp, hcz⟩
          have htail' : Live false T k (insert (bin d b a) U) := by rw [←hcomm]; exact tail
          have hcc' : KWIndep (insert (bin d b a) U) T ((insert (bin d b a) U).filter (fun v => col' v = c')) := by
            rw [←hcomm]; exact hcol' c'
          have h1 := kwIndep_fork1 d01 hab.symm haU (Finset.filter_subset _ _) hmem' htail' hcc'
          rw [←hcomm] at h1; exact h1
        · let P := (insert a (insert b U)).filter (fun v => col v = c)
          have hPsub : P ⊆ (insert (bin d a b) U).filter (fun v => col' v = c') := by
            intro v hv; simp only [P, Finset.mem_filter, col, Fin.ext_iff, c'] at hv ⊢
            obtain ⟨hvS, hvcol⟩ := hv
            have hvb : v ≠ b := by rintro rfl; simp at hvcol; exact hcb hvcol.symm
            have hva : v ≠ a := by rintro rfl; simp [hab] at hvcol; exact hcz (Fin.ext hvcol)
            simp only [hvb, hva, ↓reduceIte] at hvcol
            have hvU : v ∈ U := by rcases Finset.mem_insert.mp hvS with rfl | h; exact absurd rfl hva; exact (Finset.mem_insert.mp h).resolve_left hvb
            exact ⟨Finset.mem_insert_of_mem hvU, hvcol⟩
          have hbP : b ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, ↓reduceIte, Fin.ext_iff] at hm; exact hcb hm.2.symm
          have haP : a ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, hab, ↓reduceIte, Fin.ext_iff] at hm; exact hcz (Fin.ext hm.2)
          exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
    · have hcardS : (insert a (insert b U)).card = U.card + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, haU]), Finset.card_insert_of_notMem hbU]
      let col : Sig → Fin ((k + 1) + 2 - (insert a (insert b U)).card) := fun v =>
        if v = a ∨ v = b then ⟨(col' (bin d a b)).val, by have := (col' (bin d a b)).isLt; omega⟩
        else ⟨(col' v).val, by have := (col' v).isLt; omega⟩
      refine ⟨col, fun c => ?_⟩
      let c' : Fin (k + 2 - (insert (bin d a b) U).card) := ⟨c.val, by have := c.isLt; omega⟩
      by_cases hcz : col' (bin d a b) = c'
      · have hczv : (col' (bin d a b)).val = c.val := Fin.ext_iff.mp hcz
        have hfilt : (insert a (insert b U)).filter (fun v => col v = c) =
            insert a (insert b (((insert (bin d a b) U).filter (fun v => col' v = c')).erase (bin d a b))) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, col, Fin.ext_iff, c']
          constructor
          · rintro ⟨hvS, hvcol⟩
            by_cases hva : v = a
            · exact Or.inl hva
            · by_cases hvb : v = b
              · exact Or.inr (Or.inl hvb)
              · simp only [hva, hvb, or_self, ↓reduceIte] at hvcol
                have hvU : v ∈ U := by rcases hvS with rfl | rfl | h; exact absurd rfl hva; exact absurd rfl hvb; exact h
                exact Or.inr (Or.inr ⟨fun h => hzU (h ▸ hvU), Or.inr hvU, hvcol⟩)
          · rintro (rfl | rfl | ⟨hvz, hv', hvcol⟩)
            · exact ⟨Or.inl rfl, by simp [hczv]⟩
            · exact ⟨Or.inr (Or.inl rfl), by simp [hczv]⟩
            · have hvU : v ∈ U := hv'.resolve_left hvz
              have hva : v ≠ a := fun h => haU (h ▸ hvU)
              have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
              exact ⟨Or.inr (Or.inr hvU), by simp [hva, hvb, hvcol]⟩
        rw [hfilt]
        exact kwIndep_fork2 d01 hab haU hbU (Finset.filter_subset _ _) (Finset.mem_filter.mpr ⟨by simp, hcz⟩) tail (hcol' c')
      · let P := (insert a (insert b U)).filter (fun v => col v = c)
        have haP : a ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, true_or, ↓reduceIte, Fin.ext_iff] at hm; exact hcz (Fin.ext hm.2)
        have hbP : b ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, or_true, ↓reduceIte, Fin.ext_iff] at hm; exact hcz (Fin.ext hm.2)
        have hPU : P ⊆ U := by
          intro v hv; have hvS := (Finset.mem_filter.mp hv).1
          exact ((Finset.mem_insert.mp hvS).resolve_left (fun h => haP (h ▸ hv)) |> Finset.mem_insert.mp).resolve_left (fun h => hbP (h ▸ hv))
        have hPsub : P ⊆ (insert (bin d a b) U).filter (fun v => col' v = c') := by
          intro v hv
          have hvU := hPU hv
          have hva : v ≠ a := fun h => haU (h ▸ hvU)
          have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
          have hvcol := (Finset.mem_filter.mp hv).2
          simp only [col, hva, hvb, or_self, ↓reduceIte, Fin.ext_iff] at hvcol
          exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hvU, Fin.ext hvcol⟩
        exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
def kwEdgeF (l : List Nat) (q : KwD) : Option (Nat × Nat) :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  bif only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
      only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b) then
    some (a, b)
  else none
private lemma only_in_live {l : List Nat} {T k p n a : Nat}
    (run : Live false (W T) k (l.map W).toFinset)
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), W a ∈ (l.map W).toFinset ∧
      bit ⟨p, hp⟩ (W a) = true ∧ bit ⟨n, hn⟩ (W a) = false ∧
      ∀ u ∈ (l.map W).toFinset, u ≠ W a → ¬(bit ⟨p, hp⟩ u = true ∧ bit ⟨n, hn⟩ u = false) := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  obtain ⟨v, hv, hpv, hnv⟩ := mono_row_difference run rfl (r := ⟨p, hp⟩) (s := ⟨n, hn⟩)
    (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  rw [bit_W] at hpv hnv
  have hxa : x = a := by
    rcases hl x hx with (h | h) | h
    · rw [h] at hpv; exact Bool.noConfusion hpv
    · rw [h] at hnv; exact Bool.noConfusion hnv
    · exact Nat.eq_of_beq_eq_true h
  subst hxa
  refine ⟨hp, hn, hv, by rw [bit_W]; exact hpv, by rw [bit_W]; exact hnv, ?_⟩
  intro u hu hne ⟨hpu, hnu⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  rw [bit_W] at hpu hnu
  rcases hl y hy with (h | h) | h
  · rw [h] at hpu; exact Bool.noConfusion hpu
  · rw [h] at hnu; exact Bool.noConfusion hnu
  · exact hne (by rw [Nat.eq_of_beq_eq_true h])
private lemma kwEdgeF_diff {T k m : Nat} {l : List Nat} (lt : ∀ x ∈ l, x < 2^128)
    (run : Live false (W T) k (l.map W).toFinset)
    {col : Sig → Fin m} (hcol : ∀ c : Fin m, KWIndep (l.map W).toFinset (W T) ((l.map W).toFinset.filter fun v => col v = c))
    {q : KwD} (hT : kwOK T q = true) {a b : Nat} (he : kwEdgeF l q = some (a, b)) :
    col (W a) ≠ col (W b) := by
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  dsimp only [kwEdgeF] at he
  cases hchk : (only l q.1 q.2.2.1 (findW l q.1 q.2.2.1) && only l q.2.2.2.1 q.2.1 (findW l q.1 q.2.2.1) &&
      only l q.1 q.2.2.2.2.1 (findW l q.1 q.2.2.2.2.1) && only l q.2.2.2.2.2 q.2.1 (findW l q.1 q.2.2.2.2.1) &&
      !(Nat.beq (findW l q.1 q.2.2.1) (findW l q.1 q.2.2.2.2.1)))
  · rw [hchk, Bool.cond_false] at he; cases he
  · rw [hchk, Bool.cond_true] at he
    have ha_eq : a = findW l q.1 q.2.2.1 := (Prod.mk.inj (Option.some.inj he)).1.symm
    have hb_eq : b = findW l q.1 q.2.2.2.2.1 := (Prod.mk.inj (Option.some.inj he)).2.symm
    subst ha_eq; subst hb_eq
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hne⟩ := hchk
    obtain ⟨hp, hna, haM, hpa1, hna1, ho1⟩ := only_in_live run h1 t1 t5
    obtain ⟨hpa, hn, _, hpa2, hna2, ho2⟩ := only_in_live run h2 t2 t4
    obtain ⟨_, hnb, hbM, hpb1, hnb1, ho3⟩ := only_in_live run h3 t1 t6
    obtain ⟨hpb, _, _, hpb2, hnb2, ho4⟩ := only_in_live run h4 t3 t4
    intro hceq
    let c := col (W (findW l q.1 q.2.2.1))
    obtain ⟨own, _, huniq, hrect, hcov⟩ := hcol c
    have haP : W (findW l q.1 q.2.2.1) ∈ (l.map W).toFinset.filter (fun v => col v = c) := Finset.mem_filter.mpr ⟨haM, rfl⟩
    have hbP : W (findW l q.1 q.2.2.2.2.1) ∈ (l.map W).toFinset.filter (fun v => col v = c) := Finset.mem_filter.mpr ⟨hbM, hceq.symm⟩
    have oa1 := hcov _ haP ⟨q.1, hp⟩ ⟨q.2.2.1, hna⟩ (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t5) hpa1 hna1 ho1
    have oa2 := hcov _ haP ⟨q.2.2.2.1, hpa⟩ ⟨q.2.1, hn⟩ (by rw [bit_W]; exact t2) (by rw [bit_W]; exact t4) hpa2 hna2 ho2
    have oa := hrect _ _ _ _ _ oa1 oa2
    have ob1 := hcov _ hbP ⟨q.1, hp⟩ ⟨q.2.2.2.2.1, hnb⟩ (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t6) hpb1 hnb1 ho3
    have ob2 := hcov _ hbP ⟨q.2.2.2.2.2, hpb⟩ ⟨q.2.1, hn⟩ (by rw [bit_W]; exact t3) (by rw [bit_W]; exact t4) hpb2 hnb2 ho4
    have ob := hrect _ _ _ _ _ ob1 ob2
    have hW := huniq _ _ _ _ oa ob
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n; unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have heq := W_inj (fw _ _) (fw _ _) hW
    rw [heq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
def kwK3 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 : Nat) : Bool :=
  match kwEdgeF l (kwAt e0), kwEdgeF l (kwAt e1), kwEdgeF l (kwAt e2) with
  | some (a, b), some (b', c), some (c', a') =>
    Nat.beq b b' && Nat.beq c c' && Nat.beq a a'
  | _, _, _ => false
theorem kwK3_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (nd : (l.map W).Nodup) (size : l.length = k) (lt : ∀ x ∈ l, x < 2^128)
    {e0 e1 e2 : Nat} (h0 : kwOK T (kwAt e0) = true) (h1 : kwOK T (kwAt e1) = true) (h2 : kwOK T (kwAt e2) = true)
    (h : kwK3 kwAt l e0 e1 e2 = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have hcard : (l.map W).toFinset.card = k := by rw [List.toFinset_card_of_nodup nd, List.length_map, size]
  have hle : k' + 2 - (l.map W).toFinset.card ≤ 2 := by omega
  obtain ⟨col, hcol⟩ := kwCover_live run
  unfold kwK3 at h
  cases r0 : kwEdgeF l (kwAt e0) with
  | none => rw [r0] at h; cases h
  | some p0 =>
    cases r1 : kwEdgeF l (kwAt e1) with
    | none => rw [r0, r1] at h; cases h
    | some p1 =>
      cases r2 : kwEdgeF l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h
        simp only [Bool.and_eq_true] at h
        have d0 := kwEdgeF_diff lt run hcol h0 r0
        have d1 := kwEdgeF_diff lt run hcol h1 r1
        have d2 := kwEdgeF_diff lt run hcol h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1.1] at d1
        rw [←Nat.eq_of_beq_eq_true h.1.2, ←Nat.eq_of_beq_eq_true h.2] at d2
        have c0 := (col (W p0.1)).isLt; have c1 := (col (W p0.2)).isLt; have c2 := (col (W p1.2)).isLt
        have n0 : (col (W p0.1)).val ≠ (col (W p0.2)).val := fun e => d0 (Fin.ext e)
        have n1 : (col (W p0.2)).val ≠ (col (W p1.2)).val := fun e => d1 (Fin.ext e)
        have n2 : (col (W p1.2)).val ≠ (col (W p0.1)).val := fun e => d2 (Fin.ext e)
        omega
def kwK4 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 e3 e4 e5 : Nat) : Bool :=
  match kwEdgeF l (kwAt e0), kwEdgeF l (kwAt e1), kwEdgeF l (kwAt e2),
        kwEdgeF l (kwAt e3), kwEdgeF l (kwAt e4), kwEdgeF l (kwAt e5) with
  | some (a, b), some (a1, c), some (a2, d), some (b1, c1), some (b2, d1), some (c2, d2) =>
    Nat.beq a a1 && Nat.beq a a2 && Nat.beq b b1 && Nat.beq b b2 && Nat.beq c c1 && Nat.beq c c2 && Nat.beq d d1 && Nat.beq d d2
  | _, _, _, _, _, _ => false
theorem kwK4_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (nd : (l.map W).Nodup) (size : l.length + 1 = k) (lt : ∀ x ∈ l, x < 2^128)
    {e0 e1 e2 e3 e4 e5 : Nat}
    (h0 : kwOK T (kwAt e0) = true) (h1 : kwOK T (kwAt e1) = true) (h2 : kwOK T (kwAt e2) = true)
    (h3 : kwOK T (kwAt e3) = true) (h4 : kwOK T (kwAt e4) = true) (h5 : kwOK T (kwAt e5) = true)
    (h : kwK4 kwAt l e0 e1 e2 e3 e4 e5 = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have hcard : (l.map W).toFinset.card + 1 = k := by rw [List.toFinset_card_of_nodup nd, List.length_map, size]
  have hle : k' + 2 - (l.map W).toFinset.card ≤ 3 := by omega
  obtain ⟨col, hcol⟩ := kwCover_live run
  unfold kwK4 at h
  cases r0 : kwEdgeF l (kwAt e0) with
  | none => rw [r0] at h; cases h
  | some p0 =>
  cases r1 : kwEdgeF l (kwAt e1) with
  | none => rw [r0, r1] at h; cases h
  | some p1 =>
  cases r2 : kwEdgeF l (kwAt e2) with
  | none => rw [r0, r1, r2] at h; cases h
  | some p2 =>
  cases r3 : kwEdgeF l (kwAt e3) with
  | none => rw [r0, r1, r2, r3] at h; cases h
  | some p3 =>
  cases r4 : kwEdgeF l (kwAt e4) with
  | none => rw [r0, r1, r2, r3, r4] at h; cases h
  | some p4 =>
  cases r5 : kwEdgeF l (kwAt e5) with
  | none => rw [r0, r1, r2, r3, r4, r5] at h; cases h
  | some p5 =>
    rw [r0, r1, r2, r3, r4, r5] at h
    simp only [Bool.and_eq_true] at h
    have d0 := kwEdgeF_diff lt run hcol h0 r0
    have d1 := kwEdgeF_diff lt run hcol h1 r1
    have d2 := kwEdgeF_diff lt run hcol h2 r2
    have d3 := kwEdgeF_diff lt run hcol h3 r3
    have d4 := kwEdgeF_diff lt run hcol h4 r4
    have d5 := kwEdgeF_diff lt run hcol h5 r5
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.1] at d1
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.2] at d2
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.1.2, ←Nat.eq_of_beq_eq_true h.1.1.1.2] at d3
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.2, ←Nat.eq_of_beq_eq_true h.1.2] at d4
    rw [←Nat.eq_of_beq_eq_true h.1.1.2, ←Nat.eq_of_beq_eq_true h.2] at d5
    have ca := (col (W p0.1)).isLt; have cb := (col (W p0.2)).isLt
    have cc := (col (W p1.2)).isLt; have cd := (col (W p2.2)).isLt
    have nab : (col (W p0.1)).val ≠ (col (W p0.2)).val := fun e => d0 (Fin.ext e)
    have nac : (col (W p0.1)).val ≠ (col (W p1.2)).val := fun e => d1 (Fin.ext e)
    have nad : (col (W p0.1)).val ≠ (col (W p2.2)).val := fun e => d2 (Fin.ext e)
    have nbc : (col (W p0.2)).val ≠ (col (W p1.2)).val := fun e => d3 (Fin.ext e)
    have nbd : (col (W p0.2)).val ≠ (col (W p2.2)).val := fun e => d4 (Fin.ext e)
    have ncd : (col (W p1.2)).val ≠ (col (W p2.2)).val := fun e => d5 (Fin.ext e)
    omega
def KWOwnU (S : Finset Sig) (T : Sig) (pol : Sig → Bool) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = pol v ∧ bit n v = !(pol v)) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
def KWRoomsU (S : Finset Sig) (T : Sig) : Prop :=
  ∃ pol owns, KWOwnU S T pol owns
def uPolA (d : Nat) (pz : Bool) : Bool := if d = 3 then !pz else pz
def uPolB (d : Nat) (pz : Bool) : Bool := if d = 2 then !pz else pz
def uPickA (d : Nat) (pz : Bool) (a : Sig) (p n : Row) : Prop :=
  if d = 0 then (if pz then bit n a = false else bit p a = false)
  else if d = 1 then (if pz then bit p a = true else bit n a = true)
  else if d = 2 then (if pz then bit n a = false else bit p a = false)
  else (if pz then bit n a = true else bit p a = true)
private lemma uPickA_valid {d : Nat} (hd : d < 4) (pz : Bool) (a b : Sig) (p n : Row)
    (hpz : bit p (bin d a b) = pz) (hnz : bit n (bin d a b) = !pz) :
    (uPickA d pz a p n → bit p a = uPolA d pz ∧ bit n a = !(uPolA d pz)) ∧
    (¬uPickA d pz a p n → bit p b = uPolB d pz ∧ bit n b = !(uPolB d pz)) := by
  rw [bit_bin] at hpz hnz
  have h4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;>
    cases pz <;> cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
    simp [uPickA, uPolA, uPolB, pa, na, pb, nb'] at hpz hnz ⊢
private lemma uPickA_rect {d : Nat} (pz : Bool) (a : Sig) (p n p' n' : Row) :
    (uPickA d pz a p n → uPickA d pz a p' n' → uPickA d pz a p n') ∧
    (¬uPickA d pz a p n → ¬uPickA d pz a p' n' → ¬uPickA d pz a p n') := by
  unfold uPickA
  split_ifs <;> exact ⟨fun h1 h2 => by assumption, fun h1 h2 => by assumption⟩
theorem kwLeafU (T : Sig) : KWRoomsU {T} T := by
  refine ⟨fun _ => true, fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨by simp, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn'⟩; exact ⟨rfl, hp, hn'⟩
theorem kwForkU {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 4)
    (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U) (hz : bin d a b ∉ U)
    (H : KWRoomsU (insert (bin d a b) U) T) : KWRoomsU (insert a (insert b U)) T := by
  classical
  obtain ⟨pol', own', htot', hval', huniq', hrect'⟩ := H
  let z := bin d a b
  let pz := pol' z
  let pol : Sig → Bool := fun v => if v = a then uPolA d pz else if v = b then uPolB d pz else pol' v
  let own : Sig → Row → Row → Prop := fun v p n =>
    (v ∈ U ∧ own' v p n) ∨
    (own' z p n ∧ ((v = a ∧ uPickA d pz a p n) ∨ (v = b ∧ ¬uPickA d pz a p n)))
  refine ⟨pol, own, ?_, ?_, ?_, ?_⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := htot' p n hp hn
    rcases Finset.mem_insert.mp (hval' v p n hv).1 with rfl | hvU
    · by_cases hpa : uPickA d pz a p n
      · exact ⟨a, Or.inr ⟨hv, Or.inl ⟨rfl, hpa⟩⟩⟩
      · exact ⟨b, Or.inr ⟨hv, Or.inr ⟨rfl, hpa⟩⟩⟩
    · exact ⟨v, Or.inl ⟨hvU, hv⟩⟩
  · intro v p n ho
    rcases ho with ⟨hvU, ho⟩ | ⟨ho, ⟨hveq, hpa⟩ | ⟨hveq, hpa⟩⟩
    · have hva : v ≠ a := fun h => ha (h ▸ hvU)
      have hvb : v ≠ b := fun h => hb (h ▸ hvU)
      obtain ⟨_, hpv, hnv⟩ := hval' v p n ho
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU), by simp [pol, hva, hvb, hpv, hnv]⟩
    · subst v
      obtain ⟨_, hpz, hnz⟩ := hval' z p n ho
      have hv := (uPickA_valid hd pz a b p n hpz hnz).1 hpa
      exact ⟨by simp, by simp [pol, hv.1, hv.2]⟩
    · subst v
      obtain ⟨_, hpz, hnz⟩ := hval' z p n ho
      have hv := (uPickA_valid hd pz a b p n hpz hnz).2 hpa
      exact ⟨by simp, by simp [pol, hab.symm, hv.1, hv.2]⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨hvU, ho1⟩ | ⟨ho1, ⟨hv, hpa1⟩ | ⟨hv, hpa1⟩⟩ <;>
      rcases h2 with ⟨hwU, ho2⟩ | ⟨ho2, ⟨hw, hpa2⟩ | ⟨hw, hpa2⟩⟩
    · exact huniq' v w p n ho1 ho2
    · have e := huniq' v z p n ho1 ho2; rw [e] at hvU; exact absurd hvU hz
    · have e := huniq' v z p n ho1 ho2; rw [e] at hvU; exact absurd hvU hz
    · have e := huniq' z w p n ho1 ho2; rw [←e] at hwU; exact absurd hwU hz
    · rw [hv, hw]
    · exact absurd hpa1 hpa2
    · have e := huniq' z w p n ho1 ho2; rw [←e] at hwU; exact absurd hwU hz
    · exact absurd hpa2 hpa1
    · rw [hv, hw]
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hvU, ho1⟩ | ⟨ho1, ⟨e1, hpa1⟩ | ⟨e1, hpa1⟩⟩ <;>
      rcases h2 with ⟨hwU, ho2⟩ | ⟨ho2, ⟨e2, hpa2⟩ | ⟨e2, hpa2⟩⟩
    · exact Or.inl ⟨hvU, hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ hvU) ha
    · exact absurd (e2 ▸ hvU) hb
    · exact absurd (e1 ▸ hwU) ha
    · exact Or.inr ⟨hrect' z p n p' n' ho1 ho2, Or.inl ⟨e1, (uPickA_rect pz a p n p' n').1 hpa1 hpa2⟩⟩
    · exact absurd (e1.symm.trans e2) hab
    · exact absurd (e1 ▸ hwU) hb
    · exact absurd (e1.symm.trans e2) hab.symm
    · exact Or.inr ⟨hrect' z p n p' n' ho1 ho2, Or.inr ⟨e1, (uPickA_rect pz a p n p' n').2 hpa1 hpa2⟩⟩
theorem kwTightU {T : Sig} {k : Nat} {S : Finset Sig} (run : Live true T k S) (tight : S.card = k + 1) :
    KWRoomsU S T := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, _⟩ := run
    exact kwLeafU T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    have hd4 : d < 4 := by rcases hd with h | ⟨_, h⟩ <;> omega
    exact kwForkU hd4 hab ha hb fresh (ih tail eq)
def KWSplitU (S : Finset Sig) (T : Sig) : Prop :=
  ∃ (A : Finset Sig) (g : Sig), A ⊆ S ∧ KWRoomsU A g ∧
    ∃ (pol0 : Sig → Bool) (own0 : Sig → Row → Row → Prop),
      (∀ v p n, own0 v p n → v ∈ S \ A ∧ bit p v = pol0 v ∧ bit n v = !(pol0 v)) ∧
      (∀ v w p n, own0 v p n → own0 w p n → v = w) ∧
      (∀ v p n p' n', own0 v p n → own0 v p' n' → own0 v p n') ∧
      (∀ p n, bit p T = true → bit n T = false → (∃ v, own0 v p n) ∨ bit p g ≠ bit n g)
private lemma kwSplitU_keep {T a b : Sig} {U : Finset Sig} {d : Nat} (hd : d < 4)
    (hab : a ≠ b) (haU : a ∈ U) (hbU : b ∉ U) (hzU : bin d a b ∉ U)
    (H : KWRoomsU (insert (bin d a b) U) T) : KWSplitU (insert a (insert b U)) T := by
  classical
  obtain ⟨pol', own', htot', hval', huniq', hrect'⟩ := H
  let z := bin d a b
  let pz := pol' z
  have hS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (Finset.mem_insert_of_mem haU)
  refine ⟨{a}, a, by simp, kwLeafU a, fun v => if v = b then uPolB d pz else pol' v,
    fun v p n => (v ∈ U.erase a ∧ own' v p n) ∨ (own' z p n ∧ v = b ∧ ¬uPickA d pz a p n), ?_, ?_, ?_, ?_⟩
  · intro v p n ho
    rcases ho with ⟨hv, ho⟩ | ⟨ho, hveq, hnb⟩
    · obtain ⟨hva, hvU⟩ := Finset.mem_erase.mp hv
      have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
      obtain ⟨_, hpv, hnv⟩ := hval' v p n ho
      exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU), by simp [hva]⟩, by simp [hvb, hpv, hnv]⟩
    · subst v
      obtain ⟨_, hpz, hnz⟩ := hval' z p n ho
      have hv := (uPickA_valid hd pz a b p n hpz hnz).2 hnb
      exact ⟨Finset.mem_sdiff.mpr ⟨by simp, by simp [hab.symm]⟩, by simp [hv.1, hv.2]⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, hv, _⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, hw, _⟩
    · exact huniq' v w p n ho1 ho2
    · have hvU : v ∈ U := Finset.mem_of_mem_erase hv; rw [huniq' v z p n ho1 ho2] at hvU; exact absurd hvU hzU
    · have hwU : w ∈ U := Finset.mem_of_mem_erase hw; rw [←huniq' z w p n ho1 ho2] at hwU; exact absurd hwU hzU
    · rw [hv, hw]
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, rfl, hnb1⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, e2, hnb2⟩
    · exact Or.inl ⟨hv, hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ Finset.mem_of_mem_erase hv) hbU
    · exact absurd (Finset.mem_of_mem_erase hw) hbU
    · exact Or.inr ⟨hrect' z p n p' n' ho1 ho2, rfl, (uPickA_rect pz a p n p' n').2 hnb1 hnb2⟩
  · intro p n hpT hnT
    obtain ⟨v, hv⟩ := htot' p n hpT hnT
    rcases Finset.mem_insert.mp (hval' v p n hv).1 with rfl | hvU
    · by_cases hpa : uPickA d pz a p n
      · right; obtain ⟨_, hpz, hnz⟩ := hval' z p n hv
        have ha1 := (uPickA_valid hd pz a b p n hpz hnz).1 hpa
        rw [ha1.1, ha1.2]; cases uPolA d pz <;> simp
      · left; exact ⟨b, Or.inr ⟨hv, rfl, hpa⟩⟩
    · by_cases hva : v = a
      · subst hva; right; obtain ⟨_, hpv, hnv⟩ := hval' v p n hv
        rw [hpv, hnv]; cases pol' v <;> simp
      · left; exact ⟨v, Or.inl ⟨Finset.mem_erase.mpr ⟨hva, hvU⟩, hv⟩⟩
theorem kwSplitU_live {T : Sig} {k : Nat} {S : Finset Sig} (run : Live true T k S) (hcard : S.card = k) :
    KWSplitU S T := by
  classical
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, _⟩ := run
    simp at hcard
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have hzU : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have hd4 : d < 4 := by rcases hd with h | ⟨_, h⟩ <;> omega
    have hcard' : (insert (bin d a b) U).card = U.card + 1 := Finset.card_insert_of_notMem hzU
    have li := live_size tail
    by_cases haU : a ∈ U
    · by_cases hbU : b ∈ U
      · rw [Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem haU] at hcard; omega
      · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem haU), Finset.card_insert_of_notMem hbU] at hcard
        exact kwSplitU_keep hd4 hab haU hbU hzU (kwTightU tail (by omega))
    · by_cases hbU : b ∈ U
      · rw [Finset.insert_eq_of_mem hbU, Finset.card_insert_of_notMem haU] at hcard
        have hfl := flip_flip hd
        have hfl4 : flipOp d < 4 := by rcases hfl.1 with h | ⟨_, h⟩ <;> omega
        have hbf : bin d a b = bin (flipOp d) b a := bin_flip hd a b
        have hzU' : bin (flipOp d) b a ∉ U := by rw [←hbf]; exact hzU
        have htail' : Live true T k (insert (bin (flipOp d) b a) U) := by rw [←hbf]; exact tail
        have hcard'' : (insert (bin (flipOp d) b a) U).card = k + 1 := by rw [←hbf]; omega
        rw [Finset.insert_comm a b U]
        exact kwSplitU_keep hfl4 hab.symm hbU haU hzU' (kwTightU htail' hcard'')
      · rw [Finset.card_insert_of_notMem (by simp [hab, haU]), Finset.card_insert_of_notMem hbU] at hcard
        obtain ⟨A, g, hAS', hAg, pol0, own0, hval0, huniq0, hrect0, hcov0⟩ := ih tail (by omega)
        set z := bin d a b
        by_cases hzA : z ∈ A
        · let A' := insert a (insert b (A.erase z))
          have hAEU : A.erase z ⊆ U := by
            intro v hv; obtain ⟨hvz, hvA⟩ := Finset.mem_erase.mp hv
            exact (Finset.mem_insert.mp (hAS' hvA)).resolve_left hvz
          have hAeq : insert z (A.erase z) = A := Finset.insert_erase hzA
          have hAg0 : KWRoomsU (insert (bin d a b) (A.erase z)) g := by change KWRoomsU (insert z (A.erase z)) g; rw [hAeq]; exact hAg
          have hAg' : KWRoomsU A' g := kwForkU hd4 hab (fun h => haU (hAEU h)) (fun h => hbU (hAEU h))
            (Finset.notMem_erase z A) hAg0
          have hsdiff : insert a (insert b U) \ A' = insert z U \ A := by
            ext v; simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
            constructor
            · rintro ⟨rfl | rfl | hvU, hva, hvb, hvA⟩
              · exact absurd rfl hva
              · exact absurd rfl hvb
              · exact ⟨Or.inr hvU, fun h => hvA ⟨fun e => hzU (e ▸ hvU), h⟩⟩
            · rintro ⟨rfl | hvU, hvA⟩
              · exact absurd hzA hvA
              · exact ⟨Or.inr (Or.inr hvU), fun e => haU (e ▸ hvU), fun e => hbU (e ▸ hvU), fun h => hvA h.2⟩
          refine ⟨A', g, ?_, hAg', pol0, own0, ?_, huniq0, hrect0, hcov0⟩
          · intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv1; simp
            rcases Finset.mem_insert.mp hv1 with rfl | hv2; simp
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hAEU hv2))
          · intro v p n ho; rw [hsdiff]; exact hval0 v p n ho
        · have hAU : A ⊆ U := fun v hv => (Finset.mem_insert.mp (hAS' hv)).resolve_left (fun e => hzA (e ▸ hv))
          have haA : a ∉ A := fun h => haU (hAU h)
          have hbA : b ∉ A := fun h => hbU (hAU h)
          let pz := pol0 z
          let pol : Sig → Bool := fun v => if v = a then uPolA d pz else if v = b then uPolB d pz else pol0 v
          let own : Sig → Row → Row → Prop := fun v p n =>
            (v ∈ U \ A ∧ own0 v p n) ∨
            (own0 z p n ∧ ((v = a ∧ uPickA d pz a p n) ∨ (v = b ∧ ¬uPickA d pz a p n)))
          refine ⟨A, g, fun v hv => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hAU hv)), hAg,
            pol, own, ?_, ?_, ?_, ?_⟩
          · intro v p n ho
            rcases ho with ⟨hvUA, ho⟩ | ⟨ho, ⟨hveq, hpa⟩ | ⟨hveq, hpa⟩⟩
            · obtain ⟨hvU, hvA⟩ := Finset.mem_sdiff.mp hvUA
              have hva : v ≠ a := fun h => haU (h ▸ hvU)
              have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
              obtain ⟨_, hpv, hnv⟩ := hval0 v p n ho
              exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU), hvA⟩, by simp [pol, hva, hvb, hpv, hnv]⟩
            · subst v
              obtain ⟨_, hpz, hnz⟩ := hval0 z p n ho
              have hv := (uPickA_valid hd4 pz a b p n hpz hnz).1 hpa
              exact ⟨Finset.mem_sdiff.mpr ⟨by simp, haA⟩, by simp [pol, hv.1, hv.2]⟩
            · subst v
              obtain ⟨_, hpz, hnz⟩ := hval0 z p n ho
              have hv := (uPickA_valid hd4 pz a b p n hpz hnz).2 hpa
              exact ⟨Finset.mem_sdiff.mpr ⟨by simp, hbA⟩, by simp [pol, hab.symm, hv.1, hv.2]⟩
          · intro v w p n h1 h2
            rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, ⟨hv, hpa1⟩ | ⟨hv, hpa1⟩⟩ <;>
              rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, ⟨hw, hpa2⟩ | ⟨hw, hpa2⟩⟩
            · exact huniq0 v w p n ho1 ho2
            · have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1; rw [huniq0 v z p n ho1 ho2] at hvU; exact absurd hvU hzU
            · have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1; rw [huniq0 v z p n ho1 ho2] at hvU; exact absurd hvU hzU
            · have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1; rw [←huniq0 z w p n ho1 ho2] at hwU; exact absurd hwU hzU
            · rw [hv, hw]
            · exact absurd hpa1 hpa2
            · have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1; rw [←huniq0 z w p n ho1 ho2] at hwU; exact absurd hwU hzU
            · exact absurd hpa2 hpa1
            · rw [hv, hw]
          · intro v p n p' n' h1 h2
            rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, ⟨e1, hpa1⟩ | ⟨e1, hpa1⟩⟩ <;>
              rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, ⟨e2, hpa2⟩ | ⟨e2, hpa2⟩⟩
            · exact Or.inl ⟨hv, hrect0 v p n p' n' ho1 ho2⟩
            · exact absurd (e2 ▸ (Finset.mem_sdiff.mp hv).1) haU
            · exact absurd (e2 ▸ (Finset.mem_sdiff.mp hv).1) hbU
            · exact absurd (e1 ▸ (Finset.mem_sdiff.mp hw).1) haU
            · exact Or.inr ⟨hrect0 z p n p' n' ho1 ho2, Or.inl ⟨e1, (uPickA_rect pz a p n p' n').1 hpa1 hpa2⟩⟩
            · exact absurd (e1.symm.trans e2) hab
            · exact absurd (e1 ▸ (Finset.mem_sdiff.mp hw).1) hbU
            · exact absurd (e1.symm.trans e2) hab.symm
            · exact Or.inr ⟨hrect0 z p n p' n' ho1 ho2, Or.inr ⟨e1, (uPickA_rect pz a p n p' n').2 hpa1 hpa2⟩⟩
          · intro p n hpT hnT
            rcases hcov0 p n hpT hnT with ⟨v, hv⟩ | hg
            · obtain ⟨hvSA, _, _⟩ := hval0 v p n hv
              obtain ⟨hvS', hvA⟩ := Finset.mem_sdiff.mp hvSA
              rcases Finset.mem_insert.mp hvS' with rfl | hvU
              · by_cases hpa : uPickA d pz a p n
                · exact Or.inl ⟨a, Or.inr ⟨hv, Or.inl ⟨rfl, hpa⟩⟩⟩
                · exact Or.inl ⟨b, Or.inr ⟨hv, Or.inr ⟨rfl, hpa⟩⟩⟩
              · exact Or.inl ⟨v, Or.inl ⟨Finset.mem_sdiff.mpr ⟨hvU, hvA⟩, hv⟩⟩
            · exact Or.inr hg
def onlyU (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => (Nat.testBit x p == Nat.testBit x n) || Nat.beq x a)
def findWU (l : List Nat) (p n : Nat) : Nat :=
  (l.find? (fun x => Nat.testBit x p != Nat.testBit x n)).getD 0
def kwPolU (l : List Nat) (q : KwD) : Option Nat :=
  let a := findWU l q.1 q.2.2.1
  bif onlyU l q.1 q.2.2.1 a && onlyU l q.2.2.2.1 q.2.1 a && (Nat.testBit a q.1 != Nat.testBit a q.2.2.2.1) then
    some a
  else none
def kwEdgeU (l : List Nat) (q : KwD) : Option (Nat × Nat) :=
  let a := findWU l q.1 q.2.2.1
  let b := findWU l q.1 q.2.2.2.2.1
  bif onlyU l q.1 q.2.2.1 a && onlyU l q.2.2.2.1 q.2.1 a && (Nat.testBit a q.1 == Nat.testBit a q.2.2.2.1) &&
      onlyU l q.1 q.2.2.2.2.1 b && onlyU l q.2.2.2.2.2 q.2.1 b && (Nat.testBit b q.1 == Nat.testBit b q.2.2.2.2.2) &&
      !(Nat.beq a b) then
    some (a, b)
  else none
def kwListU (l : List Nat) (q : KwD) : Bool :=
  bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then (kwPolU l q).isSome
  else (kwEdgeU l q).isSome
private lemma onlyU_own {l : List Nat} {T p n a : Nat} {pol : Sig → Bool} {own : Sig → Row → Row → Prop}
    (H : KWOwnU (l.map W).toFinset (W T) pol own)
    (h : onlyU l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), own (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [onlyU, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.1 ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.2.1 v _ _ hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with heq | hxa
  · rw [h1, h2] at heq; cases pol (W x) <;> simp at heq
  · rw [Nat.eq_of_beq_eq_true hxa] at hv; exact hv
private lemma findWU_lt {l : List Nat} (lt : ∀ x ∈ l, x < 2^128) (p n : Nat) : findWU l p n < 2^128 := by
  unfold findWU
  cases hf : l.find? (fun x => Nat.testBit x p != Nat.testBit x n) with
  | none => exact Nat.two_pow_pos 128
  | some x => exact lt x (List.mem_of_find?_eq_some hf)
theorem kwU0_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1)
    (lt : ∀ x ∈ l, x < 2^128) (q : KwD) (hT : kwOK T q = true) (h : kwListU l q = true) :
    Impossible true (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨pol, own, H⟩ := kwTightU run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  dsimp only [kwListU] at h
  cases hsent : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hsent, Bool.cond_false] at h
    dsimp only [kwEdgeU] at h
    cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1) && onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
        (Nat.testBit (findWU l q.1 q.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1) &&
        onlyU l q.1 q.2.2.2.2.1 (findWU l q.1 q.2.2.2.2.1) && onlyU l q.2.2.2.2.2 q.2.1 (findWU l q.1 q.2.2.2.2.1) &&
        (Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.2.2.2.2.2) &&
        !(Nat.beq (findWU l q.1 q.2.2.1) (findWU l q.1 q.2.2.2.2.1)))
    · rw [hchk, Bool.cond_false] at h; cases h
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, _⟩, h3⟩, h4⟩, _⟩, hne⟩ := hchk
      obtain ⟨_, _, oa1⟩ := onlyU_own H h1 t1 t5
      obtain ⟨_, _, oa2⟩ := onlyU_own H h2 t2 t4
      obtain ⟨_, _, ob1⟩ := onlyU_own H h3 t1 t6
      obtain ⟨_, _, ob2⟩ := onlyU_own H h4 t3 t4
      have ee := H.2.2.1 _ _ _ _ (H.2.2.2 _ _ _ _ _ oa1 oa2) (H.2.2.2 _ _ _ _ _ ob1 ob2)
      have heq := W_inj (findWU_lt lt _ _) (findWU_lt lt _ _) ee
      rw [heq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
  · rw [hsent, Bool.cond_true] at h
    dsimp only [kwPolU] at h
    cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1) && onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
        (Nat.testBit (findWU l q.1 q.2.2.1) q.1 != Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1))
    · rw [hchk, Bool.cond_false] at h; cases h
    · simp only [Bool.and_eq_true, bne_iff_ne] at hchk
      obtain ⟨⟨h1, h2⟩, hdiff⟩ := hchk
      obtain ⟨hp1, _, oa1⟩ := onlyU_own H h1 t1 t5
      obtain ⟨hp2, _, oa2⟩ := onlyU_own H h2 t2 t4
      have v1 := (H.2.1 _ _ _ oa1).2.1
      have v2 := (H.2.1 _ _ _ oa2).2.1
      rw [bit_W] at v1 v2
      exact hdiff (v1.trans v2.symm)
private lemma onlyU_split {l : List Nat} {T p n a : Nat} {A : Finset Sig} {g : Sig}
    {polA : Sig → Bool} {ownA : Sig → Row → Row → Prop}
    {pol0 : Sig → Bool} {own0 : Sig → Row → Row → Prop}
    (hAS : A ⊆ (l.map W).toFinset)
    (hAg : KWOwnU A g polA ownA)
    (hval0 : ∀ v p n, own0 v p n → v ∈ (l.map W).toFinset \ A ∧ bit p v = pol0 v ∧ bit n v = !(pol0 v))
    (hcov0 : ∀ p n, bit p (W T) = true → bit n (W T) = false → (∃ v, own0 v p n) ∨ bit p g ≠ bit n g)
    (h : onlyU l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128),
      (W a ∈ (l.map W).toFinset \ A ∧ own0 (W a) ⟨p, hp⟩ ⟨n, hn⟩) ∨
      (W a ∈ A ∧ ((bit ⟨p, hp⟩ g = true ∧ bit ⟨n, hn⟩ g = false ∧ ownA (W a) ⟨p, hp⟩ ⟨n, hn⟩) ∨
                  (bit ⟨p, hp⟩ g = false ∧ bit ⟨n, hn⟩ g = true ∧ ownA (W a) ⟨n, hn⟩ ⟨p, hp⟩))) := by
  simp only [onlyU, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  have huniq : ∀ v ∈ (l.map W).toFinset, bit ⟨p, hp⟩ v ≠ bit ⟨n, hn⟩ v → v = W a := by
    intro v hv hne
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W, bit_W] at hne
    rcases hl x hx with heq | hxa
    · exact absurd heq hne
    · rw [Nat.eq_of_beq_eq_true hxa]
  rcases hcov0 ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn) with ⟨v, hv⟩ | hg
  · obtain ⟨hvSA, h1, h2⟩ := hval0 v _ _ hv
    have hne : bit ⟨p, hp⟩ v ≠ bit ⟨n, hn⟩ v := by rw [h1, h2]; cases pol0 v <;> simp
    have hva : v = W a := huniq v (Finset.mem_sdiff.mp hvSA).1 hne
    subst hva; exact Or.inl ⟨hvSA, hv⟩
  · cases hpg : bit ⟨p, hp⟩ g <;> cases hng : bit ⟨n, hn⟩ g
    · exact absurd (hpg.trans hng.symm) hg
    · obtain ⟨v, hv⟩ := hAg.1 ⟨n, hn⟩ ⟨p, hp⟩ hng hpg
      obtain ⟨hvA, h1, h2⟩ := hAg.2.1 v _ _ hv
      have hne : bit ⟨p, hp⟩ v ≠ bit ⟨n, hn⟩ v := by rw [h1, h2]; cases polA v <;> simp
      have hva : v = W a := huniq v (hAS hvA) hne
      subst hva; exact Or.inr ⟨hvA, Or.inr ⟨rfl, rfl, hv⟩⟩
    · obtain ⟨v, hv⟩ := hAg.1 ⟨p, hp⟩ ⟨n, hn⟩ hpg hng
      obtain ⟨hvA, h1, h2⟩ := hAg.2.1 v _ _ hv
      have hne : bit ⟨p, hp⟩ v ≠ bit ⟨n, hn⟩ v := by rw [h1, h2]; cases polA v <;> simp
      have hva : v = W a := huniq v (hAS hvA) hne
      subst hva; exact Or.inr ⟨hvA, Or.inl ⟨rfl, rfl, hv⟩⟩
    · exact absurd (hpg.trans hng.symm) hg
private lemma kwPolU_in_A {l : List Nat} {T a : Nat} {A : Finset Sig} {g : Sig}
    {polA : Sig → Bool} {ownA : Sig → Row → Row → Prop}
    {pol0 : Sig → Bool} {own0 : Sig → Row → Row → Prop}
    (hAS : A ⊆ (l.map W).toFinset)
    (hAg : KWOwnU A g polA ownA)
    (hval0 : ∀ v p n, own0 v p n → v ∈ (l.map W).toFinset \ A ∧ bit p v = pol0 v ∧ bit n v = !(pol0 v))
    (hcov0 : ∀ p n, bit p (W T) = true → bit n (W T) = false → (∃ v, own0 v p n) ∨ bit p g ≠ bit n g)
    {q : KwD} (hT : kwOK T q = true) (hp : kwPolU l q = some a) : W a ∈ A := by
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, _⟩, t4⟩, t5⟩, _⟩ := hT
  dsimp only [kwPolU] at hp
  cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1) && onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
      (Nat.testBit (findWU l q.1 q.2.2.1) q.1 != Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1))
  · rw [hchk, Bool.cond_false] at hp; cases hp
  · rw [hchk, Bool.cond_true] at hp
    have ha_eq : a = findWU l q.1 q.2.2.1 := (Option.some.inj hp).symm
    subst ha_eq
    simp only [Bool.and_eq_true, bne_iff_ne] at hchk
    obtain ⟨⟨h1, h2⟩, hdiff⟩ := hchk
    obtain ⟨hp1, _, r1⟩ := onlyU_split hAS hAg hval0 hcov0 h1 t1 t5
    obtain ⟨hp2, _, r2⟩ := onlyU_split hAS hAg hval0 hcov0 h2 t2 t4
    rcases r1 with ⟨hSA1, ho1⟩ | ⟨hA1, _⟩
    · rcases r2 with ⟨_, ho2⟩ | ⟨hA2, _⟩
      · have v1 := (hval0 _ _ _ ho1).2.1
        have v2 := (hval0 _ _ _ ho2).2.1
        rw [bit_W] at v1 v2
        exact False.elim (hdiff (v1.trans v2.symm))
      · exact hA2
    · exact hA1
private lemma kwEdgeU_diff {l : List Nat} {T a b : Nat} {A : Finset Sig} {g : Sig}
    {polA : Sig → Bool} {ownA : Sig → Row → Row → Prop}
    {pol0 : Sig → Bool} {own0 : Sig → Row → Row → Prop}
    (lt : ∀ x ∈ l, x < 2^128)
    (hAS : A ⊆ (l.map W).toFinset)
    (hAg : KWOwnU A g polA ownA)
    (hval0 : ∀ v p n, own0 v p n → v ∈ (l.map W).toFinset \ A ∧ bit p v = pol0 v ∧ bit n v = !(pol0 v))
    (huniq0 : ∀ v w p n, own0 v p n → own0 w p n → v = w)
    (hrect0 : ∀ v p n p' n', own0 v p n → own0 v p' n' → own0 v p n')
    (hcov0 : ∀ p n, bit p (W T) = true → bit n (W T) = false → (∃ v, own0 v p n) ∨ bit p g ≠ bit n g)
    {q : KwD} (hT : kwOK T q = true) (he : kwEdgeU l q = some (a, b)) :
    (W a ∈ A) ↔ (W b ∉ A) := by
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  dsimp only [kwEdgeU] at he
  cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1) && onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
      (Nat.testBit (findWU l q.1 q.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1) &&
      onlyU l q.1 q.2.2.2.2.1 (findWU l q.1 q.2.2.2.2.1) && onlyU l q.2.2.2.2.2 q.2.1 (findWU l q.1 q.2.2.2.2.1) &&
      (Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.2.2.2.2.2) &&
      !(Nat.beq (findWU l q.1 q.2.2.1) (findWU l q.1 q.2.2.2.2.1)))
  · rw [hchk, Bool.cond_false] at he; cases he
  · rw [hchk, Bool.cond_true] at he
    have ha_eq : a = findWU l q.1 q.2.2.1 := (Prod.mk.inj (Option.some.inj he)).1.symm
    have hb_eq : b = findWU l q.1 q.2.2.2.2.1 := (Prod.mk.inj (Option.some.inj he)).2.symm
    subst ha_eq; subst hb_eq
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, hpa_eq⟩, h3⟩, h4⟩, hpb_eq⟩, hne⟩ := hchk
    have hWne : W (findWU l q.1 q.2.2.1) ≠ W (findWU l q.1 q.2.2.2.2.1) := by
      intro ee; have := W_inj (findWU_lt lt _ _) (findWU_lt lt _ _) ee
      rw [this, Nat.beq_refl] at hne; exact Bool.noConfusion hne
    obtain ⟨hp, hna, ra1⟩ := onlyU_split hAS hAg hval0 hcov0 h1 t1 t5
    obtain ⟨hpa, hn, ra2⟩ := onlyU_split hAS hAg hval0 hcov0 h2 t2 t4
    obtain ⟨_, hnb, rb1⟩ := onlyU_split hAS hAg hval0 hcov0 h3 t1 t6
    obtain ⟨hpb, _, rb2⟩ := onlyU_split hAS hAg hval0 hcov0 h4 t3 t4
    have hA_claim : ∀ (x : Nat) (hxA : W x ∈ A) (hxe : Nat.testBit x q.1 = Nat.testBit x q.2.2.2.1)
        (r1 : (bit ⟨q.1, hp⟩ g = true ∧ bit ⟨q.2.2.1, hna⟩ g = false ∧ ownA (W x) ⟨q.1, hp⟩ ⟨q.2.2.1, hna⟩) ∨
              (bit ⟨q.1, hp⟩ g = false ∧ bit ⟨q.2.2.1, hna⟩ g = true ∧ ownA (W x) ⟨q.2.2.1, hna⟩ ⟨q.1, hp⟩))
        (r2 : (bit ⟨q.2.2.2.1, hpa⟩ g = true ∧ bit ⟨q.2.1, hn⟩ g = false ∧ ownA (W x) ⟨q.2.2.2.1, hpa⟩ ⟨q.2.1, hn⟩) ∨
              (bit ⟨q.2.2.2.1, hpa⟩ g = false ∧ bit ⟨q.2.1, hn⟩ g = true ∧ ownA (W x) ⟨q.2.1, hn⟩ ⟨q.2.2.2.1, hpa⟩)),
        (bit ⟨q.1, hp⟩ g = true ∧ ownA (W x) ⟨q.1, hp⟩ ⟨q.2.1, hn⟩) ∨
        (bit ⟨q.1, hp⟩ g = false ∧ ownA (W x) ⟨q.2.1, hn⟩ ⟨q.1, hp⟩) := by
      intro x _ hxe r1 r2
      rcases r1 with ⟨hpg, _, o1⟩ | ⟨hpg, _, o1⟩ <;> rcases r2 with ⟨_, _, o2⟩ | ⟨_, _, o2⟩
      · exact Or.inl ⟨hpg, hAg.2.2.2 _ _ _ _ _ o1 o2⟩
      · have v1 := (hAg.2.1 _ _ _ o1).2.1; have v2 := (hAg.2.1 _ _ _ o2).2.2
        rw [bit_W] at v1 v2; rw [hxe, v2] at v1; cases polA (W x) <;> simp at v1
      · have v1 := (hAg.2.1 _ _ _ o1).2.2; have v2 := (hAg.2.1 _ _ _ o2).2.1
        rw [bit_W] at v1 v2; rw [hxe, v2] at v1; cases polA (W x) <;> simp at v1
      · exact Or.inr ⟨hpg, hAg.2.2.2 _ _ _ _ _ o2 o1⟩
    constructor
    · intro haA hbA
      rcases ra1 with ⟨hSA, _⟩ | ⟨_, ra1'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 haA
      rcases ra2 with ⟨hSA, _⟩ | ⟨_, ra2'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 haA
      rcases rb1 with ⟨hSA, _⟩ | ⟨_, rb1'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 hbA
      rcases rb2 with ⟨hSA, _⟩ | ⟨_, rb2'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 hbA
      have ha_o := hA_claim _ haA hpa_eq ra1' ra2'
      have hb_o : (bit ⟨q.1, hp⟩ g = true ∧ ownA (W (findWU l q.1 q.2.2.2.2.1)) ⟨q.1, hp⟩ ⟨q.2.1, hn⟩) ∨
                  (bit ⟨q.1, hp⟩ g = false ∧ ownA (W (findWU l q.1 q.2.2.2.2.1)) ⟨q.2.1, hn⟩ ⟨q.1, hp⟩) := by
        rcases rb1' with ⟨hpg, _, o1⟩ | ⟨hpg, _, o1⟩ <;> rcases rb2' with ⟨_, _, o2⟩ | ⟨_, _, o2⟩
        · exact Or.inl ⟨hpg, hAg.2.2.2 _ _ _ _ _ o1 o2⟩
        · have v1 := (hAg.2.1 _ _ _ o1).2.1; have v2 := (hAg.2.1 _ _ _ o2).2.2
          rw [bit_W] at v1 v2; rw [hpb_eq, v2] at v1; cases polA (W (findWU l q.1 q.2.2.2.2.1)) <;> simp at v1
        · have v1 := (hAg.2.1 _ _ _ o1).2.2; have v2 := (hAg.2.1 _ _ _ o2).2.1
          rw [bit_W] at v1 v2; rw [hpb_eq, v2] at v1; cases polA (W (findWU l q.1 q.2.2.2.2.1)) <;> simp at v1
        · exact Or.inr ⟨hpg, hAg.2.2.2 _ _ _ _ _ o2 o1⟩
      rcases ha_o with ⟨hg1, oa⟩ | ⟨hg1, oa⟩ <;> rcases hb_o with ⟨hg2, ob⟩ | ⟨hg2, ob⟩
      · exact hWne (hAg.2.2.1 _ _ _ _ oa ob)
      · rw [hg1] at hg2; cases hg2
      · rw [hg1] at hg2; cases hg2
      · exact hWne (hAg.2.2.1 _ _ _ _ oa ob)
    · intro hbNA
      by_contra haNA
      rcases ra1 with ⟨_, oa1⟩ | ⟨hA, _⟩
      · rcases ra2 with ⟨_, oa2⟩ | ⟨hA, _⟩
        · rcases rb1 with ⟨_, ob1⟩ | ⟨hA, _⟩
          · rcases rb2 with ⟨_, ob2⟩ | ⟨hA, _⟩
            · exact hWne (huniq0 _ _ _ _ (hrect0 _ _ _ _ _ oa1 oa2) (hrect0 _ _ _ _ _ ob1 ob2))
            · exact hbNA hA
          · exact hbNA hA
        · exact haNA hA
      · exact haNA hA
def kwU1 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 : Nat) : Bool :=
  let q0 := kwAt e0
  bif Nat.beq q0.1 q0.2.2.2.2.2 && Nat.beq q0.2.1 q0.2.2.2.2.1 then
    match kwPolU l q0, kwPolU l (kwAt e1), kwEdgeU l (kwAt e2) with
    | some a, some b, some (a', b') => Nat.beq a a' && Nat.beq b b'
    | _, _, _ => false
  else
    match kwEdgeU l q0, kwEdgeU l (kwAt e1), kwEdgeU l (kwAt e2) with
    | some (a, b), some (b', c), some (c', a') => Nat.beq b b' && Nat.beq c c' && Nat.beq a a'
    | _, _, _ => false
theorem kwU1_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (nd : (l.map W).Nodup) (size : l.length = k) (lt : ∀ x ∈ l, x < 2^128)
    {e0 e1 e2 : Nat} (h0 : kwOK T (kwAt e0) = true) (h1 : kwOK T (kwAt e1) = true) (h2 : kwOK T (kwAt e2) = true)
    (h : kwU1 kwAt l e0 e1 e2 = true) : Impossible true (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  have hcard : (l.map W).toFinset.card = k := by rw [List.toFinset_card_of_nodup nd, List.length_map, size]
  have hk_cases : k' + 1 = k ∨ k' = k := by omega
  rcases hk_cases with htight | heq
  ·
    obtain ⟨pol, own, H⟩ := kwTightU run (by omega)
    have hKWS : KWSplitU (l.map W).toFinset (W T) := by
      refine ⟨∅, zero, Finset.empty_subset _, ⟨fun _ => true, fun _ _ _ => False, ?_, ?_, ?_, ?_⟩,
        pol, own, ?_, H.2.2.1, H.2.2.2, ?_⟩
      · intro p n hp _; rw [bit_zero] at hp; cases hp
      · intro _ _ _ h; exact False.elim h
      · intro _ _ _ _ h; exact False.elim h
      · intro _ _ _ _ _ h; exact False.elim h
      · intro v p n ho; obtain ⟨hv, h1, h2⟩ := H.2.1 v p n ho; exact ⟨by simp [hv], h1, h2⟩
      · intro p n hp hn; exact Or.inl (H.1 p n hp hn)
    obtain ⟨A, g, hAS, ⟨polA, ownA, hAg⟩, pol0, own0, hval0, huniq0, hrect0, hcov0⟩ := hKWS
    dsimp only [kwU1] at h
    cases hsent : (Nat.beq (kwAt e0).1 (kwAt e0).2.2.2.2.2 && Nat.beq (kwAt e0).2.1 (kwAt e0).2.2.2.2.1)
    · rw [hsent, Bool.cond_false] at h
      cases r0 : kwEdgeU l (kwAt e0) with
      | none => rw [r0] at h; cases h
      | some p0 =>
      cases r1 : kwEdgeU l (kwAt e1) with
      | none => rw [r0, r1] at h; cases h
      | some p1 =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h; simp only [Bool.and_eq_true] at h
        have d0 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h0 r0
        have d1 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h1 r1
        have d2 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1.1] at d1
        rw [←Nat.eq_of_beq_eq_true h.1.2, ←Nat.eq_of_beq_eq_true h.2] at d2
        tauto
    · rw [hsent, Bool.cond_true] at h
      cases r0 : kwPolU l (kwAt e0) with
      | none => rw [r0] at h; cases h
      | some a =>
      cases r1 : kwPolU l (kwAt e1) with
      | none => rw [r0, r1] at h; cases h
      | some b =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h; simp only [Bool.and_eq_true] at h
        have ha := kwPolU_in_A hAS hAg hval0 hcov0 h0 r0
        have hb := kwPolU_in_A hAS hAg hval0 hcov0 h1 r1
        have de := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1, ←Nat.eq_of_beq_eq_true h.2] at de
        tauto
  · obtain ⟨A, g, hAS, ⟨polA, ownA, hAg⟩, pol0, own0, hval0, huniq0, hrect0, hcov0⟩ := kwSplitU_live run (by omega)
    dsimp only [kwU1] at h
    cases hsent : (Nat.beq (kwAt e0).1 (kwAt e0).2.2.2.2.2 && Nat.beq (kwAt e0).2.1 (kwAt e0).2.2.2.2.1)
    · rw [hsent, Bool.cond_false] at h
      cases r0 : kwEdgeU l (kwAt e0) with
      | none => rw [r0] at h; cases h
      | some p0 =>
      cases r1 : kwEdgeU l (kwAt e1) with
      | none => rw [r0, r1] at h; cases h
      | some p1 =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h; simp only [Bool.and_eq_true] at h
        have d0 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h0 r0
        have d1 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h1 r1
        have d2 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1.1] at d1
        rw [←Nat.eq_of_beq_eq_true h.1.2, ←Nat.eq_of_beq_eq_true h.2] at d2
        tauto
    · rw [hsent, Bool.cond_true] at h
      cases r0 : kwPolU l (kwAt e0) with
      | none => rw [r0] at h; cases h
      | some a =>
      cases r1 : kwPolU l (kwAt e1) with
      | none => rw [r0, r1] at h; cases h
      | some b =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h; simp only [Bool.and_eq_true] at h
        have ha := kwPolU_in_A hAS hAg hval0 hcov0 h0 r0
        have hb := kwPolU_in_A hAS hAg hval0 hcov0 h1 r1
        have de := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1, ←Nat.eq_of_beq_eq_true h.2] at de
        tauto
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
  nKcs : Nat
  kcAt : Nat → List Nat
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
def kcCheck (u : Bool) (k : Nat) (kwAt : Nat → KwD) (kd : List Nat) : List Nat → Bool
  | [e0, e1, e2] => Nat.beq kd.length k && (bif u then kwU1 kwAt kd e0 e1 e2 else kwK3 kwAt kd e0 e1 e2)
  | [e0, e1, e2, e3, e4, e5] => !u && Nat.beq (Nat.add kd.length 1) k && kwK4 kwAt kd e0 e1 e2 e3 e4 e5
  | _ => false
def hintOK (u : Bool) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 2000 then
    Nat.blt i t.nCuts && cutEval u k rest a b z ka kb (t.cutAt i)
  else bif Nat.blt i 10000 then
    let j := i - 2000
    let kd := kidN rest a b z ka kb
    Nat.blt j t.nKws && Nat.beq kd.length (k+1) && (bif u then kwListU kd (t.kwAt j) else kwList kd (t.kwAt j))
  else bif Nat.blt i 30000 then
    let j := i - 10000
    let kd := kidN rest a b z ka kb
    Nat.blt j t.nKcs && kcCheck u k t.kwAt kd (t.kcAt j)
  else
    let code := i - 30000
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
def kidOK (u : Bool) (k rlen : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (pCuts : List PCutV) (pRest : List (Nat × Nat × Nat)) (rest : List Nat) (hints : List (Nat × Nat))
    (a b z oBase : Nat) (kk : Bool × Bool × Nat) : Bool :=
  Nat.blt k (Nat.add rlen (Nat.add (bl kk.1) (bl kk.2.1))) ||
  hints.any (fun ch => (Nat.beq ch.1 0 || Nat.beq ch.1 (Nat.add oBase kk.2.2)) &&
    hintOK u k nextN nextAt t rest a b z kk.1 kk.2.1 ch.2) ||
  pCuts.any (pCutEval u k z kk.1 kk.2.1) ||
  pRest.any (fun r => sepFast u r.2.1 r.2.2 a b z kk.1 kk.2.1)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (T : Nat) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (shCuts : List CutV) (s : List Nat) (p : Nat × Nat × List Nat) (hints : List (Nat × Nat)) : Bool :=
  let rlen := p.2.2.length
  let pRest := sepPair u T t.posRows p.2.2
  let pCuts := prepCuts u shCuts p.2.2 p.1 p.2.1
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let oBase := Nat.add (Nat.mul o 4) 1
      keepsIdx.all (kidOK u k rlen nextN nextAt t pCuts pRest p.2.2 hints p.1 p.2.1 z oBase)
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
  (∀ i < t.nKcs, (t.kcAt i).all (fun e => Nat.blt e t.nKws) = true) ∧
  (∀ i < t.nPerms, symOK T (t.permAt i) = true)
theorem FTabsP.c {u R T t} (h : FTabsP u R T t) : ∀ i < t.nCuts, CutP u R T (t.cutAt i) := h.1
theorem FTabsP.s {u R T t} (h : FTabsP u R T t) : t.posRows.all (posOK T) = true := h.2.1
theorem FTabsP.k {u R T t} (h : FTabsP u R T t) : ∀ i < t.nKws, kwOK T (t.kwAt i) = true := h.2.2.1
theorem FTabsP.kc {u R T t} (h : FTabsP u R T t) : ∀ i < t.nKcs, (t.kcAt i).all (fun e => Nat.blt e t.nKws) = true := h.2.2.2.1
theorem FTabsP.p {u R T t} (h : FTabsP u R T t) : ∀ i < t.nPerms, symOK T (t.permAt i) = true := h.2.2.2.2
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
      cases h1 : Nat.blt i 2000
      · rw [h1,Bool.cond_false] at hi
        cases h2 : Nat.blt i 10000
        · rw [h2,Bool.cond_false] at hi
          cases h3 : Nat.blt i 30000
          · rw [h3,Bool.cond_false] at hi
            simp only [Bool.and_eq_true, Nat.blt_eq] at hi
            obtain ⟨⟨hpi, hnj⟩, he⟩ := hi
            rw [←kid_fin]
            cases hpl : (t.permAt ((i - 30000) % t.nPerms)).isEmpty
            · rw [hpl, Bool.cond_false] at he
              apply perm_sound (t.permAt ((i - 30000) % t.nPerms)) (ht.p _ hpi)
              have : (((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map (permN (t.permAt ((i - 30000) % t.nPerms)))).map W).toFinset = ((nextAt ((i - 30000) / t.nPerms)).map W).toFinset := by
                rw [←beqL_ok he]
                ext v
                simp only [List.mem_toFinset,List.mem_map,mem_sortN]
              rw [this]
              exact hn _ hnj
            · rw [hpl, Bool.cond_true] at he
              rw [beqL_ok he]
              exact hn _ hnj
          · rw [h3,Bool.cond_true] at hi
            simp only [Bool.and_eq_true, Nat.blt_eq] at hi
            obtain ⟨hlt_kc, hkc⟩ := hi
            have hall := List.all_eq_true.mp (ht.kc _ hlt_kc)
            rw [←kid_fin]
            cases hkl : t.kcAt (i - 10000) with
            | nil => rw [hkl] at hkc; cases hkc
            | cons e0 l1 =>
              cases l1 with
              | nil => rw [hkl] at hkc; cases hkc
              | cons e1 l2 =>
                cases l2 with
                | nil => rw [hkl] at hkc; cases hkc
                | cons e2 l3 =>
                  cases l3 with
                  | nil =>
                    rw [hkl] at hkc hall
                    simp only [kcCheck, Bool.and_eq_true] at hkc
                    have sz := Nat.eq_of_beq_eq_true hkc.1
                    have he0 := ht.k e0 (Nat.blt_eq.mp (hall e0 (by simp)))
                    have he1 := ht.k e1 (Nat.blt_eq.mp (hall e1 (by simp)))
                    have he2 := ht.k e2 (Nat.blt_eq.mp (hall e2 (by simp)))
                    cases u
                    · exact kwK3_sound nd' sz sub he0 he1 he2 hkc.2
                    · exact kwU1_sound nd' sz sub he0 he1 he2 hkc.2
                  | cons e3 l4 =>
                    cases l4 with
                    | nil => rw [hkl] at hkc; cases hkc
                    | cons e4 l5 =>
                      cases l5 with
                      | nil => rw [hkl] at hkc; cases hkc
                      | cons e5 l6 =>
                        cases l6 with
                        | nil =>
                          rw [hkl] at hkc hall
                          simp only [kcCheck, Bool.and_eq_true, Bool.not_eq_true'] at hkc
                          obtain ⟨⟨hu, hlen⟩, hk4⟩ := hkc
                          have sz := Nat.eq_of_beq_eq_true hlen
                          have he0 := ht.k e0 (Nat.blt_eq.mp (hall e0 (by simp)))
                          have he1 := ht.k e1 (Nat.blt_eq.mp (hall e1 (by simp)))
                          have he2 := ht.k e2 (Nat.blt_eq.mp (hall e2 (by simp)))
                          have he3 := ht.k e3 (Nat.blt_eq.mp (hall e3 (by simp)))
                          have he4 := ht.k e4 (Nat.blt_eq.mp (hall e4 (by simp)))
                          have he5 := ht.k e5 (Nat.blt_eq.mp (hall e5 (by simp)))
                          subst hu
                          exact kwK4_sound nd' sz sub he0 he1 he2 he3 he4 he5 hk4
                        | cons _ _ => rw [hkl] at hkc; cases hkc
        · rw [h2,Bool.cond_true] at hi
          simp only [Bool.and_eq_true, Nat.blt_eq] at hi
          obtain ⟨⟨hlt_kw, hlen⟩, hkw⟩ := hi
          rw [←kid_fin]
          have sz := Nat.eq_of_beq_eq_true hlen
          cases u
          · exact kw_sound nd' sz sub (t.kwAt (i - 2000)) (ht.k _ hlt_kw) hkw
          · exact kwU0_sound nd' sz sub (t.kwAt (i - 2000)) (ht.k _ hlt_kw) hkw
      · rw [h1,Bool.cond_true] at hi
        simp only [Bool.and_eq_true, Nat.blt_eq] at hi
        exact cut_sound (ht.c _ hi.1) (opk ho4) nk hi.2
    · obtain ⟨c, hc, hce⟩ := pCutEval_sound hk
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      have hlt : i < t.nCuts := Nat.blt_eq.mp (List.mem_filter.mp hi).2
      exact cut_sound (ht.c i hlt) (opk ho4) nk hce
    · exact sepFast_sound b.lt ht.s hk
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

noncomputable def swT : BTree Nat := TN (TN (TN (TN (TN (
  TL [dup64 0xaaaaaaaaaaaaaaaa,dup64 0xcccccccccccccccc,dup64 0xf0f0f0f0f0f0f0f0,dup64 0xff00ff00ff00ff00,dup64 0xffff0000ffff0000,dup64 0xffffffff00000000,dup64 0xaa00aa00aa00aa,dup64 0xfff0f0f0fff0f0f0]) (
  TL [dup64 0xa0a0a0a0a0a0a0a0,dup64 0xffffffffaaaaaaaa,dup64 0xfcfcfcfcfcfcfcfc,dup64 0xcccccccc00000000,dup64 0xffffffffcccccccc,dup64 0xf000f000f000f000,dup64 0xf0f00000f0f00000,dup64 0xf0f0f0f000000000])) (
  TL [dup64 0xff00aa00ff00aa00,mk128 0xffffaaaaffffaaaa 0,dup64 0xffaaffaaff00ff00,dup64 0xeaeaeaeac0c0c0c0,mk128 0xfff0fff0fff0fff0 0,mk128 0xfafafafaf0f0f0f0 0xaaaaaaaa00000000,mk128 0xfff0fff0fff0fff0 0xff00ff00ff00ff00,mk128 0xffffff00ffffff00 0xff00ff00ff00ff00])) (TN (
  TL [dup64 0x3333000033330000,dup64 0xffffff00ffffff00,dup64 0xff000000ff00,dup64 0x7777000077770000,mk128 0xffffffffffffffff 0,dup64 0xa0a0a0a0a0a0a0a,dup64 0xaaaaaaaa00000000,dup64 0xaaaaaaaa]) (
  TL [dup64 0xe0e0e0e0e0e0e0e0,dup64 0xeeeeeeee00000000,dup64 0xfafafafa00000000,dup64 0xfaf0faf0faf0faf0,dup64 0xffffffffaa00aa00,dup64 0xffaaffaa00000000,dup64 0xcccc8888cccc8888,dup64 0xffffaaaa00000000]))) (TN (TN (
  TL [dup64 0xff000000ff0000,dup64 0xaaaa0000aaaa0000,dup64 0x5555000055550000,dup64 0xeeeeaaaaeeeeaaaa,dup64 0xaaaa8888aaaa8888,dup64 0xffaaaaaaffaaaaaa,dup64 0xaaaaaa00aaaaaa00,dup64 0x8888888888888888]) (
  TL [mk128 0xff00ff00ff00ff00 0,mk128 0xffffccccffffcccc 0,mk128 0xffffffccffffffcc 0xff00ff00ff00ff00,mk128 0xff00cc00ff00cc00 0,mk128 0xffccffccffccffcc 0xff00ff00ff00ff00,mk128 0xcccc0000cccc0000 0,mk128 0xffffccccffffcccc 0xffff0000ffff0000,mk128 0xaaaa8888aaaa8888 0xaaaa0000aaaa0000])) (TN (
  TL [mk128 0xcccccccccccccccc 0,mk128 0xfff00000fff00000 0,mk128 0xfff0f0f0fff0f0f0 0,dup64 0xaaaaaaaaaa00aa00,mk128 0xffff8888ffff8888 0x8888888888888888,dup64 0xee00ee00ee00ee00,mk128 0xeeee0000eeee0000 0,mk128 0xeeeeeeeeeeeeeeee 0]) (
  TL [dup64 0xffffffffcc00cc00,dup64 0xcc00cc00cc00cc00,dup64 0xaa88aa88aa88aa88,dup64 0xffccffccffccffcc,dup64 0xf0f0c0c0f0f0c0c0,dup64 0xffffcccc00000000,dup64 0xfffff000fffff000,dup64 0xfffffffff000f000])))) (TN (TN (TN (TN (
  TL [dup64 0xffff8888ffff8888,dup64 0xeeee0000eeee0000,dup64 0x4444444444444444,dup64 0xffffccccffffcccc,dup64 0xcccc0000cccc,dup64 0xffffaa00ffffaa00,dup64 0xffaa0000ffaa0000,dup64 0xff000000ff000000]) (
  TL [dup64 0xfffffffff0f0f0f0,dup64 0xff00ff0000000000,dup64 0xffff000000000000,dup64 0xffffffffffff0000,mk128 0xffffffff00000000 0])) (
  TL [mk128 0xfafafafafafafafa 0xf0f0f0f0f0f0f0f0,mk128 0xffaa0000ffaa0000 0xff000000ff000000,mk128 0xffaaffaaffaaffaa 0xff00ff00ff00ff00,mk128 0xeeeeaaaaeeeeaaaa 0xcccc0000cccc0000,mk128 0xfffff0f0fffff0f0 0,dup64 0xc0c0c0c0c0c0c0c0,dup64 0xfff00000fff00000,mk128 0xffccffccffccffcc 0])) (TN (
  TL [dup64 0xcc00cc00cc00cc,dup64 0xfff0fff0fff0fff0,dup64 0xf0f00000f0f0000,dup64 0xffffffffff00ff00,dup64 0xff00ff00000000,mk128 0xeeeecccceeeecccc 0xaaaa0000aaaa0000,mk128 0xffff0000ffff0000 0,mk128 0xaaaaaaaaaaaaaaaa 0]) (
  TL [mk128 0xf0f0f0f0f0f0f0f0 0,mk128 0xffffaaaaffffaaaa 0xffff0000ffff0000,dup64 0xfffff0f0fffff0f0,dup64 0xeaeaeaeaeaeaeaea,dup64 0xffc0ffc0ffc0ffc0,dup64 0xffffc0c0ffffc0c0,dup64 0xffffffffc0c0c0c0,mk128 0xfcfcfcfcfcfcfcfc 0]))) (TN (TN (
  TL [dup64 0xeeeeeeeeeeeeeeee,dup64 0x2222222222222222,dup64 0xaa00aa00aa00aa00,dup64 0xffaaffaaffaaffaa,dup64 0x5500550055005500,dup64 0xffffaaaaffffaaaa,dup64 0xaaaa0000aaaa,dup64 0xcccc0000cccc0000]) (
  TL [dup64 0xccccc0c0ccccc0c0,mk128 0xfff00000fff00000 0xff000000ff000000,mk128 0xaaaaaaaaa0a0a0a0 0xaaaaaaaa00000000,mk128 0xfffffffff0f0f0f0 0xffffffff00000000,mk128 0xfff0f0f0fff0f0f0 0xff000000ff000000,mk128 0xccccc0c0ccccc0c0 0xc0c0c0c0c0c0c0c0,mk128 0xfff0f0f0fff0f0f0 0xf0f0f0f0f0f0f0f0,mk128 0x8888888888888888 0])) (TN (
  TL [dup64 0xfafafafafafafafa,mk128 0xfafafafafafafafa 0,dup64 0xeecceecceecceecc,mk128 0xffffaa00ffffaa00 0xaa00aa00aa00aa00,mk128 0xffaa0000ffaa0000 0,mk128 0xffaaffaaffaaffaa 0,dup64 0xffaaff00ffaaff00,mk128 0xcccc8888cccc8888 0]) (
  TL [dup64 0xffffffffff000000,mk128 0xfff0fff0fff0fff0 0xf0f0f0f0f0f0f0f0,mk128 0xffffffffff00ff00 0xffffffff00000000,dup64 0xffffff00ff00ff00,mk128 0xffffffffffff0000 0,mk128 0xffffccccffffcccc 0xcccccccccccccccc,mk128 0xfffff0f0fffff0f0 0xf0f0f0f0f0f0f0f0,mk128 0xff000000ff000000 0]))))
noncomputable def swAt (i : Nat) : Nat := swT.get 0 i

def s2_T : Nat := dup64 0xeee0eac0eee0eac0
def s2_R : List Nat := [0, 1, 2, 3, 4]
def s2_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s2_Y : ∀ i < 0, SliceN true s2_R s2_T (s2_zAt i) := by omega
noncomputable def s2_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s2_cutAt (i : Nat) : CutV := mkCutF true s2_zAt (s2_cAt i)
noncomputable def s2_kwT : BTree KwD := 
  TL [(21,10,17,14,5,26),(26,5,24,7,18,13),(21,10,20,11,5,26),(21,10,20,11,17,14)]
noncomputable def s2_kwAt (i : Nat) : KwD := s2_kwT.get (0,0,0,0,0,0) i
noncomputable def s2_kcAt (_ : Nat) : List Nat := []
def s2_permAt (_ : Nat) : List Nat := []
noncomputable def s2_t : FTabs := ⟨0, s2_cutAt, [(6,64),(9,512),(21,2097152),(26,67108864),(7,128),(11,2048),(13,8192),(14,16384),(22,4194304),(25,33554432)], 4, s2_kwAt, 0, s2_kcAt, 0, s2_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_W : FTabsP true s2_R s2_T s2_t :=
  ⟨cutsGoodF s2_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s2_T (s2_kwAt j)) 4 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s2_kcAt j).all (fun e => Nat.blt e 4)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s2_T (s2_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s2_st5 (_ : Nat) : List Nat := []
theorem s2_I5 : LevelNF true s2_T 5 0 s2_st5 := by intro j hj; omega
noncomputable def s2_stT6 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s2_st6 (i : Nat) : List Nat := getW swAt (s2_stT6.get (0,0) i)
noncomputable def s2_hT6 : BTree (List Nat) := 
  TL [[0,0xfa400403e8800,0xfa400c03e8802,0xfa201403e9804,0xfa601c03ea006,0xfa802403e9008]]
noncomputable def s2_h6 (i : Nat) : List Nat := s2_hT6.get [] i
noncomputable def s2_chk6 (j : Nat) : Bool := stOKF true s2_T s2_t 5 0 s2_st5 (s2_st6 j) (s2_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_C6 : sp s2_chk6 1 0 := span_ok (by decide +kernel)
theorem s2_I6 : LevelNF true s2_T 6 1 s2_st6 := levelStepF s2_B s2_W s2_I5 s2_C6
theorem s2_L : LowN true s2_R s2_T 7 := lowSearchF s2_B s2_I6 (by omega) (by decide +kernel)

def s1_T : Nat := dup64 0xfefefeaafeeefaaa
def s1_R : List Nat := [0, 1, 2, 3, 4, 5]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,8,12),(3,4,12),(4,2,18),(5,10,42)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_S0 : SliceN true s1_R s1_T (dup64 0x5555555555555555,7,[1, 2, 3, 4, 5]) := mkSlice (w:=0) s1_B s2_B s2_L (by decide +kernel)
def s1_zAt : Nat → SliceD
  | 0 => (dup64 0x5555555555555555,7,[1,2,3,4,5])
  | _ => (0,0,[])
theorem s1_Y : ∀ i < 1, SliceN true s1_R s1_T (s1_zAt i) := by
  intro i hi; interval_cases i
  · exact s1_S0
noncomputable def s1_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s1_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s1_cT.get (0,[]) i
noncomputable def s1_cutAt (i : Nat) : CutV := mkCutF true s1_zAt (s1_cAt i)
noncomputable def s1_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s1_kcAt (_ : Nat) : List Nat := []
def s1_permAt (_ : Nat) : List Nat := []
noncomputable def s1_t : FTabs := ⟨1, s1_cutAt, [(12,4096),(18,262144),(1,2),(42,0x40000000000),(52,0x10000000000000),(14,16384),(22,4194304),(26,67108864),(28,0x10000000),(3,8),(5,32),(9,512),(17,131072),(33,0x200000000),(44,0x100000000000),(50,0x4000000000000)], 0, s1_kwAt, 0, s1_kcAt, 0, s1_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_W : FTabsP true s1_R s1_T s1_t :=
  ⟨cutsGoodF s1_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s1_T (s1_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s1_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s1_T (s1_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s1_st6 (_ : Nat) : List Nat := []
theorem s1_I6 : LevelNF true s1_T 6 0 s1_st6 := by intro j hj; omega
noncomputable def s1_stT7 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,6)]
noncomputable def s1_st7 (i : Nat) : List Nat := getW swAt (s1_stT7.get (0,0) i)
noncomputable def s1_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s1_h7 (i : Nat) : List Nat := s1_hT7.get [] i
noncomputable def s1_chk7 (j : Nat) : Bool := stOKF true s1_T s1_t 6 0 s1_st6 (s1_st7 j) (s1_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_C7 : sp s1_chk7 1 0 := span_ok (by decide +kernel)
theorem s1_I7 : LevelNF true s1_T 7 1 s1_st7 := levelStepF s1_B s1_W s1_I6 s1_C7
theorem s1_L : LowN true s1_R s1_T 8 := lowSearchF s1_B s1_I7 (by omega) (by decide +kernel)

def s31_T : Nat := dup64 0xeaa8eaa8eaa8eaa8
def s31_R : List Nat := [0, 1, 2, 3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s31_Y : ∀ i < 0, SliceN true s31_R s31_T (s31_zAt i) := by omega
noncomputable def s31_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s31_cutAt (i : Nat) : CutV := mkCutF true s31_zAt (s31_cAt i)
noncomputable def s31_kwT : BTree KwD := 
  TL [(14,1,10,5,6,9),(14,1,12,3,6,9),(14,1,12,3,10,5),(9,6,8,7,1,14),(5,10,4,11,1,14),(3,12,2,13,1,14)]
noncomputable def s31_kwAt (i : Nat) : KwD := s31_kwT.get (0,0,0,0,0,0) i
noncomputable def s31_kcAt (_ : Nat) : List Nat := []
def s31_permAt (_ : Nat) : List Nat := []
noncomputable def s31_t : FTabs := ⟨0, s31_cutAt, [(3,8),(14,16384),(5,32),(9,512)], 6, s31_kwAt, 0, s31_kcAt, 0, s31_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s31_W : FTabsP true s31_R s31_T s31_t :=
  ⟨cutsGoodF s31_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s31_T (s31_kwAt j)) 6 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s31_kcAt j).all (fun e => Nat.blt e 6)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s31_T (s31_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s31_st4 (_ : Nat) : List Nat := []
theorem s31_I4 : LevelNF true s31_T 4 0 s31_st4 := by intro j hj; omega
noncomputable def s31_stT5 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s31_st5 (i : Nat) : List Nat := getW swAt (s31_stT5.get (0,0) i)
noncomputable def s31_hT5 : BTree (List Nat) := 
  TL [[0,0xfa400403e8800,0xfa800c03e9802,0xfac01403ea804]]
noncomputable def s31_h5 (i : Nat) : List Nat := s31_hT5.get [] i
noncomputable def s31_chk5 (j : Nat) : Bool := stOKF true s31_T s31_t 4 0 s31_st4 (s31_st5 j) (s31_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s31_C5 : sp s31_chk5 1 0 := span_ok (by decide +kernel)
theorem s31_I5 : LevelNF true s31_T 5 1 s31_st5 := levelStepF s31_B s31_W s31_I4 s31_C5
theorem s31_L : LowN true s31_R s31_T 6 := lowSearchF s31_B s31_I5 (by omega) (by decide +kernel)

def s29_T : Nat := dup64 0xeaa8c888eaa8c888
def s29_R : List Nat := [0, 1, 2, 3, 4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
theorem s29_S0 : SliceN true s29_R s29_T (dup64 0xffff0000ffff0000,6,[0, 1, 2, 3]) := mkSlice (w:=16) s29_B s31_B s31_L (by decide +kernel)
def s29_zAt : Nat → SliceD
  | 0 => (dup64 0xffff0000ffff0000,6,[0,1,2,3])
  | _ => (0,0,[])
theorem s29_Y : ∀ i < 1, SliceN true s29_R s29_T (s29_zAt i) := by
  intro i hi; interval_cases i
  · exact s29_S0
noncomputable def s29_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s29_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s29_cT.get (0,[]) i
noncomputable def s29_cutAt (i : Nat) : CutV := mkCutF true s29_zAt (s29_cAt i)
noncomputable def s29_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s29_kcAt (_ : Nat) : List Nat := []
def s29_permAt (_ : Nat) : List Nat := []
noncomputable def s29_t : FTabs := ⟨1, s29_cutAt, [(3,8),(14,16384),(21,2097152),(25,33554432),(7,128),(11,2048),(19,524288)], 0, s29_kwAt, 0, s29_kcAt, 0, s29_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_W : FTabsP true s29_R s29_T s29_t :=
  ⟨cutsGoodF s29_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s29_T (s29_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s29_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s29_T (s29_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s29_st5 (_ : Nat) : List Nat := []
theorem s29_I5 : LevelNF true s29_T 5 0 s29_st5 := by intro j hj; omega
noncomputable def s29_stT6 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s29_st6 (i : Nat) : List Nat := getW swAt (s29_stT6.get (0,0) i)
noncomputable def s29_hT6 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s29_h6 (i : Nat) : List Nat := s29_hT6.get [] i
noncomputable def s29_chk6 (j : Nat) : Bool := stOKF true s29_T s29_t 5 0 s29_st5 (s29_st6 j) (s29_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C6 : sp s29_chk6 1 0 := span_ok (by decide +kernel)
theorem s29_I6 : LevelNF true s29_T 6 1 s29_st6 := levelStepF s29_B s29_W s29_I5 s29_C6
theorem s29_L : LowN true s29_R s29_T 7 := lowSearchF s29_B s29_I6 (by omega) (by decide +kernel)

def s28_T : Nat := dup64 0xfeeeeeeafaeaeaea
def s28_R : List Nat := [0, 1, 2, 3, 4, 5]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,20,28),(4,12,28),(5,10,42)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
theorem s28_S0 : SliceN true s28_R s28_T (dup64 0x5555555555555555,7,[1, 2, 3, 4, 5]) := mkSlice (w:=0) s28_B s29_B s29_L (by decide +kernel)
def s28_zAt : Nat → SliceD
  | 0 => (dup64 0x5555555555555555,7,[1,2,3,4,5])
  | _ => (0,0,[])
theorem s28_Y : ∀ i < 1, SliceN true s28_R s28_T (s28_zAt i) := by
  intro i hi; interval_cases i
  · exact s28_S0
noncomputable def s28_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s28_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s28_cT.get (0,[]) i
noncomputable def s28_cutAt (i : Nat) : CutV := mkCutF true s28_zAt (s28_cAt i)
noncomputable def s28_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s28_kcAt (_ : Nat) : List Nat := []
def s28_permAt (_ : Nat) : List Nat := []
noncomputable def s28_t : FTabs := ⟨1, s28_cutAt, [(6,64),(28,0x10000000),(1,2),(42,0x40000000000),(50,0x4000000000000),(14,16384),(22,4194304),(38,0x4000000000),(3,8),(5,32),(9,512),(17,131072),(33,0x200000000)], 0, s28_kwAt, 0, s28_kcAt, 0, s28_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_W : FTabsP true s28_R s28_T s28_t :=
  ⟨cutsGoodF s28_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s28_T (s28_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s28_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s28_T (s28_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s28_st6 (_ : Nat) : List Nat := []
theorem s28_I6 : LevelNF true s28_T 6 0 s28_st6 := by intro j hj; omega
noncomputable def s28_stT7 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,6)]
noncomputable def s28_st7 (i : Nat) : List Nat := getW swAt (s28_stT7.get (0,0) i)
noncomputable def s28_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s28_h7 (i : Nat) : List Nat := s28_hT7.get [] i
noncomputable def s28_chk7 (j : Nat) : Bool := stOKF true s28_T s28_t 6 0 s28_st6 (s28_st7 j) (s28_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C7 : sp s28_chk7 1 0 := span_ok (by decide +kernel)
theorem s28_I7 : LevelNF true s28_T 7 1 s28_st7 := levelStepF s28_B s28_W s28_I6 s28_C7
theorem s28_L : LowN true s28_R s28_T 8 := lowSearchF s28_B s28_I7 (by omega) (by decide +kernel)

def s45_T : Nat := dup64 0xeeeaeaeaeee0eac0
def s45_R : List Nat := [0, 1, 2, 3, 4, 5]
def s45_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21),(5,1,33)]
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
theorem s45_S0 : SliceN true s45_R s45_T (dup64 0xffffffff,7,[0, 1, 2, 3, 4]) := mkSlice (w:=0) s45_B s2_B s2_L (by decide +kernel)
def s45_zAt : Nat → SliceD
  | 0 => (dup64 0xffffffff,7,[0,1,2,3,4])
  | _ => (0,0,[])
theorem s45_Y : ∀ i < 1, SliceN true s45_R s45_T (s45_zAt i) := by
  intro i hi; interval_cases i
  · exact s45_S0
noncomputable def s45_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s45_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s45_cT.get (0,[]) i
noncomputable def s45_cutAt (i : Nat) : CutV := mkCutF true s45_zAt (s45_cAt i)
noncomputable def s45_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s45_kcAt (_ : Nat) : List Nat := []
def s45_permAt (_ : Nat) : List Nat := []
noncomputable def s45_t : FTabs := ⟨1, s45_cutAt, [(6,64),(9,512),(21,2097152),(33,0x200000000),(26,67108864),(7,128),(11,2048),(13,8192),(14,16384),(38,0x4000000000),(58,0x400000000000000),(22,4194304),(25,33554432),(35,0x800000000),(37,0x2000000000),(49,0x2000000000000)], 0, s45_kwAt, 0, s45_kcAt, 0, s45_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s45_W : FTabsP true s45_R s45_T s45_t :=
  ⟨cutsGoodF s45_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s45_T (s45_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s45_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s45_T (s45_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s45_st6 (_ : Nat) : List Nat := []
theorem s45_I6 : LevelNF true s45_T 6 0 s45_st6 := by intro j hj; omega
noncomputable def s45_stT7 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,6)]
noncomputable def s45_st7 (i : Nat) : List Nat := getW swAt (s45_stT7.get (0,0) i)
noncomputable def s45_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s45_h7 (i : Nat) : List Nat := s45_hT7.get [] i
noncomputable def s45_chk7 (j : Nat) : Bool := stOKF true s45_T s45_t 6 0 s45_st6 (s45_st7 j) (s45_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s45_C7 : sp s45_chk7 1 0 := span_ok (by decide +kernel)
theorem s45_I7 : LevelNF true s45_T 7 1 s45_st7 := levelStepF s45_B s45_W s45_I6 s45_C7
theorem s45_L : LowN true s45_R s45_T 8 := lowSearchF s45_B s45_I7 (by omega) (by decide +kernel)

def s41_T : Nat := dup64 0xeac8eac0eac8eac0
def s41_R : List Nat := [0, 1, 2, 3, 4]
def s41_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
def s41_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s41_Y : ∀ i < 0, SliceN true s41_R s41_T (s41_zAt i) := by omega
noncomputable def s41_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s41_cutAt (i : Nat) : CutV := mkCutF true s41_zAt (s41_cAt i)
noncomputable def s41_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s41_kcAt (_ : Nat) : List Nat := []
def s41_permAt (_ : Nat) : List Nat := []
noncomputable def s41_t : FTabs := ⟨0, s41_cutAt, [(6,64),(9,512),(19,524288),(7,128)], 0, s41_kwAt, 0, s41_kcAt, 0, s41_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s41_W : FTabsP true s41_R s41_T s41_t :=
  ⟨cutsGoodF s41_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s41_T (s41_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s41_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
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
theorem s41_C4 : sp s41_chk4 1 0 := span_ok (by decide +kernel)
theorem s41_I4 : LevelNF true s41_T 4 1 s41_st4 := levelStepF s41_B s41_W s41_I3 s41_C4
theorem s41_L : LowN true s41_R s41_T 5 := lowSearchF s41_B s41_I4 (by omega) (by decide +kernel)

def s44_T : Nat := dup64 0xeac8eac0eac0eac0
def s44_R : List Nat := [0, 1, 2, 3, 4, 5]
def s44_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,35,51),(5,19,51)]
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
theorem s44_S0 : SliceN true s44_R s44_T (dup64 0xffff0000ffff0000,5,[0, 1, 2, 3, 5]) := mkSlice (w:=16) s44_B s41_B s41_L (by decide +kernel)
def s44_zAt : Nat → SliceD
  | 0 => (dup64 0xffff0000ffff0000,5,[0,1,2,3,5])
  | _ => (0,0,[])
theorem s44_Y : ∀ i < 1, SliceN true s44_R s44_T (s44_zAt i) := by
  intro i hi; interval_cases i
  · exact s44_S0
noncomputable def s44_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s44_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s44_cT.get (0,[]) i
noncomputable def s44_cutAt (i : Nat) : CutV := mkCutF true s44_zAt (s44_cAt i)
noncomputable def s44_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s44_kcAt (_ : Nat) : List Nat := []
def s44_permAt (_ : Nat) : List Nat := []
noncomputable def s44_t : FTabs := ⟨1, s44_cutAt, [(6,64),(9,512),(51,0x8000000000000),(7,128),(22,4194304),(25,33554432),(38,0x4000000000),(41,0x20000000000)], 0, s44_kwAt, 0, s44_kcAt, 0, s44_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s44_W : FTabsP true s44_R s44_T s44_t :=
  ⟨cutsGoodF s44_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s44_T (s44_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s44_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s44_T (s44_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s44_st4 (_ : Nat) : List Nat := []
theorem s44_I4 : LevelNF true s44_T 4 0 s44_st4 := by intro j hj; omega
noncomputable def s44_stT5 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,6)]
noncomputable def s44_st5 (i : Nat) : List Nat := getW swAt (s44_stT5.get (0,0) i)
noncomputable def s44_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s44_h5 (i : Nat) : List Nat := s44_hT5.get [] i
noncomputable def s44_chk5 (j : Nat) : Bool := stOKF true s44_T s44_t 4 0 s44_st4 (s44_st5 j) (s44_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s44_C5 : sp s44_chk5 1 0 := span_ok (by decide +kernel)
theorem s44_I5 : LevelNF true s44_T 5 1 s44_st5 := levelStepF s44_B s44_W s44_I4 s44_C5
theorem s44_L : LowN true s44_R s44_T 6 := lowSearchF s44_B s44_I5 (by omega) (by decide +kernel)

def s34_T : Nat := dup64 0xfeeeeeeafeeeeeea
def s34_R : List Nat := [0, 1, 2, 3, 4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,2,18)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
theorem s34_S0 : SliceN true s34_R s34_T (dup64 0x5555555555555555,6,[1, 2, 3, 4]) := mkSlice (w:=0) s34_B s31_B s31_L (by decide +kernel)
def s34_zAt : Nat → SliceD
  | 0 => (dup64 0x5555555555555555,6,[1,2,3,4])
  | _ => (0,0,[])
theorem s34_Y : ∀ i < 1, SliceN true s34_R s34_T (s34_zAt i) := by
  intro i hi; interval_cases i
  · exact s34_S0
noncomputable def s34_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s34_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s34_cT.get (0,[]) i
noncomputable def s34_cutAt (i : Nat) : CutV := mkCutF true s34_zAt (s34_cAt i)
noncomputable def s34_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s34_kcAt (_ : Nat) : List Nat := []
def s34_permAt (_ : Nat) : List Nat := []
noncomputable def s34_t : FTabs := ⟨1, s34_cutAt, [(6,64),(28,0x10000000),(1,2),(10,1024),(18,262144),(3,8),(5,32),(9,512),(17,131072)], 0, s34_kwAt, 0, s34_kcAt, 0, s34_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s34_W : FTabsP true s34_R s34_T s34_t :=
  ⟨cutsGoodF s34_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s34_T (s34_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s34_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s34_T (s34_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s34_st5 (_ : Nat) : List Nat := []
theorem s34_I5 : LevelNF true s34_T 5 0 s34_st5 := by intro j hj; omega
noncomputable def s34_stT6 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s34_st6 (i : Nat) : List Nat := getW swAt (s34_stT6.get (0,0) i)
noncomputable def s34_hT6 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s34_h6 (i : Nat) : List Nat := s34_hT6.get [] i
noncomputable def s34_chk6 (j : Nat) : Bool := stOKF true s34_T s34_t 5 0 s34_st5 (s34_st6 j) (s34_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s34_C6 : sp s34_chk6 1 0 := span_ok (by decide +kernel)
theorem s34_I6 : LevelNF true s34_T 6 1 s34_st6 := levelStepF s34_B s34_W s34_I5 s34_C6
theorem s34_L : LowN true s34_R s34_T 7 := lowSearchF s34_B s34_I6 (by omega) (by decide +kernel)

def s49_T : Nat := dup64 0xeeeaeac8eaeaeac0
def s49_R : List Nat := [0, 1, 2, 3, 4, 5]
def s49_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17),(5,3,35)]
theorem s49_B : baseOK s49_T s49_R s49_E = true := by decide +kernel
theorem s49_S0 : SliceN true s49_R s49_T (dup64 0xcccccccccccccccc,7,[2, 0, 3, 4, 5]) := mkSlice (w:=2) s49_B s34_B s34_L (by decide +kernel)
def s49_zAt : Nat → SliceD
  | 0 => (dup64 0xcccccccccccccccc,7,[2,0,3,4,5])
  | _ => (0,0,[])
theorem s49_Y : ∀ i < 1, SliceN true s49_R s49_T (s49_zAt i) := by
  intro i hi; interval_cases i
  · exact s49_S0
noncomputable def s49_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s49_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s49_cT.get (0,[]) i
noncomputable def s49_cutAt (i : Nat) : CutV := mkCutF true s49_zAt (s49_cAt i)
noncomputable def s49_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s49_kcAt (_ : Nat) : List Nat := []
def s49_permAt (_ : Nat) : List Nat := []
noncomputable def s49_t : FTabs := ⟨1, s49_cutAt, [(6,64),(9,512),(17,131072),(35,0x800000000),(58,0x400000000000000),(7,128),(11,2048),(13,8192),(14,16384),(22,4194304),(19,524288),(21,2097152),(38,0x4000000000),(41,0x20000000000),(49,0x2000000000000)], 0, s49_kwAt, 0, s49_kcAt, 0, s49_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s49_W : FTabsP true s49_R s49_T s49_t :=
  ⟨cutsGoodF s49_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s49_T (s49_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s49_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s49_T (s49_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s49_st6 (_ : Nat) : List Nat := []
theorem s49_I6 : LevelNF true s49_T 6 0 s49_st6 := by intro j hj; omega
noncomputable def s49_stT7 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,6)]
noncomputable def s49_st7 (i : Nat) : List Nat := getW swAt (s49_stT7.get (0,0) i)
noncomputable def s49_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s49_h7 (i : Nat) : List Nat := s49_hT7.get [] i
noncomputable def s49_chk7 (j : Nat) : Bool := stOKF true s49_T s49_t 6 0 s49_st6 (s49_st7 j) (s49_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s49_C7 : sp s49_chk7 1 0 := span_ok (by decide +kernel)
theorem s49_I7 : LevelNF true s49_T 7 1 s49_st7 := levelStepF s49_B s49_W s49_I6 s49_C7
theorem s49_L : LowN true s49_R s49_T 8 := lowSearchF s49_B s49_I7 (by omega) (by decide +kernel)

def s48_T : Nat := dup64 0xeee0eac0eac0eac0
def s48_R : List Nat := [0, 1, 2, 3, 4, 5]
def s48_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,37,53),(5,21,53)]
theorem s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
theorem s48_S0 : SliceN true s48_R s48_T (dup64 0xffff0000ffff0000,7,[0, 1, 2, 3, 5]) := mkSlice (w:=16) s48_B s2_B s2_L (by decide +kernel)
def s48_zAt : Nat → SliceD
  | 0 => (dup64 0xffff0000ffff0000,7,[0,1,2,3,5])
  | _ => (0,0,[])
theorem s48_Y : ∀ i < 1, SliceN true s48_R s48_T (s48_zAt i) := by
  intro i hi; interval_cases i
  · exact s48_S0
noncomputable def s48_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s48_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s48_cT.get (0,[]) i
noncomputable def s48_cutAt (i : Nat) : CutV := mkCutF true s48_zAt (s48_cAt i)
noncomputable def s48_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s48_kcAt (_ : Nat) : List Nat := []
def s48_permAt (_ : Nat) : List Nat := []
noncomputable def s48_t : FTabs := ⟨1, s48_cutAt, [(6,64),(9,512),(53,0x20000000000000),(58,0x400000000000000),(7,128),(22,4194304),(25,33554432),(38,0x4000000000),(41,0x20000000000),(11,2048),(13,8192),(14,16384)], 0, s48_kwAt, 0, s48_kcAt, 0, s48_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s48_W : FTabsP true s48_R s48_T s48_t :=
  ⟨cutsGoodF s48_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s48_T (s48_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s48_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s48_T (s48_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s48_st6 (_ : Nat) : List Nat := []
theorem s48_I6 : LevelNF true s48_T 6 0 s48_st6 := by intro j hj; omega
noncomputable def s48_stT7 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,6)]
noncomputable def s48_st7 (i : Nat) : List Nat := getW swAt (s48_stT7.get (0,0) i)
noncomputable def s48_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s48_h7 (i : Nat) : List Nat := s48_hT7.get [] i
noncomputable def s48_chk7 (j : Nat) : Bool := stOKF true s48_T s48_t 6 0 s48_st6 (s48_st7 j) (s48_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s48_C7 : sp s48_chk7 1 0 := span_ok (by decide +kernel)
theorem s48_I7 : LevelNF true s48_T 7 1 s48_st7 := levelStepF s48_B s48_W s48_I6 s48_C7
theorem s48_L : LowN true s48_R s48_T 8 := lowSearchF s48_B s48_I7 (by omega) (by decide +kernel)

def s33_T : Nat := dup64 0xfeeefaeafeeefaea
def s33_R : List Nat := [0, 1, 2, 3, 4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,2,18)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
def s33_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s33_Y : ∀ i < 0, SliceN true s33_R s33_T (s33_zAt i) := by omega
noncomputable def s33_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s33_cutAt (i : Nat) : CutV := mkCutF true s33_zAt (s33_cAt i)
noncomputable def s33_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s33_kcAt (_ : Nat) : List Nat := []
def s33_permAt (_ : Nat) : List Nat := []
noncomputable def s33_t : FTabs := ⟨0, s33_cutAt, [(6,64),(1,2),(12,4096),(18,262144),(3,8),(5,32),(9,512),(17,131072)], 0, s33_kwAt, 0, s33_kcAt, 0, s33_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s33_W : FTabsP true s33_R s33_T s33_t :=
  ⟨cutsGoodF s33_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s33_T (s33_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s33_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s33_T (s33_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s33_st3 (_ : Nat) : List Nat := []
theorem s33_I3 : LevelNF true s33_T 3 0 s33_st3 := by intro j hj; omega
noncomputable def s33_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s33_st4 (i : Nat) : List Nat := getW swAt (s33_stT4.get (0,0) i)
noncomputable def s33_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s33_h4 (i : Nat) : List Nat := s33_hT4.get [] i
noncomputable def s33_chk4 (j : Nat) : Bool := stOKF true s33_T s33_t 3 0 s33_st3 (s33_st4 j) (s33_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s33_C4 : sp s33_chk4 1 0 := span_ok (by decide +kernel)
theorem s33_I4 : LevelNF true s33_T 4 1 s33_st4 := levelStepF s33_B s33_W s33_I3 s33_C4
theorem s33_L : LowN true s33_R s33_T 5 := lowSearchF s33_B s33_I4 (by omega) (by decide +kernel)

def s43_T : Nat := dup64 0xeac8e0c0eac8e0c0
def s43_R : List Nat := [0, 1, 2, 3, 4]
def s43_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,5,13),(4,3,19)]
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
def s43_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s43_Y : ∀ i < 0, SliceN true s43_R s43_T (s43_zAt i) := by omega
noncomputable def s43_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s43_cutAt (i : Nat) : CutV := mkCutF true s43_zAt (s43_cAt i)
noncomputable def s43_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s43_kcAt (_ : Nat) : List Nat := []
def s43_permAt (_ : Nat) : List Nat := []
noncomputable def s43_t : FTabs := ⟨0, s43_cutAt, [(6,64),(13,8192),(19,524288),(7,128)], 0, s43_kwAt, 0, s43_kcAt, 0, s43_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s43_W : FTabsP true s43_R s43_T s43_t :=
  ⟨cutsGoodF s43_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s43_T (s43_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s43_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s43_T (s43_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s43_st3 (_ : Nat) : List Nat := []
theorem s43_I3 : LevelNF true s43_T 3 0 s43_st3 := by intro j hj; omega
noncomputable def s43_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s43_st4 (i : Nat) : List Nat := getW swAt (s43_stT4.get (0,0) i)
noncomputable def s43_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s43_h4 (i : Nat) : List Nat := s43_hT4.get [] i
noncomputable def s43_chk4 (j : Nat) : Bool := stOKF true s43_T s43_t 3 0 s43_st3 (s43_st4 j) (s43_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s43_C4 : sp s43_chk4 1 0 := span_ok (by decide +kernel)
theorem s43_I4 : LevelNF true s43_T 4 1 s43_st4 := levelStepF s43_B s43_W s43_I3 s43_C4
theorem s43_L : LowN true s43_R s43_T 5 := lowSearchF s43_B s43_I4 (by omega) (by decide +kernel)

def s30_T : Nat := dup64 0xeac8eac8eac8eac8
def s30_R : List Nat := [0, 1, 2, 3]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s30_Y : ∀ i < 0, SliceN true s30_R s30_T (s30_zAt i) := by omega
noncomputable def s30_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s30_cutAt (i : Nat) : CutV := mkCutF true s30_zAt (s30_cAt i)
noncomputable def s30_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s30_kcAt (_ : Nat) : List Nat := []
def s30_permAt (_ : Nat) : List Nat := []
noncomputable def s30_t : FTabs := ⟨0, s30_cutAt, [(3,8),(6,64),(9,512)], 0, s30_kwAt, 0, s30_kcAt, 0, s30_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s30_W : FTabsP true s30_R s30_T s30_t :=
  ⟨cutsGoodF s30_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s30_T (s30_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s30_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s30_T (s30_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s30_st2 (_ : Nat) : List Nat := []
theorem s30_I2 : LevelNF true s30_T 2 0 s30_st2 := by intro j hj; omega
noncomputable def s30_stT3 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s30_st3 (i : Nat) : List Nat := getW swAt (s30_stT3.get (0,0) i)
noncomputable def s30_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s30_h3 (i : Nat) : List Nat := s30_hT3.get [] i
noncomputable def s30_chk3 (j : Nat) : Bool := stOKF true s30_T s30_t 2 0 s30_st2 (s30_st3 j) (s30_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s30_C3 : sp s30_chk3 1 0 := span_ok (by decide +kernel)
theorem s30_I3 : LevelNF true s30_T 3 1 s30_st3 := levelStepF s30_B s30_W s30_I2 s30_C3
theorem s30_L : LowN true s30_R s30_T 4 := lowSearchF s30_B s30_I3 (by omega) (by decide +kernel)

def s47_T : Nat := dup64 0xeeeaeee0eeeaeee0
def s47_R : List Nat := [0, 1, 2, 3, 4]
def s47_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
theorem s47_S0 : SliceN true s47_R s47_T (dup64 0xf0f0f0f0f0f0f0f,4,[0, 3, 1, 4]) := mkSlice (w:=0) s47_B s30_B s30_L (by decide +kernel)
def s47_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f,4,[0,3,1,4])
  | _ => (0,0,[])
theorem s47_Y : ∀ i < 1, SliceN true s47_R s47_T (s47_zAt i) := by
  intro i hi; interval_cases i
  · exact s47_S0
noncomputable def s47_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s47_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s47_cT.get (0,[]) i
noncomputable def s47_cutAt (i : Nat) : CutV := mkCutF true s47_zAt (s47_cAt i)
noncomputable def s47_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s47_kcAt (_ : Nat) : List Nat := []
def s47_permAt (_ : Nat) : List Nat := []
noncomputable def s47_t : FTabs := ⟨1, s47_cutAt, [(5,32),(6,64),(9,512),(17,131072),(10,1024)], 0, s47_kwAt, 0, s47_kcAt, 0, s47_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s47_W : FTabsP true s47_R s47_T s47_t :=
  ⟨cutsGoodF s47_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s47_T (s47_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s47_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s47_T (s47_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s47_st3 (_ : Nat) : List Nat := []
theorem s47_I3 : LevelNF true s47_T 3 0 s47_st3 := by intro j hj; omega
noncomputable def s47_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s47_st4 (i : Nat) : List Nat := getW swAt (s47_stT4.get (0,0) i)
noncomputable def s47_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s47_h4 (i : Nat) : List Nat := s47_hT4.get [] i
noncomputable def s47_chk4 (j : Nat) : Bool := stOKF true s47_T s47_t 3 0 s47_st3 (s47_st4 j) (s47_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s47_C4 : sp s47_chk4 1 0 := span_ok (by decide +kernel)
theorem s47_I4 : LevelNF true s47_T 4 1 s47_st4 := levelStepF s47_B s47_W s47_I3 s47_C4
theorem s47_L : LowN true s47_R s47_T 5 := lowSearchF s47_B s47_I4 (by omega) (by decide +kernel)

def s50_T : Nat := dup64 0xeeeaeac8eeeaeac8
def s50_R : List Nat := [0, 1, 2, 3, 4]
def s50_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s50_B : baseOK s50_T s50_R s50_E = true := by decide +kernel
theorem s50_S0 : SliceN true s50_R s50_T (dup64 0xf0f0f0f0f0f0f0f,6,[0, 1, 3, 4]) := mkSlice (w:=0) s50_B s31_B s31_L (by decide +kernel)
def s50_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f,6,[0,1,3,4])
  | _ => (0,0,[])
theorem s50_Y : ∀ i < 1, SliceN true s50_R s50_T (s50_zAt i) := by
  intro i hi; interval_cases i
  · exact s50_S0
noncomputable def s50_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s50_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s50_cT.get (0,[]) i
noncomputable def s50_cutAt (i : Nat) : CutV := mkCutF true s50_zAt (s50_cAt i)
noncomputable def s50_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s50_kcAt (_ : Nat) : List Nat := []
def s50_permAt (_ : Nat) : List Nat := []
noncomputable def s50_t : FTabs := ⟨1, s50_cutAt, [(3,8),(6,64),(9,512),(17,131072),(26,67108864),(13,8192),(14,16384),(22,4194304),(21,2097152)], 0, s50_kwAt, 0, s50_kcAt, 0, s50_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s50_W : FTabsP true s50_R s50_T s50_t :=
  ⟨cutsGoodF s50_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s50_T (s50_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s50_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s50_T (s50_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s50_st5 (_ : Nat) : List Nat := []
theorem s50_I5 : LevelNF true s50_T 5 0 s50_st5 := by intro j hj; omega
noncomputable def s50_stT6 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s50_st6 (i : Nat) : List Nat := getW swAt (s50_stT6.get (0,0) i)
noncomputable def s50_hT6 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s50_h6 (i : Nat) : List Nat := s50_hT6.get [] i
noncomputable def s50_chk6 (j : Nat) : Bool := stOKF true s50_T s50_t 5 0 s50_st5 (s50_st6 j) (s50_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s50_C6 : sp s50_chk6 1 0 := span_ok (by decide +kernel)
theorem s50_I6 : LevelNF true s50_T 6 1 s50_st6 := levelStepF s50_B s50_W s50_I5 s50_C6
theorem s50_L : LowN true s50_R s50_T 7 := lowSearchF s50_B s50_I6 (by omega) (by decide +kernel)

def s52_T : Nat := dup64 0xeeeaeac8eee0eac0
def s52_R : List Nat := [0, 1, 2, 3, 4, 5]
def s52_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21),(5,3,35)]
theorem s52_B : baseOK s52_T s52_R s52_E = true := by decide +kernel
theorem s52_S0 : SliceN true s52_R s52_T (dup64 0xcccccccccccccccc,5,[2, 0, 3, 4, 5]) := mkSlice (w:=2) s52_B s33_B s33_L (by decide +kernel)
theorem s52_S1 : SliceN true s52_R s52_T (dup64 0xf0f0f0f0f0f0f0f,7,[0, 3, 1, 4, 5]) := mkSlice (w:=0) s52_B s29_B s29_L (by decide +kernel)
theorem s52_S2 : SliceN true s52_R s52_T (dup64 0xff00ff00ff00ff,5,[0, 1, 2, 4, 5]) := mkSlice (w:=0) s52_B s43_B s43_L (by decide +kernel)
theorem s52_S3 : SliceN true s52_R s52_T (dup64 0xffff0000ffff,5,[0, 1, 2, 3, 5]) := mkSlice (w:=0) s52_B s41_B s41_L (by decide +kernel)
theorem s52_S4 : SliceN true s52_R s52_T (dup64 0xffff0000ffff0000,5,[0, 1, 2, 3, 5]) := mkSlice (w:=16) s52_B s47_B s47_L (by decide +kernel)
theorem s52_S5 : SliceN true s52_R s52_T (dup64 0xffffffff,7,[0, 1, 2, 3, 4]) := mkSlice (w:=0) s52_B s2_B s2_L (by decide +kernel)
theorem s52_S6 : SliceN true s52_R s52_T (dup64 0xffffffff00000000,7,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s52_B s50_B s50_L (by decide +kernel)
theorem s52_S7 : SliceN true s52_R s52_T (dup64 0xc0c0c0c0c0c0c0c,4,[0, 3, 4, 5]) := mkSlice (w:=2) s52_B s30_B s30_L (by decide +kernel)
theorem s52_S8 : SliceN true s52_R s52_T (dup64 0xffff00000000,4,[0, 1, 2, 3]) := mkSlice (w:=32) s52_B s30_B s30_L (by decide +kernel)
theorem s52_S9 : SliceN true s52_R s52_T (dup64 0xff00ff00000000,4,[0, 1, 2, 4]) := mkSlice (w:=32) s52_B s30_B s30_L (by decide +kernel)
theorem s52_S10 : SliceN true s52_R s52_T (dup64 0xf0f00000f0f0000,4,[0, 3, 1, 5]) := mkSlice (w:=16) s52_B s30_B s30_L (by decide +kernel)
theorem s52_S11 : SliceN true s52_R s52_T (dup64 0xff000000ff0000,4,[0, 2, 1, 5]) := mkSlice (w:=16) s52_B s30_B s30_L (by decide +kernel)
def s52_zAt : Nat → SliceD
  | 0 => (dup64 0xcccccccccccccccc,5,[2,0,3,4,5])
  | 1 => (dup64 0xf0f0f0f0f0f0f0f,7,[0,3,1,4,5])
  | 2 => (dup64 0xff00ff00ff00ff,5,[0,1,2,4,5])
  | 3 => (dup64 0xffff0000ffff,5,[0,1,2,3,5])
  | 4 => (dup64 0xffff0000ffff0000,5,[0,1,2,3,5])
  | 5 => (dup64 0xffffffff,7,[0,1,2,3,4])
  | 6 => (dup64 0xffffffff00000000,7,[0,1,2,3,4])
  | 7 => (dup64 0xc0c0c0c0c0c0c0c,4,[0,3,4,5])
  | 8 => (dup64 0xffff00000000,4,[0,1,2,3])
  | 9 => (dup64 0xff00ff00000000,4,[0,1,2,4])
  | 10 => (dup64 0xf0f00000f0f0000,4,[0,3,1,5])
  | 11 => (dup64 0xff000000ff0000,4,[0,2,1,5])
  | _ => (0,0,[])
theorem s52_Y : ∀ i < 12, SliceN true s52_R s52_T (s52_zAt i) := by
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
noncomputable def s52_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (
  TL [(0,[]),(1,[]),(1,[(0,0,2)]),(2,[]),(3,[]),(4,[]),(5,[(0,0,1),(1,5,4)]),(6,[(0,0,1),(1,5,4)])]) (
  TL [(6,[(2,0,3)]),(1,[(3,0,1)]),(5,[(3,0,3)]),(1,[(0,0,3)]),(5,[(0,0,4)]),(5,[(1,0,4)]),(6,[(1,0,4)]),(5,[(2,0,4)])])) (TN (
  TL [(5,[(2,0,1)]),(6,[(2,0,1)]),(6,[(3,0,1)]),(5,[(3,0,1)]),(1,[(2,0,1)]),(1,[(0,0,1)]),(5,[(0,0,3),(1,5,4)]),(9,[])]) (
  TL [(5,[(1,1,4)]),(6,[(1,1,4)]),(5,[(2,1,4)]),(6,[(2,1,4)]),(5,[(3,1,4)]),(5,[(0,3,4)]),(1,[(0,1,3)]),(5,[(0,3,4),(1,5,2)])]))) (TN (TN (
  TL [(5,[(0,0,1)]),(6,[(0,0,1)]),(1,[(3,0,2)]),(7,[]),(5,[(1,0,1)]),(6,[(1,0,1)]),(5,[(1,0,1),(0,5,4)]),(8,[])]) (
  TL [(6,[(2,0,4)]),(1,[(3,0,3)]),(5,[(3,0,4)]),(5,[]),(6,[]),(5,[(0,1,4),(1,5,0)]),(5,[(0,1,4)]),(1,[(0,2,3)])])) (TN (
  TL [(10,[]),(5,[(0,0,3)]),(11,[]),(5,[(1,0,3)]),(6,[(1,0,3)]),(1,[(1,0,1)]),(5,[(1,0,3),(0,5,4)]),(5,[(2,0,3)])]) (
  TL [(5,[(1,3,4),(0,5,0)]),(5,[(1,3,4)]),(6,[(1,3,4)]),(5,[(2,3,4)]),(5,[(3,3,4)])])))
noncomputable def s52_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s52_cT.get (0,[]) i
noncomputable def s52_cutAt (i : Nat) : CutV := mkCutF true s52_zAt (s52_cAt i)
noncomputable def s52_kwT : BTree KwD := TN (TN (TN (
  TL [(21,10,17,14,5,26),(21,10,5,26,20,11),(35,12,34,13,33,14),(26,5,24,7,10,21),(11,50,10,49,3,58),(21,10,17,14,16,11),(21,10,16,11,5,26),(21,10,5,26,17,14)]) (
  TL [(21,2,20,11,5,26),(26,5,2,21,18,13),(21,10,20,11,17,14),(21,10,17,14,20,11),(21,10,20,11,1,26),(21,10,1,26,17,14)])) (
  TL [(35,20,34,21,33,22),(21,10,5,26,20,9),(35,12,33,14,34,13),(9,50,8,51,1,58),(26,5,18,13,24,7),(35,12,34,9,33,14),(26,5,24,7,18,9),(9,50,5,58,12,51)])) (TN (
  TL [(11,50,10,51,3,58),(26,5,18,13,10,21),(9,50,1,58,0,51),(35,4,34,13,33,14),(26,5,16,7,18,13),(21,10,5,26,4,11),(35,4,34,21,33,22),(26,5,8,7,10,21)]) (
  TL [(21,10,4,11,17,14),(26,5,24,7,18,13),(9,50,1,58,8,49),(21,10,20,11,5,26),(26,5,10,21,24,7),(21,10,5,26,10,21),(21,50,20,35,17,54),(25,50,17,58,24,51)]))
noncomputable def s52_kwAt (i : Nat) : KwD := s52_kwT.get (0,0,0,0,0,0) i
noncomputable def s52_kcT : BTree (List Nat) := TN (
  TL [[1,2,3],[5,6,7],[8,9,1],[10,11,12],[13,14,15],[16,3,17],[18,19,20],[21,22,23]]) (
  TL [[13,24,0],[2,25,26],[18,27,28],[16,25,31],[10,32,33],[34,0,1],[35,36,37]])
noncomputable def s52_kcAt (i : Nat) : List Nat := s52_kcT.get [] i
def s52_permAt : Nat → List Nat
  | 0 => []
  | _ => []
noncomputable def s52_t : FTabs := ⟨61, s52_cutAt, [(6,64),(9,512),(21,2097152),(35,0x800000000),(26,67108864),(7,128),(49,0x2000000000000),(11,2048),(14,16384),(25,33554432),(22,4194304),(13,8192),(38,0x4000000000),(41,0x20000000000),(58,0x400000000000000),(51,0x8000000000000),(54,0x40000000000000),(57,0x200000000000000)], 38, s52_kwAt, 15, s52_kcAt, 1, s52_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s52_W : FTabsP true s52_R s52_T s52_t :=
  ⟨cutsGoodF s52_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s52_T (s52_kwAt j)) 38 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s52_kcAt j).all (fun e => Nat.blt e 38)) 15 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s52_T (s52_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s52_st4 (_ : Nat) : List Nat := []
theorem s52_I4 : LevelNF true s52_T 4 0 s52_st4 := by intro j hj; omega
noncomputable def s52_stT5 : BTree (Nat × Nat) := 
  TL [(0x5008002001007,6)]
noncomputable def s52_st5 (i : Nat) : List Nat := getW swAt (s52_stT5.get (0,0) i)
noncomputable def s52_hT5 : BTree (List Nat) := 
  TL [[]]
noncomputable def s52_h5 (i : Nat) : List Nat := s52_hT5.get [] i
noncomputable def s52_chk5 (j : Nat) : Bool := stOKF true s52_T s52_t 4 0 s52_st4 (s52_st5 j) (s52_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s52_C5 : sp s52_chk5 1 0 := span_ok (by decide +kernel)
theorem s52_I5 : LevelNF true s52_T 5 1 s52_st5 := levelStepF s52_B s52_W s52_I4 s52_C5
noncomputable def s52_stT6 : BTree (Nat × Nat) := TN (
  TL [(0x9004003002001,6),(0x400300a002001,6),(0x500400300100b,24588),(0x400300100b00d,24581),(0xe004003002001,6),(0xf004003002001,6),(0x10003002001007,24581),(0x3002001011007,24581)]) (
  TL [(0x300200101200d,24580),(0x4003002001013,24588),(0x4003014002001,24581),(0x4003002001015,24581),(0x16004003002001,24581),(0x5008004002001,6),(0x4003002001017,24581)])
noncomputable def s52_st6 (i : Nat) : List Nat := getW swAt (s52_stT6.get (0,0) i)
noncomputable def s52_hT6 : BTree (List Nat) := TN (
  TL [[0x6008007,4098048],[0xc00500101000f],[],[5],[0x6019004018017],[65567,4098050],[0,61442575],[6]]) (
  TL [[1,4157952],[0,4158468],[0x800700100402e,4098828],[0x8007006001],[0x8007005004],[0x1003801b005004,61442689],[0x39004001,4099073]])
noncomputable def s52_h6 (i : Nat) : List Nat := s52_hT6.get [] i
noncomputable def s52_chk6 (j : Nat) : Bool := stOKF true s52_T s52_t 5 1 s52_st5 (s52_st6 j) (s52_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s52_C6_0 : sp s52_chk6 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s52_C6_1 : sp s52_chk6 7 8 := span_ok (by decide +kernel)
theorem s52_C6 : sp s52_chk6 15 0 := (range_split s52_C6_0 s52_C6_1)
theorem s52_I6 : LevelNF true s52_T 6 15 s52_st6 := levelStepF s52_B s52_W s52_I5 s52_C6
noncomputable def s52_stT7 : BTree (Nat × Nat) := TN (TN (
  TL [(0x4003002001018,24581),(0x4003019002001,24581),(0x400300200101a,24581),(0x400300200100b,24581),(0x400300200101b,24581),(0x1c004003002001,24581),(0x4003002001007,24581),(0x400300200101d,24581)]) (
  TL [(0x4010003002001,24581),(0x5004003002001,24610),(0x4003002001023,24581),(0x4003002001011,24581)])) (
  TL [(0x4003002001012,24581),(0x5004003002001,24606),(0x400300200101f,24581),(0x4003002001013,24581),(0x4003002020001,24581),(0x5004003002001,24588),(0x400300200100d,24581),(0x4003002001021,24581)])
noncomputable def s52_st7 (i : Nat) : List Nat := getW swAt (s52_stT7.get (0,0) i)
noncomputable def s52_hT7 : BTree (List Nat) := TN (TN (
  TL [[0x100200100a009003,0x8007006005004,0xfa200c03e8801,0xea6281003e8804,0xfa20181388c04],[0x100b00e00d00c001,0x1007006005004002,0xa008009,0xfa2b2003e8800,0x4e24c2c03eaac9,0xfa2b30138990c,0xea64434138a30c,20491021],[0x100301201100c001,0x7008005006,0xfa2e1803e8803],[0x100200100b014013,0x7006005004,0xfa200c03e8801,0xfa203003e8806,0xea68b343a999cd],[0x1002001015016004,0x100700a008005006,0x1b01801a009,0xfa2f04138b201,0x4e30808138bc01,0x4e230103a9aa04,0xfa2a3003e8808],[0x101e00200401d01c,0x6005015,0xfa202003e8802,0xfa204803e8bcf,0x4e32c483a9b112],[0x1002004021020015,24581,0xfa200c03e8801,0xfa203003e8808,0xea70f483a9b8d2],[0x100101c018022004,0x100a008005006002,0x23009007,0xfa2a2003e8bc1]]) (
  TL [[0x101003601b005004,0x100a008037002001,36871,0xfa2a083a9e982,0xfe6a1c3a9ba83,61469195],[0x103a005004019006,0x100701b00200103b,8,0xea7e21003e9b83,0xfa622003e8b84,4098057],[0x1001018006019004,0x100900700a008002,20540,0xfa2f0003f29c0,0xfa622403f23c1,4103053],[0x103d00401001b005,0x7008006002001,61457032]])) (
  TL [[0x1006025010024005,0x7008004002001,0xfa2f04138d201,0xfa600c138dc01,0xea72a3403f2809,4102802],[0x102600501901b006,0x1007004002001027,0xa008009,0xfdee2003f2803,0x4e3844003f2009,20507664],[0x100100501b019006,0x1028007008004002,41,0xfcae2403e8bc1,4161549],[0x100602b02a010005,0x100a008004002001,36871,0xfa200c03f9bc1,0xea7463403f2a89,4102162],[0x100600101002f005,0x7008004030002,0xfa2a003a9d980,0xfa202003f8284,4102162],[0x103101b00c006001,0x1007004002005032,0xa008009,0xea74e0c3a99b80,0xfa2e103a9e084,20511757],[0x100101900501b006,0x1033007008004002,52,0xfa2f0003f29c0,0xea68e1803ea986,61458569],[0x101003500c005001,28680,0xfcaf0003e89c0,0xfde62403e9803,4102802]])
noncomputable def s52_h7 (i : Nat) : List Nat := s52_hT7.get [] i
noncomputable def s52_chk7 (j : Nat) : Bool := stOKF true s52_T s52_t 6 15 s52_st6 (s52_st7 j) (s52_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s52_C7_0 : sp s52_chk7 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s52_C7_1 : sp s52_chk7 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s52_C7_2 : sp s52_chk7 4 16 := span_ok (by decide +kernel)
theorem s52_C7 : sp s52_chk7 20 0 := (range_split s52_C7_0 (range_split s52_C7_1 s52_C7_2))
theorem s52_I7 : LevelNF true s52_T 7 20 s52_st7 := levelStepF s52_B s52_W s52_I6 s52_C7
noncomputable def s52_stT8 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,6)]
noncomputable def s52_st8 (i : Nat) : List Nat := getW swAt (s52_stT8.get (0,0) i)
noncomputable def s52_hT8 : BTree (List Nat) := 
  TL [[0x2d02c00a009002,0xea645003a98840,0xea68d003a99a40,0xea6c5083a9a842,0xea70d083a9ba42,0xea7450c3a9c843,0xea78d0c3a9da43,0xea7a11c138f006,0xea7e91c3a9f147,0xea821303aa0347,0xea869303aa114c,61481804]]
noncomputable def s52_h8 (i : Nat) : List Nat := s52_hT8.get [] i
noncomputable def s52_chk8 (j : Nat) : Bool := stOKF true s52_T s52_t 7 20 s52_st7 (s52_st8 j) (s52_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s52_C8 : sp s52_chk8 1 0 := span_ok (by decide +kernel)
theorem s52_I8 : LevelNF true s52_T 8 1 s52_st8 := levelStepF s52_B s52_W s52_I7 s52_C8
theorem s52_L : LowN true s52_R s52_T 9 := lowSearchF s52_B s52_I8 (by omega) (by decide +kernel)

def s37_T : Nat := dup64 0xeaa8a8a8eaa8a8a8
def s37_R : List Nat := [0, 1, 2, 3, 4]
def s37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,17,25),(4,9,25)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
theorem s37_S0 : SliceN true s37_R s37_T (dup64 0xff00ff00ff00ff00,6,[0, 1, 2, 4]) := mkSlice (w:=8) s37_B s31_B s31_L (by decide +kernel)
def s37_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff00,6,[0,1,2,4])
  | _ => (0,0,[])
theorem s37_Y : ∀ i < 1, SliceN true s37_R s37_T (s37_zAt i) := by
  intro i hi; interval_cases i
  · exact s37_S0
noncomputable def s37_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s37_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s37_cT.get (0,[]) i
noncomputable def s37_cutAt (i : Nat) : CutV := mkCutF true s37_zAt (s37_cAt i)
noncomputable def s37_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s37_kcAt (_ : Nat) : List Nat := []
def s37_permAt (_ : Nat) : List Nat := []
noncomputable def s37_t : FTabs := ⟨1, s37_cutAt, [(3,8),(5,32),(30,0x40000000),(25,33554432),(11,2048),(19,524288),(13,8192),(21,2097152)], 0, s37_kwAt, 0, s37_kcAt, 0, s37_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s37_W : FTabsP true s37_R s37_T s37_t :=
  ⟨cutsGoodF s37_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s37_T (s37_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s37_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s37_T (s37_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s37_st5 (_ : Nat) : List Nat := []
theorem s37_I5 : LevelNF true s37_T 5 0 s37_st5 := by intro j hj; omega
noncomputable def s37_stT6 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s37_st6 (i : Nat) : List Nat := getW swAt (s37_stT6.get (0,0) i)
noncomputable def s37_hT6 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s37_h6 (i : Nat) : List Nat := s37_hT6.get [] i
noncomputable def s37_chk6 (j : Nat) : Bool := stOKF true s37_T s37_t 5 0 s37_st5 (s37_st6 j) (s37_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s37_C6 : sp s37_chk6 1 0 := span_ok (by decide +kernel)
theorem s37_I6 : LevelNF true s37_T 6 1 s37_st6 := levelStepF s37_B s37_W s37_I5 s37_C6
theorem s37_L : LowN true s37_R s37_T 7 := lowSearchF s37_B s37_I6 (by omega) (by decide +kernel)

def s35_T : Nat := dup64 0xeaa8a8a8c8888888
def s35_R : List Nat := [0, 1, 2, 3, 4, 5]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,26,30),(3,22,30),(4,14,30),(5,5,37)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
theorem s35_S0 : SliceN true s35_R s35_T (dup64 0xff00ff00ff00ff00,7,[0, 1, 2, 4, 5]) := mkSlice (w:=8) s35_B s29_B s29_L (by decide +kernel)
def s35_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff00,7,[0,1,2,4,5])
  | _ => (0,0,[])
theorem s35_Y : ∀ i < 1, SliceN true s35_R s35_T (s35_zAt i) := by
  intro i hi; interval_cases i
  · exact s35_S0
noncomputable def s35_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s35_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s35_cT.get (0,[]) i
noncomputable def s35_cutAt (i : Nat) : CutV := mkCutF true s35_zAt (s35_cAt i)
noncomputable def s35_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s35_kcAt (_ : Nat) : List Nat := []
def s35_permAt (_ : Nat) : List Nat := []
noncomputable def s35_t : FTabs := ⟨1, s35_cutAt, [(30,0x40000000),(3,8),(37,0x2000000000),(57,0x200000000000000),(7,128),(11,2048),(19,524288),(35,0x800000000),(45,0x200000000000),(53,0x20000000000000)], 0, s35_kwAt, 0, s35_kcAt, 0, s35_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_W : FTabsP true s35_R s35_T s35_t :=
  ⟨cutsGoodF s35_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s35_T (s35_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s35_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s35_T (s35_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s35_st6 (_ : Nat) : List Nat := []
theorem s35_I6 : LevelNF true s35_T 6 0 s35_st6 := by intro j hj; omega
noncomputable def s35_stT7 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,6)]
noncomputable def s35_st7 (i : Nat) : List Nat := getW swAt (s35_stT7.get (0,0) i)
noncomputable def s35_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s35_h7 (i : Nat) : List Nat := s35_hT7.get [] i
noncomputable def s35_chk7 (j : Nat) : Bool := stOKF true s35_T s35_t 6 0 s35_st6 (s35_st7 j) (s35_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_C7 : sp s35_chk7 1 0 := span_ok (by decide +kernel)
theorem s35_I7 : LevelNF true s35_T 7 1 s35_st7 := levelStepF s35_B s35_W s35_I6 s35_C7
theorem s35_L : LowN true s35_R s35_T 8 := lowSearchF s35_B s35_I7 (by omega) (by decide +kernel)

def s36_T : Nat := dup64 0xeaaac888eaaac888
def s36_R : List Nat := [0, 1, 2, 3, 4]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,1,17)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
theorem s36_S0 : SliceN true s36_R s36_T (dup64 0xf0f0f0f0f0f0f0f0,4,[0, 1, 3, 4]) := mkSlice (w:=4) s36_B s30_B s30_L (by decide +kernel)
def s36_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f0,4,[0,1,3,4])
  | _ => (0,0,[])
theorem s36_Y : ∀ i < 1, SliceN true s36_R s36_T (s36_zAt i) := by
  intro i hi; interval_cases i
  · exact s36_S0
noncomputable def s36_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s36_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s36_cT.get (0,[]) i
noncomputable def s36_cutAt (i : Nat) : CutV := mkCutF true s36_zAt (s36_cAt i)
noncomputable def s36_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s36_kcAt (_ : Nat) : List Nat := []
def s36_permAt (_ : Nat) : List Nat := []
noncomputable def s36_t : FTabs := ⟨1, s36_cutAt, [(3,8),(14,16384),(17,131072),(7,128),(11,2048)], 0, s36_kwAt, 0, s36_kcAt, 0, s36_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s36_W : FTabsP true s36_R s36_T s36_t :=
  ⟨cutsGoodF s36_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s36_T (s36_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s36_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s36_T (s36_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s36_st3 (_ : Nat) : List Nat := []
theorem s36_I3 : LevelNF true s36_T 3 0 s36_st3 := by intro j hj; omega
noncomputable def s36_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s36_st4 (i : Nat) : List Nat := getW swAt (s36_stT4.get (0,0) i)
noncomputable def s36_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s36_h4 (i : Nat) : List Nat := s36_hT4.get [] i
noncomputable def s36_chk4 (j : Nat) : Bool := stOKF true s36_T s36_t 3 0 s36_st3 (s36_st4 j) (s36_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s36_C4 : sp s36_chk4 1 0 := span_ok (by decide +kernel)
theorem s36_I4 : LevelNF true s36_T 4 1 s36_st4 := levelStepF s36_B s36_W s36_I3 s36_C4
theorem s36_L : LowN true s36_R s36_T 5 := lowSearchF s36_B s36_I4 (by omega) (by decide +kernel)

def s40_T : Nat := dup64 0xeac8e0c0eac0c0c0
def s40_R : List Nat := [0, 1, 2, 3, 4, 5]
def s40_E : List (Nat × Nat × Nat) := [(0,24,25),(1,4,6),(2,2,6),(3,17,25),(4,9,25),(5,13,45)]
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
theorem s40_S0 : SliceN true s40_R s40_T (dup64 0xaaaaaaaaaaaaaaaa,7,[1, 3, 4, 2, 5]) := mkSlice (w:=1) s40_B s2_B s2_L (by decide +kernel)
def s40_zAt : Nat → SliceD
  | 0 => (dup64 0xaaaaaaaaaaaaaaaa,7,[1,3,4,2,5])
  | _ => (0,0,[])
theorem s40_Y : ∀ i < 1, SliceN true s40_R s40_T (s40_zAt i) := by
  intro i hi; interval_cases i
  · exact s40_S0
noncomputable def s40_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s40_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s40_cT.get (0,[]) i
noncomputable def s40_cutAt (i : Nat) : CutV := mkCutF true s40_zAt (s40_cAt i)
noncomputable def s40_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s40_kcAt (_ : Nat) : List Nat := []
def s40_permAt (_ : Nat) : List Nat := []
noncomputable def s40_t : FTabs := ⟨1, s40_cutAt, [(25,33554432),(6,64),(45,0x200000000000),(51,0x8000000000000),(7,128),(14,16384),(22,4194304),(27,0x8000000),(29,0x20000000),(38,0x4000000000)], 0, s40_kwAt, 0, s40_kcAt, 0, s40_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_W : FTabsP true s40_R s40_T s40_t :=
  ⟨cutsGoodF s40_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s40_T (s40_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s40_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s40_T (s40_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s40_st6 (_ : Nat) : List Nat := []
theorem s40_I6 : LevelNF true s40_T 6 0 s40_st6 := by intro j hj; omega
noncomputable def s40_stT7 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,6)]
noncomputable def s40_st7 (i : Nat) : List Nat := getW swAt (s40_stT7.get (0,0) i)
noncomputable def s40_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s40_h7 (i : Nat) : List Nat := s40_hT7.get [] i
noncomputable def s40_chk7 (j : Nat) : Bool := stOKF true s40_T s40_t 6 0 s40_st6 (s40_st7 j) (s40_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_C7 : sp s40_chk7 1 0 := span_ok (by decide +kernel)
theorem s40_I7 : LevelNF true s40_T 7 1 s40_st7 := levelStepF s40_B s40_W s40_I6 s40_C7
theorem s40_L : LowN true s40_R s40_T 8 := lowSearchF s40_B s40_I7 (by omega) (by decide +kernel)

def s0_T : Nat := mk128 0xeeeaeac8eee0eac0 0xeaeaeac0eac0eac0
def s0_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def s0_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,33,49),(5,17,49),(6,21,85)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
theorem s0_S0 : SliceN true s0_R s0_T (dup64 0xaaaaaaaaaaaaaaaa,8,[3, 1, 4, 5, 2, 6]) := mkSlice (w:=1) s0_B s1_B s1_L (by decide +kernel)
theorem s0_S1 : SliceN true s0_R s0_T (dup64 0xcccccccccccccccc,8,[2, 0, 3, 4, 6, 5]) := mkSlice (w:=2) s0_B s28_B s28_L (by decide +kernel)
theorem s0_S2 : SliceN true s0_R s0_T (dup64 0xc0c0c0c0c0c0c0c,7,[0, 3, 4, 6, 5]) := mkSlice (w:=2) s0_B s29_B s29_L (by decide +kernel)
theorem s0_S3 : SliceN true s0_R s0_T (dup64 0xaa00aa00aa00aa,7,[1, 4, 5, 2, 6]) := mkSlice (w:=1) s0_B s2_B s2_L (by decide +kernel)
theorem s0_S4 : SliceN true s0_R s0_T (dup64 0xffff0000ffff0000,8,[0, 1, 2, 3, 6, 5]) := mkSlice (w:=16) s0_B s45_B s45_L (by decide +kernel)
theorem s0_S5 : SliceN true s0_R s0_T (dup64 0xffff0000ffff,6,[0, 1, 2, 3, 5, 6]) := mkSlice (w:=0) s0_B s44_B s44_L (by decide +kernel)
theorem s0_S6 : SliceN true s0_R s0_T (dup64 0xffffffff00000000,8,[0, 1, 2, 3, 4, 6]) := mkSlice (w:=32) s0_B s49_B s49_L (by decide +kernel)
theorem s0_S7 : SliceN true s0_R s0_T (dup64 0xffffffff,8,[0, 1, 2, 3, 4, 6]) := mkSlice (w:=0) s0_B s48_B s48_L (by decide +kernel)
theorem s0_S8 : SliceN true s0_R s0_T (mk128 0xffffffffffffffff 0,9,[0, 1, 2, 3, 4, 5]) := mkSlice (w:=64) s0_B s52_B s52_L (by decide +kernel)
theorem s0_S9 : SliceN true s0_R s0_T (mk128 0xffff0000ffff 0,5,[0, 1, 2, 3, 5]) := mkSlice (w:=64) s0_B s41_B s41_L (by decide +kernel)
theorem s0_S10 : SliceN true s0_R s0_T (dup64 0xffff00000000,5,[0, 1, 2, 3, 6]) := mkSlice (w:=32) s0_B s41_B s41_L (by decide +kernel)
theorem s0_S11 : SliceN true s0_R s0_T (dup64 0xcccccccc00000000,7,[2, 0, 3, 4, 6]) := mkSlice (w:=34) s0_B s34_B s34_L (by decide +kernel)
theorem s0_S12 : SliceN true s0_R s0_T (dup64 0xf0f0f0f00000000,7,[0, 3, 4, 1, 6]) := mkSlice (w:=32) s0_B s37_B s37_L (by decide +kernel)
theorem s0_S13 : SliceN true s0_R s0_T (mk128 0xf0f0f0f0f0f0f0f 0,7,[0, 3, 1, 4, 5]) := mkSlice (w:=64) s0_B s29_B s29_L (by decide +kernel)
theorem s0_S14 : SliceN true s0_R s0_T (dup64 0xf0f0f0f0f0f0f0f,8,[0, 3, 4, 1, 6, 5]) := mkSlice (w:=0) s0_B s35_B s35_L (by decide +kernel)
theorem s0_S15 : SliceN true s0_R s0_T (dup64 0xffff0000,7,[0, 1, 2, 3, 6]) := mkSlice (w:=16) s0_B s2_B s2_L (by decide +kernel)
theorem s0_S16 : SliceN true s0_R s0_T (dup64 0xc0c0c0c00000000,6,[0, 3, 4, 6]) := mkSlice (w:=34) s0_B s31_B s31_L (by decide +kernel)
theorem s0_S17 : SliceN true s0_R s0_T (mk128 0xffffffff 0,7,[0, 1, 2, 3, 4]) := mkSlice (w:=64) s0_B s2_B s2_L (by decide +kernel)
theorem s0_S18 : SliceN true s0_R s0_T (mk128 0xffffffff00000000 0,7,[0, 1, 2, 3, 4]) := mkSlice (w:=96) s0_B s50_B s50_L (by decide +kernel)
theorem s0_S19 : SliceN true s0_R s0_T (dup64 0xcccc0000cccc0000,5,[2, 0, 3, 6, 5]) := mkSlice (w:=18) s0_B s33_B s33_L (by decide +kernel)
theorem s0_S20 : SliceN true s0_R s0_T (dup64 0xf0f00000f0f0000,5,[0, 3, 1, 6, 5]) := mkSlice (w:=16) s0_B s36_B s36_L (by decide +kernel)
theorem s0_S21 : SliceN true s0_R s0_T (dup64 0xff00ff00ff00ff,8,[0, 1, 2, 4, 5, 6]) := mkSlice (w:=0) s0_B s40_B s40_L (by decide +kernel)
theorem s0_S22 : SliceN true s0_R s0_T (dup64 0xff000000ff0000,5,[0, 2, 1, 5, 6]) := mkSlice (w:=16) s0_B s41_B s41_L (by decide +kernel)
def s0_zAt : Nat → SliceD
  | 0 => (dup64 0xaaaaaaaaaaaaaaaa,8,[3,1,4,5,2,6])
  | 1 => (dup64 0xcccccccccccccccc,8,[2,0,3,4,6,5])
  | 2 => (dup64 0xc0c0c0c0c0c0c0c,7,[0,3,4,6,5])
  | 3 => (dup64 0xaa00aa00aa00aa,7,[1,4,5,2,6])
  | 4 => (dup64 0xffff0000ffff0000,8,[0,1,2,3,6,5])
  | 5 => (dup64 0xffff0000ffff,6,[0,1,2,3,5,6])
  | 6 => (dup64 0xffffffff00000000,8,[0,1,2,3,4,6])
  | 7 => (dup64 0xffffffff,8,[0,1,2,3,4,6])
  | 8 => (mk128 0xffffffffffffffff 0,9,[0,1,2,3,4,5])
  | 9 => (mk128 0xffff0000ffff 0,5,[0,1,2,3,5])
  | 10 => (dup64 0xffff00000000,5,[0,1,2,3,6])
  | 11 => (dup64 0xcccccccc00000000,7,[2,0,3,4,6])
  | 12 => (dup64 0xf0f0f0f00000000,7,[0,3,4,1,6])
  | 13 => (mk128 0xf0f0f0f0f0f0f0f 0,7,[0,3,1,4,5])
  | 14 => (dup64 0xf0f0f0f0f0f0f0f,8,[0,3,4,1,6,5])
  | 15 => (dup64 0xffff0000,7,[0,1,2,3,6])
  | 16 => (dup64 0xc0c0c0c00000000,6,[0,3,4,6])
  | 17 => (mk128 0xffffffff 0,7,[0,1,2,3,4])
  | 18 => (mk128 0xffffffff00000000 0,7,[0,1,2,3,4])
  | 19 => (dup64 0xcccc0000cccc0000,5,[2,0,3,6,5])
  | 20 => (dup64 0xf0f00000f0f0000,5,[0,3,1,6,5])
  | 21 => (dup64 0xff00ff00ff00ff,8,[0,1,2,4,5,6])
  | 22 => (dup64 0xff000000ff0000,5,[0,2,1,5,6])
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
noncomputable def s0_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(3,0,2)]),(3,[(3,0,1)]),(5,[])]) (
  TL [(0,[(2,2,4)]),(3,[(2,1,3)]),(22,[]),(8,[(3,3,4)]),(14,[(3,1,2)]),(1,[(3,2,3)]),(2,[(3,1,2)])])) (
  TL [(12,[]),(13,[]),(1,[(0,1,3)]),(8,[(0,0,4)]),(14,[(0,0,2)]),(2,[(0,0,2)]),(3,[(0,0,1)]),(15,[])])) (TN (
  TL [(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(8,[(0,0,1)]),(4,[(2,0,2)])]) (
  TL [(16,[]),(17,[]),(18,[]),(8,[(2,1,3)]),(19,[]),(8,[(0,1,4)]),(20,[]),(21,[(3,2,3)])]))
noncomputable def s0_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s0_cT.get (0,[]) i
noncomputable def s0_cutAt (i : Nat) : CutV := mkCutF true s0_zAt (s0_cAt i)
noncomputable def s0_kwT : BTree KwD := TN (
  TL [(85,26,81,30,21,90),(99,12,98,13,97,14),(90,37,88,39,74,53),(49,74,33,90,48,75),(53,74,37,90,52,75),(90,5,88,7,82,13),(90,21,82,29,26,85),(90,21,26,85,88,23)]) (
  TL [(85,10,84,11,81,14),(85,74,81,78,69,90),(85,26,21,90,84,27),(90,33,82,41,74,49),(90,37,74,53,88,39),(90,21,88,23,26,85),(90,37,82,45,74,53)])
noncomputable def s0_kwAt (i : Nat) : KwD := s0_kwT.get (0,0,0,0,0,0) i
noncomputable def s0_kcT : BTree (List Nat) := 
  TL [[1,2,3],[1,2,4],[5,6,7],[8,9,3],[8,0,10],[5,11,12],[1,13,10],[5,14,12]]
noncomputable def s0_kcAt (i : Nat) : List Nat := s0_kcT.get [] i
def s0_permAt : Nat → List Nat
  | 0 => []
  | _ => []
noncomputable def s0_t : FTabs := ⟨39, s0_cutAt, [(6,64),(9,512),(49,0x2000000000000),(85,mk128 2097152 0),(90,mk128 67108864 0),(99,mk128 0x800000000 0),(14,16384),(13,8192),(22,4194304),(7,128),(51,0x8000000000000),(25,33554432),(53,0x20000000000000),(41,0x20000000000),(70,mk128 64 0),(73,mk128 512 0),(38,0x4000000000),(11,2048),(23,8388608),(27,0x8000000),(45,0x200000000000),(29,0x20000000),(30,0x40000000),(39,0x8000000000),(46,0x400000000000),(77,mk128 8192 0),(78,mk128 16384 0),(122,mk128 0x400000000000000 0),(43,0x80000000000)], 15, s0_kwAt, 8, s0_kcAt, 1, s0_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_W : FTabsP true s0_R s0_T s0_t :=
  ⟨cutsGoodF s0_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s0_T (s0_kwAt j)) 15 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s0_kcAt j).all (fun e => Nat.blt e 15)) 8 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s0_T (s0_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s0_st7 (_ : Nat) : List Nat := []
theorem s0_I7 : LevelNF true s0_T 7 0 s0_st7 := by intro j hj; omega
noncomputable def s0_stT8 : BTree (Nat × Nat) := 
  TL [(0x4003002001024,0x25006005),(0x3002020001012,0x25006004)]
noncomputable def s0_st8 (i : Nat) : List Nat := getW swAt (s0_stT8.get (0,0) i)
noncomputable def s0_hT8 : BTree (List Nat) := 
  TL [[0x1001002006008007,0x100a00900400300c,53259],[0x1002001005017008,0xd00c004016]]
noncomputable def s0_h8 (i : Nat) : List Nat := s0_hT8.get [] i
noncomputable def s0_chk8 (j : Nat) : Bool := stOKF true s0_T s0_t 7 0 s0_st7 (s0_st8 j) (s0_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C8 : sp s0_chk8 2 0 := span_ok (by decide +kernel)
theorem s0_I8 : LevelNF true s0_T 8 2 s0_st8 := levelStepF s0_B s0_W s0_I7 s0_C8
noncomputable def s0_stT9 : BTree (Nat × Nat) := TN (
  TL [(0x4003002001018,0x25006005),(0x4003002001026,0x25006005),(0x4003002001012,0x25006005),(0x4003002001027,151557),(0x4003002001028,151557),(0x4003002001029,0x25006005),(0x4003002020001,0x25006005),(0x2a004003002001,0x25006005)]) (
  TL [(0x400300200102b,0x25006005),(0x4003002001011,0x25006005),(0x5004003002001,151596),(0x400300200102d,151557)])
noncomputable def s0_st9 (i : Nat) : List Nat := getW swAt (s0_stT9.get (0,0) i)
noncomputable def s0_hT9 : BTree (List Nat) := TN (
  TL [[0x100e004003002001,20495,0x4e2231003e8804,61443012],[0x1012011004001003,16,0x4e2431003e9804,0x4e26f1003eb344],[0x1008014004005001,0x100301801500d013,0x1600900a,0xfa2d0413888c1,0xfa4008138a3c1,0xea6423c1389002,20487059],[0x101801100a004001,0x1900e00901a],[0x101100e004009001,27],[0x101c00e003002004,5,0x4e2231003e8804,20491204],[0x1017008005003002,0x100401801d01e00e,0xc00900d00a,0x4e2ca001388880,0x4e220243a99084,20491158],[0x5012011004003,0x4e2e35803e9016,20485078]]) (
  TL [[0x1011012008005003,0x100a00400101801f,0x2202102000900d,0x4e30f0013890c0,0x4e262281389003,20495254],[0x1018024008005004,0x100d00a003002023,0x27026025009,0x4e28f0413888c1,0x4e2a23c1389002,20495251],[0x1b01100e009004],[0x101a01801100a004,0x1900e009]])
noncomputable def s0_h9 (i : Nat) : List Nat := s0_hT9.get [] i
noncomputable def s0_chk9 (j : Nat) : Bool := stOKF true s0_T s0_t 8 2 s0_st8 (s0_st9 j) (s0_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C9_0 : sp s0_chk9 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C9_1 : sp s0_chk9 4 8 := span_ok (by decide +kernel)
theorem s0_C9 : sp s0_chk9 12 0 := (range_split s0_C9_0 s0_C9_1)
theorem s0_I9 : LevelNF true s0_T 9 12 s0_st9 := levelStepF s0_B s0_W s0_I8 s0_C9
noncomputable def s0_stT10 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,151558)]
noncomputable def s0_st10 (i : Nat) : List Nat := getW swAt (s0_stT10.get (0,0) i)
noncomputable def s0_hT10 : BTree (List Nat) := 
  TL [[0x100500900a004003,33558539,0xea649043a98840,0xea682103a99843,0xea6c91c3a9aa84,0xea7052c3a9b848,0xea74d3c3a9cb4c,0xea78e403a9d990]]
noncomputable def s0_h10 (i : Nat) : List Nat := s0_hT10.get [] i
noncomputable def s0_chk10 (j : Nat) : Bool := stOKF true s0_T s0_t 9 12 s0_st9 (s0_st10 j) (s0_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C10 : sp s0_chk10 1 0 := span_ok (by decide +kernel)
theorem s0_I10 : LevelNF true s0_T 10 1 s0_st10 := levelStepF s0_B s0_W s0_I9 s0_C10
theorem s0_L : LowN true s0_R s0_T 11 := lowSearchF s0_B s0_I10 (by omega) (by decide +kernel)

def s82_T : Nat := dup64 0xeaa8c888eaa8c888
def s82_R : List Nat := [0, 1, 2, 3, 4]
def s82_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21)]
theorem s82_B : baseOK s82_T s82_R s82_E = true := by decide +kernel
theorem s82_L : LowN false s82_R s82_T 7 := lower_down s29_L

def s55_T : Nat := dup64 0xeee0eac0eee0eac0
def s55_R : List Nat := [0, 1, 2, 3, 4]
def s55_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21)]
theorem s55_B : baseOK s55_T s55_R s55_E = true := by decide +kernel
theorem s55_L : LowN false s55_R s55_T 7 := lower_down s2_L

def s98_T : Nat := dup64 0xeeeaeaeaeee0eac0
def s98_R : List Nat := [0, 1, 2, 3, 4, 5]
def s98_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21),(5,1,33)]
theorem s98_B : baseOK s98_T s98_R s98_E = true := by decide +kernel
theorem s98_L : LowN false s98_R s98_T 8 := lower_down s45_L

def s101_T : Nat := dup64 0xeee0eac0eac0eac0
def s101_R : List Nat := [0, 1, 2, 3, 4, 5]
def s101_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,37,53),(5,21,53)]
theorem s101_B : baseOK s101_T s101_R s101_E = true := by decide +kernel
theorem s101_L : LowN false s101_R s101_T 8 := lower_down s48_L

def s87_T : Nat := dup64 0xfeeeeeeafeeeeeea
def s87_R : List Nat := [0, 1, 2, 3, 4]
def s87_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,2,18)]
theorem s87_B : baseOK s87_T s87_R s87_E = true := by decide +kernel
theorem s87_L : LowN false s87_R s87_T 7 := lower_down s34_L

def s105_T : Nat := dup64 0xeeeaeac8eee0eac0
def s105_R : List Nat := [0, 1, 2, 3, 4, 5]
def s105_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21),(5,3,35)]
theorem s105_B : baseOK s105_T s105_R s105_E = true := by decide +kernel
theorem s105_L : LowN false s105_R s105_T 9 := lower_down s52_L

def s83_T : Nat := dup64 0xeac8eac8eac8eac8
def s83_R : List Nat := [0, 1, 2, 3]
def s83_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s83_B : baseOK s83_T s83_R s83_E = true := by decide +kernel
theorem s83_L : LowN false s83_R s83_T 4 := lower_down s30_L

def s97_T : Nat := dup64 0xeac8eac0eac0eac0
def s97_R : List Nat := [0, 1, 2, 3, 4, 5]
def s97_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,35,51),(5,19,51)]
theorem s97_B : baseOK s97_T s97_R s97_E = true := by decide +kernel
theorem s97_L : LowN false s97_R s97_T 6 := lower_down s44_L

def s103_T : Nat := dup64 0xeeeaeac8eeeaeac8
def s103_R : List Nat := [0, 1, 2, 3, 4]
def s103_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s103_B : baseOK s103_T s103_R s103_E = true := by decide +kernel
theorem s103_L : LowN false s103_R s103_T 7 := lower_down s50_L

def s54_T : Nat := dup64 0xfefefeaafeeefaaa
def s54_R : List Nat := [0, 1, 2, 3, 4, 5]
def s54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,8,12),(3,4,12),(4,2,18),(5,10,42)]
theorem s54_B : baseOK s54_T s54_R s54_E = true := by decide +kernel
theorem s54_L : LowN false s54_R s54_T 8 := lower_down s1_L

def s81_T : Nat := dup64 0xfeeeeeeafaeaeaea
def s81_R : List Nat := [0, 1, 2, 3, 4, 5]
def s81_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,20,28),(4,12,28),(5,10,42)]
theorem s81_B : baseOK s81_T s81_R s81_E = true := by decide +kernel
theorem s81_L : LowN false s81_R s81_T 8 := lower_down s28_L

def s86_T : Nat := dup64 0xfeeefaeafeeefaea
def s86_R : List Nat := [0, 1, 2, 3, 4]
def s86_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,2,18)]
theorem s86_B : baseOK s86_T s86_R s86_E = true := by decide +kernel
theorem s86_L : LowN false s86_R s86_T 5 := lower_down s33_L

def s90_T : Nat := dup64 0xeaa8a8a8eaa8a8a8
def s90_R : List Nat := [0, 1, 2, 3, 4]
def s90_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,17,25),(4,9,25)]
theorem s90_B : baseOK s90_T s90_R s90_E = true := by decide +kernel
theorem s90_L : LowN false s90_R s90_T 7 := lower_down s37_L

def s84_T : Nat := dup64 0xeaa8eaa8eaa8eaa8
def s84_R : List Nat := [0, 1, 2, 3]
def s84_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s84_B : baseOK s84_T s84_R s84_E = true := by decide +kernel
theorem s84_L : LowN false s84_R s84_T 6 := lower_down s31_L

def s88_T : Nat := dup64 0xeaa8a8a8c8888888
def s88_R : List Nat := [0, 1, 2, 3, 4, 5]
def s88_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,26,30),(3,22,30),(4,14,30),(5,5,37)]
theorem s88_B : baseOK s88_T s88_R s88_E = true := by decide +kernel
theorem s88_L : LowN false s88_R s88_T 8 := lower_down s35_L

def s94_T : Nat := dup64 0xeac8eac0eac8eac0
def s94_R : List Nat := [0, 1, 2, 3, 4]
def s94_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem s94_B : baseOK s94_T s94_R s94_E = true := by decide +kernel
theorem s94_L : LowN false s94_R s94_T 5 := lower_down s41_L

def s53_T : Nat := mk128 0xeeeaeac8eee0eac0 0xeaeaeac0eac0eac0
def s53_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def s53_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,33,49),(5,17,49),(6,21,85)]
theorem s53_B : baseOK s53_T s53_R s53_E = true := by decide +kernel
theorem s53_S0 : SliceN false s53_R s53_T (dup64 0xc0c0c0c0c0c0c0c,7,[0, 3, 4, 6, 5]) := mkSlice (w:=2) s53_B s82_B s82_L (by decide +kernel)
theorem s53_S1 : SliceN false s53_R s53_T (dup64 0xaa00aa00aa00aa,7,[1, 4, 5, 2, 6]) := mkSlice (w:=1) s53_B s55_B s55_L (by decide +kernel)
theorem s53_S2 : SliceN false s53_R s53_T (dup64 0xffff0000ffff0000,8,[0, 1, 2, 3, 6, 5]) := mkSlice (w:=16) s53_B s98_B s98_L (by decide +kernel)
theorem s53_S3 : SliceN false s53_R s53_T (dup64 0xffffffff,8,[0, 1, 2, 3, 4, 6]) := mkSlice (w:=0) s53_B s101_B s101_L (by decide +kernel)
theorem s53_S4 : SliceN false s53_R s53_T (dup64 0xcccccccc00000000,7,[2, 0, 3, 4, 6]) := mkSlice (w:=34) s53_B s87_B s87_L (by decide +kernel)
theorem s53_S5 : SliceN false s53_R s53_T (mk128 0xffffffff 0,7,[0, 1, 2, 3, 4]) := mkSlice (w:=64) s53_B s55_B s55_L (by decide +kernel)
theorem s53_S6 : SliceN false s53_R s53_T (mk128 0xffffffffffffffff 0,9,[0, 1, 2, 3, 4, 5]) := mkSlice (w:=64) s53_B s105_B s105_L (by decide +kernel)
theorem s53_S7 : SliceN false s53_R s53_T (mk128 0xf0f0f0f0f0f0f0f 0,7,[0, 3, 1, 4, 5]) := mkSlice (w:=64) s53_B s82_B s82_L (by decide +kernel)
theorem s53_S8 : SliceN false s53_R s53_T (mk128 0xff000000ff0000 0,4,[0, 2, 1, 5]) := mkSlice (w:=80) s53_B s83_B s83_L (by decide +kernel)
theorem s53_S9 : SliceN false s53_R s53_T (dup64 0xffff0000,7,[0, 1, 2, 3, 6]) := mkSlice (w:=16) s53_B s55_B s55_L (by decide +kernel)
theorem s53_S10 : SliceN false s53_R s53_T (dup64 0xffff0000ffff,6,[0, 1, 2, 3, 5, 6]) := mkSlice (w:=0) s53_B s97_B s97_L (by decide +kernel)
theorem s53_S11 : SliceN false s53_R s53_T (mk128 0xffffffff00000000 0,7,[0, 1, 2, 3, 4]) := mkSlice (w:=96) s53_B s103_B s103_L (by decide +kernel)
theorem s53_S12 : SliceN false s53_R s53_T (dup64 0xaaaaaaaaaaaaaaaa,8,[3, 1, 4, 5, 2, 6]) := mkSlice (w:=1) s53_B s54_B s54_L (by decide +kernel)
theorem s53_S13 : SliceN false s53_R s53_T (dup64 0xcccccccccccccccc,8,[2, 0, 3, 4, 6, 5]) := mkSlice (w:=2) s53_B s81_B s81_L (by decide +kernel)
theorem s53_S14 : SliceN false s53_R s53_T (dup64 0xcccc0000cccc0000,5,[2, 0, 3, 6, 5]) := mkSlice (w:=18) s53_B s86_B s86_L (by decide +kernel)
theorem s53_S15 : SliceN false s53_R s53_T (dup64 0xf0f0f0f00000000,7,[0, 3, 4, 1, 6]) := mkSlice (w:=32) s53_B s90_B s90_L (by decide +kernel)
theorem s53_S16 : SliceN false s53_R s53_T (dup64 0xc0c0c0c00000000,6,[0, 3, 4, 6]) := mkSlice (w:=34) s53_B s84_B s84_L (by decide +kernel)
theorem s53_S17 : SliceN false s53_R s53_T (mk128 0xf0f0f0f00000000 0,6,[0, 1, 3, 4]) := mkSlice (w:=96) s53_B s84_B s84_L (by decide +kernel)
theorem s53_S18 : SliceN false s53_R s53_T (mk128 0xf0f00000f0f0000 0,4,[0, 3, 1, 5]) := mkSlice (w:=80) s53_B s83_B s83_L (by decide +kernel)
theorem s53_S19 : SliceN false s53_R s53_T (dup64 0xf0f0f0f0f0f0f0f,8,[0, 3, 4, 1, 6, 5]) := mkSlice (w:=0) s53_B s88_B s88_L (by decide +kernel)
theorem s53_S20 : SliceN false s53_R s53_T (dup64 0xffff00000000,5,[0, 1, 2, 3, 6]) := mkSlice (w:=32) s53_B s94_B s94_L (by decide +kernel)
theorem s53_S21 : SliceN false s53_R s53_T (mk128 0xffff0000ffff 0,5,[0, 1, 2, 3, 5]) := mkSlice (w:=64) s53_B s94_B s94_L (by decide +kernel)
theorem s53_S22 : SliceN false s53_R s53_T (mk128 0xc0c0c0c0c0c0c0c 0,4,[0, 3, 4, 5]) := mkSlice (w:=66) s53_B s83_B s83_L (by decide +kernel)
theorem s53_S23 : SliceN false s53_R s53_T (dup64 0xc0c00000c0c0000,4,[0, 3, 6, 5]) := mkSlice (w:=18) s53_B s83_B s83_L (by decide +kernel)
theorem s53_S24 : SliceN false s53_R s53_T (mk128 0xffff00000000 0,4,[0, 1, 2, 3]) := mkSlice (w:=96) s53_B s83_B s83_L (by decide +kernel)
def s53_zAt : Nat → SliceD
  | 0 => (dup64 0xc0c0c0c0c0c0c0c,7,[0,3,4,6,5])
  | 1 => (dup64 0xaa00aa00aa00aa,7,[1,4,5,2,6])
  | 2 => (dup64 0xffff0000ffff0000,8,[0,1,2,3,6,5])
  | 3 => (dup64 0xffffffff,8,[0,1,2,3,4,6])
  | 4 => (dup64 0xcccccccc00000000,7,[2,0,3,4,6])
  | 5 => (mk128 0xffffffff 0,7,[0,1,2,3,4])
  | 6 => (mk128 0xffffffffffffffff 0,9,[0,1,2,3,4,5])
  | 7 => (mk128 0xf0f0f0f0f0f0f0f 0,7,[0,3,1,4,5])
  | 8 => (mk128 0xff000000ff0000 0,4,[0,2,1,5])
  | 9 => (dup64 0xffff0000,7,[0,1,2,3,6])
  | 10 => (dup64 0xffff0000ffff,6,[0,1,2,3,5,6])
  | 11 => (mk128 0xffffffff00000000 0,7,[0,1,2,3,4])
  | 12 => (dup64 0xaaaaaaaaaaaaaaaa,8,[3,1,4,5,2,6])
  | 13 => (dup64 0xcccccccccccccccc,8,[2,0,3,4,6,5])
  | 14 => (dup64 0xcccc0000cccc0000,5,[2,0,3,6,5])
  | 15 => (dup64 0xf0f0f0f00000000,7,[0,3,4,1,6])
  | 16 => (dup64 0xc0c0c0c00000000,6,[0,3,4,6])
  | 17 => (mk128 0xf0f0f0f00000000 0,6,[0,1,3,4])
  | 18 => (mk128 0xf0f00000f0f0000 0,4,[0,3,1,5])
  | 19 => (dup64 0xf0f0f0f0f0f0f0f,8,[0,3,4,1,6,5])
  | 20 => (dup64 0xffff00000000,5,[0,1,2,3,6])
  | 21 => (mk128 0xffff0000ffff 0,5,[0,1,2,3,5])
  | 22 => (mk128 0xc0c0c0c0c0c0c0c 0,4,[0,3,4,5])
  | 23 => (dup64 0xc0c00000c0c0000,4,[0,3,6,5])
  | 24 => (mk128 0xffff00000000 0,4,[0,1,2,3])
  | _ => (0,0,[])
theorem s53_Y : ∀ i < 25, SliceN false s53_R s53_T (s53_zAt i) := by
  intro i hi; interval_cases i
  · exact s53_S0
  · exact s53_S1
  · exact s53_S2
  · exact s53_S3
  · exact s53_S4
  · exact s53_S5
  · exact s53_S6
  · exact s53_S7
  · exact s53_S8
  · exact s53_S9
  · exact s53_S10
  · exact s53_S11
  · exact s53_S12
  · exact s53_S13
  · exact s53_S14
  · exact s53_S15
  · exact s53_S16
  · exact s53_S17
  · exact s53_S18
  · exact s53_S19
  · exact s53_S20
  · exact s53_S21
  · exact s53_S22
  · exact s53_S23
  · exact s53_S24
noncomputable def s53_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(0,0,3)]),(1,[(0,0,4)]),(5,[(0,0,1)])]) (
  TL [(1,[(0,1,2)]),(16,[(0,2,3)])])) (
  TL [(0,[(0,0,2)]),(1,[(0,0,1)]),(12,[(0,1,5),(1,6,2)]),(22,[]),(1,[(0,0,4),(1,5,1)]),(7,[(0,0,3)]),(23,[]),(2,[(0,1,4)])])) (TN (
  TL [(6,[(0,0,3),(1,6,1)]),(6,[(0,0,3),(1,6,2)]),(6,[(0,0,3),(1,6,4)]),(6,[]),(6,[(0,0,3)]),(18,[]),(5,[(0,0,3),(1,5,4)]),(9,[(0,0,3),(1,5,4)])]) (
  TL [(6,[(0,1,4)]),(2,[(1,2,3),(0,6,4)]),(1,[(1,1,3)]),(6,[(1,3,4),(0,6,0)]),(6,[(1,3,4)]),(19,[(0,1,2)]),(7,[(0,1,3)]),(15,[(0,1,2)])]))) (TN (TN (
  TL [(9,[(0,0,1)]),(12,[(0,2,5)]),(13,[(0,3,4)]),(4,[(0,3,4)]),(6,[(1,0,1),(0,6,3)]),(0,[(0,2,3)]),(1,[(0,1,4)]),(14,[])]) (
  TL [(9,[(0,1,2)]),(1,[(0,0,3)]),(5,[(0,1,4)]),(3,[(1,2,3)]),(9,[(1,2,3)]),(1,[(0,3,4)]),(5,[(1,2,3)]),(1,[(0,3,4),(1,5,2)])])) (TN (
  TL [(21,[]),(13,[(1,1,2),(0,6,3)]),(6,[(1,0,3),(0,6,4)]),(7,[(1,0,1)]),(5,[(1,0,3)]),(11,[(1,0,3)]),(13,[(1,1,2),(0,6,4)]),(2,[(1,0,3),(0,6,4)])]) (
  TL [(24,[]),(1,[(1,0,1)]),(6,[(1,1,4),(0,6,0)]),(6,[(1,1,4)]),(0,[(0,1,3)]),(12,[(1,1,2),(0,6,5)]),(1,[(1,0,1),(0,5,4)]),(5,[(1,1,3)])])))) (TN (TN (TN (
  TL [(4,[(0,1,4)]),(6,[(0,0,1)]),(7,[]),(8,[]),(5,[(0,0,1),(1,5,4)]),(9,[(0,0,1),(1,5,4)]),(10,[]),(11,[])]) (
  TL [(9,[(0,1,4)]),(6,[(1,0,4),(0,6,1)]),(6,[(1,0,4)]),(6,[(1,0,4),(0,6,3)]),(4,[(1,1,2)]),(15,[(1,0,1)]),(9,[(0,0,4)]),(1,[(0,0,3),(1,5,2)])])) (TN (
  TL [(19,[(0,0,1)]),(3,[(0,0,3)]),(5,[(0,0,3)]),(9,[(0,0,3)]),(6,[(1,0,3)]),(2,[(1,0,3)]),(9,[(1,0,3)]),(20,[])]) (
  TL [(6,[(0,3,4)]),(6,[(0,3,4),(1,6,2)]),(6,[(0,1,3)]),(3,[(0,1,3)]),(5,[(0,1,3)]),(9,[(0,1,3)]),(6,[(1,1,3)]),(6,[(0,1,4),(1,3,4)])]))) (TN (TN (
  TL [(6,[(1,0,1),(0,6,4)]),(9,[]),(6,[(1,0,1)]),(15,[]),(16,[]),(2,[(1,0,2)]),(5,[]),(17,[])]) (
  TL [(9,[(0,2,4)]),(9,[(0,2,4),(1,5,3)]),(9,[(1,3,4)]),(5,[(1,3,4)]),(1,[(1,3,4)]),(1,[(1,1,4)]),(6,[(0,1,4),(1,6,0)]),(1,[(0,0,1),(1,5,4)])])) (TN (
  TL [(9,[(1,0,3),(0,5,4)]),(13,[(1,1,2)]),(6,[(0,0,4),(1,6,3)]),(6,[(0,0,4)]),(5,[(0,0,4)]),(13,[(0,1,3)]),(19,[(0,0,2)]),(12,[(0,1,2)])]) (
  TL [(4,[(1,2,4)]),(7,[(0,2,3)]),(0,[(0,1,2)]),(1,[(0,1,3)]),(17,[(0,2,3)]),(15,[(1,1,2)]),(4,[(1,2,3)]),(17,[(1,2,3)])]))))
noncomputable def s53_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s53_cT.get (0,[]) i
noncomputable def s53_cutAt (i : Nat) : CutV := mkCutF false s53_zAt (s53_cAt i)
noncomputable def s53_kwT : BTree KwD := TN (TN (TN (TN (TN (
  TL [(9,114,8,49,1,90),(90,33,82,9,74,49),(49,74,33,90,48,9),(49,74,48,9,33,90),(85,26,84,9,21,90),(90,21,82,9,26,85),(85,35,69,49,21,99),(85,10,84,9,81,6)]) (
  TL [(85,10,28,9,81,6),(9,114,8,49,3,90),(90,35,82,9,74,49),(49,74,35,90,48,9),(9,114,8,49,33,90),(90,33,114,9,74,49),(9,114,33,90,8,49),(99,12,67,9,97,6)])) (TN (
  TL [(90,69,88,6,74,85),(85,106,69,90,84,99),(90,37,88,6,106,49),(99,88,106,9,97,90),(49,74,33,90,56,9),(99,12,106,9,101,6),(99,12,106,9,97,6),(85,26,21,90,92,9)]) (
  TL [(99,84,98,85,97,6),(85,35,101,49,21,99),(9,114,1,90,88,49)]))) (TN (TN (
  TL [(99,21,67,49,35,85),(99,21,35,85,97,6),(9,114,8,99,1,90),(90,69,74,85,88,6),(9,114,12,49,5,90),(49,106,48,99,33,90),(90,37,82,9,74,49),(99,92,98,9,97,90)]) (
  TL [(49,74,33,90,112,9),(90,5,120,6,82,9),(90,21,120,6,26,85),(49,74,33,90,114,9),(9,114,5,90,8,49),(85,74,21,90,84,9),(49,74,33,90,16,9),(9,114,88,49,1,90)])) (
  TL [(90,35,82,9,26,99),(90,5,76,6,82,9),(85,35,81,6,21,99),(99,26,98,9,35,90),(90,35,26,99,82,9),(99,26,74,9,35,90),(99,88,114,9,97,90),(9,114,1,90,24,49)]))) (TN (TN (TN (
  TL [(85,35,67,6,69,49),(85,74,69,90,84,9),(49,74,33,90,24,9),(90,21,26,85,88,6),(85,74,84,9,69,90),(85,26,84,9,81,6),(49,74,24,9,33,90),(85,74,81,6,69,90)]) (
  TL [(99,52,114,49,97,6),(85,42,84,9,81,6),(99,84,98,85,97,90),(90,97,84,99,74,49),(99,120,98,49,97,90),(9,114,8,49,17,90),(99,76,98,9,101,6),(9,114,1,90,74,49)])) (
  TL [(85,26,21,90,76,9),(49,74,37,90,52,9),(90,21,76,6,26,85),(90,37,88,6,114,9),(9,114,33,90,8,99),(99,12,74,9,97,6),(9,114,8,99,33,90),(90,35,114,9,26,99)])) (TN (TN (
  TL [(99,44,98,9,97,6),(90,37,120,6,82,9),(99,88,98,9,97,90),(90,97,88,99,74,49),(99,28,98,9,101,6),(90,21,92,6,82,9),(9,114,17,90,24,49),(99,28,98,9,97,6)]) (
  TL [(99,12,106,9,69,6),(99,28,114,9,69,6),(99,20,66,49,69,6),(9,114,5,90,12,99),(90,101,114,9,74,85),(90,5,88,6,114,9),(90,21,114,9,26,85),(90,101,82,9,74,85)])) (
  TL [(99,12,74,9,101,6),(85,10,84,9,83,6),(85,35,83,6,69,49),(85,26,83,6,21,90),(85,74,84,9,83,6),(85,74,83,6,69,90),(99,20,66,49,97,6),(49,74,16,99,33,90)])))) (TN (TN (TN (TN (
  TL [(85,35,81,6,69,49),(85,26,81,6,21,90),(99,12,98,9,97,6),(90,5,88,6,82,9),(90,37,88,6,74,49),(85,26,21,90,84,9),(9,114,1,90,8,49),(85,10,84,9,67,6)]) (
  TL [(9,82,8,49,33,90),(49,74,16,9,33,90),(90,37,88,6,82,9),(99,84,67,49,35,85),(99,84,35,85,97,6),(99,12,97,6,67,9),(99,60,98,49,97,6),(99,28,106,9,97,6)])) (
  TL [(85,10,92,9,81,6),(99,44,106,9,97,6),(85,74,69,90,92,9),(49,106,33,90,56,9),(90,21,92,6,26,85),(99,76,106,9,97,6),(99,26,35,90,98,9),(49,74,52,9,37,90)])) (TN (TN (
  TL [(90,101,88,99,82,9),(9,114,5,90,12,49),(99,12,98,9,101,6),(90,5,92,6,82,9),(99,21,97,6,35,85),(85,58,21,90,84,49),(85,50,84,49,81,6),(49,106,33,90,48,99)]) (
  TL [(99,12,98,9,37,6),(90,35,26,99,74,49),(99,58,98,49,35,90),(49,74,37,90,48,9),(9,114,69,90,8,49),(99,12,98,9,69,6),(90,21,84,6,82,9),(99,52,98,49,69,6)])) (
  TL [(99,28,114,9,101,6),(99,12,114,9,101,6),(99,28,114,9,97,6),(99,12,114,9,97,6),(99,84,114,85,97,6),(90,69,88,6,82,9),(49,74,56,9,33,90),(99,88,74,9,97,90)]))) (TN (TN (TN (
  TL [(90,69,82,9,74,85),(49,74,97,90,48,9),(85,26,92,9,21,90),(90,21,88,6,26,85),(9,114,1,90,8,99),(90,21,88,6,82,9),(9,114,17,90,8,49),(99,21,97,6,67,49)]) (
  TL [(90,69,92,6,82,9),(9,114,67,90,8,49),(9,114,26,49,1,90),(99,26,35,90,114,9),(90,21,76,6,82,9),(49,106,35,90,48,99),(49,74,35,90,56,9),(9,114,74,49,1,90)])) (
  TL [(99,21,67,49,97,6),(99,21,35,85,67,49),(90,37,74,49,88,6),(85,35,69,49,81,6),(85,35,21,99,69,49),(85,74,81,6,21,90),(90,97,88,99,82,9),(9,114,8,99,3,90)])) (TN (TN (
  TL [(99,92,98,85,97,90),(99,52,98,49,101,6),(90,37,92,6,74,49),(99,52,98,49,97,6),(90,37,120,6,74,49),(85,58,84,49,21,90),(90,37,84,6,74,49),(90,21,84,6,26,85)]) (
  TL [(99,21,83,49,97,6),(99,21,35,85,83,49),(99,12,66,9,97,6),(9,82,8,99,33,90),(9,82,33,90,8,49),(9,82,33,90,8,99),(85,74,84,9,81,6),(49,74,48,9,37,90)])) (
  TL [(99,21,66,49,35,85),(99,12,74,9,69,6),(49,74,33,90,84,9),(90,35,74,49,26,99),(49,74,33,90,16,99),(85,26,116,9,21,90),(90,69,88,6,83,9),(90,69,83,9,74,85)]))))
noncomputable def s53_kwAt (i : Nat) : KwD := s53_kwT.get (0,0,0,0,0,0) i
noncomputable def s53_kcT : BTree (List Nat) := TN (TN (TN (TN (TN (
  TL [[0,1,2],[0,3,4,1,5,6],[7,8,2],[7,3,4,8,9,6],[10,0,3,11,12,1],[7,9,13],[10,11,14],[15,16,2]]) (
  TL [[132,133,18],[85,83,134],[135,136,137,138,12,1],[139,140,141],[7,3,4,23,9,6],[142,51,47],[70,51,68],[10,94,28]])) (TN (
  TL [[70,12,2],[67,51,2],[69,76,71],[77,64,2],[73,60,2],[70,64,74],[70,66,75],[34,5,78]]) (
  TL [[175,12,47],[176,12,68],[173,11,28],[177,11,103],[178,12,124],[173,29,30],[10,11,179],[85,27,80]]))) (TN (TN (
  TL [[50,51,47],[52,53,54],[21,8,47],[55,29,54],[56,51,47],[57,58,47],[59,44,45],[59,60,47]]) (
  TL [[154,5,155],[10,3,4,12,27,6],[10,43,14],[10,156,30],[85,44,80],[46,8,157],[72,8,158],[159,1,160]])) (
  TL [[105,43,14],[102,94,14],[106,11,103],[50,94,103],[52,43,103],[55,11,103],[107,11,14],[108,109,14]]))) (TN (TN (TN (
  TL [[0,24,25],[10,3,26,12,27,6],[10,11,28],[11,12,27,1,5,6],[10,29,30],[31,32,33],[10,34,4,11,27,5],[11,24,35]]) (
  TL [[148,51,47],[149,5,13],[10,0,4,43,76,5],[42,0,3,43,58,1],[150,43,151],[57,76,45],[42,76,78],[104,76,13]])) (TN (
  TL [[85,83,84],[88,27,89],[11,1,90],[91,9,92],[50,94,28],[42,43,28],[95,96,78],[10,44,78]]) (
  TL [[186,187,120,138,27,96],[186,138,188],[186,138,189],[190,23,2],[10,0,191,11,12,38],[192,64,65],[10,181,164],[173,64,17]]))) (TN (TN (
  TL [[72,9,71],[72,8,68],[73,60,68],[70,12,68],[70,27,71],[10,44,13],[10,44,71],[10,27,13]]) (
  TL [[99,169,2],[59,37,170,12,27,6],[85,22,4,12,27,6],[59,63,45],[10,64,17],[10,12,171],[59,62,47],[10,62,2]])) (
  TL [[113,20,4,114,115,6],[88,76,89],[88,44,89],[116,117,17],[118,119,120,12,27,6],[121,12,122],[11,12,27,1,5,123],[121,12,18]])))) (TN (TN (TN (TN (
  TL [[7,8,17],[7,8,18],[11,5,19],[7,20,4,8,9,6],[3,6,13],[21,9,13],[7,22,4,8,9,6],[7,23,17]]) (
  TL [[106,94,103],[59,51,47],[143,51,68],[73,12,68],[48,138,28],[144,138,103],[145,98,13],[146,147,47]])) (TN (
  TL [[10,34,79,11,12,38],[10,27,78],[10,44,80],[10,12,81],[10,82,80],[10,83,84],[85,86,26,83,27,87],[10,12,2]]) (
  TL [[85,64,17],[138,12,27,1,96,6],[85,132,20,83,64,180],[10,0,4,181,27,182],[83,12,27,133,87,6],[138,1,90],[138,183,35],[184,27,185]]))) (TN (TN (
  TL [[59,37,61,62,63,6],[59,12,47],[59,27,45],[59,64,65],[59,66,47],[67,51,68],[69,58,68],[70,44,71]]) (
  TL [[10,0,4,161,162,5],[159,1,163],[116,117,2],[42,11,164],[7,93,165],[7,23,2],[136,1,166],[168,43,14]])) (
  TL [[70,110,4,12,27,6],[20,6,13],[111,51,18],[112,58,18],[85,12,18],[85,44,13],[85,27,13],[7,20,4,23,9,6]]))) (TN (TN (TN (
  TL [[10,36,37,11,12,38],[39,40,41],[42,43,41],[10,44,45],[46,9,45],[46,8,47],[48,49,41],[10,11,41]]) (
  TL [[113,4,20,115,114,92],[42,58,2],[42,152,153],[42,43,14],[42,76,13],[42,53,30],[10,3,4,58,76,6],[10,0,4,11,27,5]])) (TN (
  TL [[10,97,28],[91,98,92],[48,49,28],[99,100,14],[10,34,99,97,82,5],[85,86,101,83,27,87],[102,94,103],[104,43,103]]) (
  TL [[11,12,27,1,5,193],[108,11,194]]))) (TN (TN (
  TL [[10,12,68],[10,27,71],[10,64,74],[10,66,75],[50,51,68],[42,58,68],[48,60,68],[72,8,2]]) (
  TL [[10,11,164],[10,3,4,12,27,123],[10,34,99,11,27,5],[10,51,2],[85,132,4,83,27,87],[10,109,172],[173,0,20,11,64,24],[10,174,30]])) (
  TL [[118,12,124],[10,0,125,11,27,5],[0,5,13],[126,127,90],[128,8,2],[129,130,2],[33,31,32],[0,130,131]]))))
noncomputable def s53_kcAt (i : Nat) : List Nat := s53_kcT.get [] i
def s53_permAt : Nat → List Nat
  | 0 => []
  | _ => []
noncomputable def s53_t : FTabs := ⟨130, s53_cutAt, [(6,64),(9,512),(49,0x2000000000000),(90,mk128 67108864 0),(85,mk128 2097152 0),(99,mk128 0x800000000 0)], 195, s53_kwAt, 218, s53_kcAt, 1, s53_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_W : FTabsP false s53_R s53_T s53_t :=
  ⟨cutsGoodF s53_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s53_T (s53_kwAt j)) 195 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s53_kcAt j).all (fun e => Nat.blt e 195)) 218 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s53_T (s53_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s53_st6 (_ : Nat) : List Nat := []
theorem s53_I6 : LevelNF false s53_T 6 0 s53_st6 := by intro j hj; omega
noncomputable def s53_stT7 : BTree (Nat × Nat) := 
  TL [(0x302e002001027,0x25005004),(0x400302e002001,24623),(0x4003002030017,24623),(0x4003002031001,0x6005032),(0x4003002031001,0x6005033),(0x3002031001034,84078596)]
noncomputable def s53_st7 (i : Nat) : List Nat := getW swAt (s53_stT7.get (0,0) i)
noncomputable def s53_hT7 : BTree (List Nat) := 
  TL [[83894276,4288795],[0x8003044,0x104a64c0417085],[0x1700e003002,0xfaa71c03ea8c6,0xfae64003eb88d],[0x5067062001],[0x5067062001],[180229,0x104a43003e910b]]
noncomputable def s53_h7 (i : Nat) : List Nat := s53_hT7.get [] i
noncomputable def s53_chk7 (j : Nat) : Bool := stOKF false s53_T s53_t 6 0 s53_st6 (s53_st7 j) (s53_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C7 : sp s53_chk7 6 0 := span_ok (by decide +kernel)
theorem s53_I7 : LevelNF false s53_T 7 6 s53_st7 := levelStepF s53_B s53_W s53_I6 s53_C7
noncomputable def s53_stT8 : BTree (Nat × Nat) := TN (TN (TN (TN (
  TL [(0x5004003002001,0x25006035),(0x2f003036002001,0x25006005),(0x4003037002001,0x25006005),(0x400300a002001,0x2500602f),(0x300a037002001,0x25006004),(0x4003038002001,0x600502f),(0x3038037002001,0x6005004),(0x39003002031001,0x600502f004)]) (
  TL [(0x32004003002001,0x25006005),(0x5a004003002001,0x25006005),(0x400300200105b,151557),(0x4010003002001,0x2505c005),(0x5d004003002001,0x25006005),(0x33004003002001,0x25006005),(0x4003002001017,0x2500602f),(0x2f004003002001,0x2502c022)])) (
  TL [(0x4003002001027,0x25005045),(0x4046003002001,151557),(0x4003002001027,0x25005047),(0x4003002001027,0x25048005),(0x2a004049002001,0x25006005),(0x4a004003002001,0x25006005),(0x4b004003002001,0x600502f),(0x400304c002001,0x25006005)])) (TN (
  TL [(0x3f004003002001,0x2500602f),(0x2031001027012,0x25005004003),(0x3002001027012,0x2502f004),(0x2031001030012,0x6005004003),(0x3002001030012,0x602f004),(0x400302e002001,0x25006005),(0x3002031001012,0x602f004),(0x4003002040001,0x25006005)]) (
  TL [(0x4051003002001,0x6052005),(0x5004003002001,0x25006053),(0x4054003002001,0x6052005),(0x5004003002001,0x6053052),(0x2a055003002001,0x25006005),(0x4003002056001,0x25006057),(0x3002031001058,0x25006005004),(0x4003002031001,0x2500600504f)]))) (TN (TN (TN (
  TL [(0x403a003002001,0x600502f),(0x2f00400303b001,0x25006005),(0x5004003002001,0x2500603c),(0x3d004003002001,0x25006005),(0xf004003002001,0x2500602f),(0x3d004003002001,0x2500600f),(0x3e004003002001,0x600502f),(0x3d004003002001,0x600503e)]) (
  TL [(0x4003002001034,0x2500502f),(0x400300205e001,0x25006005),(0x2f05f004002001,0x25006005)])) (
  TL [(0x4003002001030,0x6005045),(0x4003002001030,0x604d005),(0x4003002030017,0x25006005),(0x4003002001030,0x602202f),(0x4003002001030,0x2c00502f),(0x4f00400204e001,0x25006005),(0x800400204e001,0x25006005),(0x50004003002001,0x600502f)])) (TN (
  TL [(0x41003002031001,0x25006005),(0x4003002031001,0x6042005),(0x4003002040001,0x6042005),(0x43004003002001,0x2500502f),(0x2031001030027,83902467),(0x3002001030027,84078596),(0x4003044002001,151557),(0x3002031001027,84078596)]) (
  TL [(0x4003002031001,0x6005045),(0x4003002031001,0x600502f02a),(0x4003031059001,0x25006005),(0x4003002031001,0x604d005),(0x4003002031001,0x25006005008),(0x3002031001017,0x25006005004),(0x3002031001034,0x25005004),(0x4003002031001,0x2c00502f)])))
noncomputable def s53_st8 (i : Nat) : List Nat := getW swAt (s53_stT8.get (0,0) i)
noncomputable def s53_hT8 : BTree (List Nat) := TN (TN (TN (TN (
  TL [[0x100800300200100c,0xe00500400d,0xfb021403ee083,0xfa223003e8886],[0x100201301401200c,1],[0x100101200201700f,0x5004013014016],[0x101200201700100f,0x1008013003014016,5],[0x100101200201700f,0x5013014016],[0x101600a014017012,0x2001008003013],[0x1016013017014012,0x18002001],[0x1f01e001,0xfa244003e890a,0xfb047003e891b]]) (
  TL [[0x103003100100200f,83902567,0xfe021403f8082,0xea6823003f8086,4118931],[0x107b06600100200f,0x5004030031,0xfe021403f8082,4118931],[0x5801c010005,0x4f1070c03ee943,0x4faa32003ee004,0xfdc54803ee009],[0x107b001066058030,32773],[0x100207b066001056,0x6800400f],[0x107d002067001056,0x6200400f,0xea6a23003eb889],[0x100c011064002017,106504,0xea6643003ec0c7,0x105c24403eb88f,4110739],[0x1f00208001700c,0xfb023003eb889]])) (
  TL [[0x1004002057020056,0x1c008005,0x4f0c81003ee9c4,0xfc424403eb88f,4161561],[0x5905801f01d01c,0xfba53c03ee004,0xfb804013c41cf],[0x105700401c01d056,0x2005a002008,0x4f1081003ee9c4,0x4f1242803ee8ca,4161561],[0x100500400201705b,0x1100805c01c,0xfb032c13bea03,0xfa424013c490b,0xfba64803ec091,4106644],[0x600102005d,0xfa626003e9887,4106394],[0x103100100201700f,20484,0xfaa638040c88c],[0x100800300a002017,53,0xfae22803ea889,0xfae63c03ea98e],[0x1008003001002018,0x6004700500405f,0xfb221403ec884,4114839]])) (TN (
  TL [[0x103000303b002017,192520,0x103223003eb88a,0x4ec285003eb98f],[0,0xea6280803e9102,0xfae46003e9107,4288803],[0x101a03d008002017,73745,0x105c25403eb894,4110743],[8252,0xfae46003e8a02],[0x100800a003002017,73745,0xfac72403eb0c8,0xfae65c03eb894],[0x1043003001002044,0x45004008,0xfa22183a98885,0xfa20680412997,61444378],[0x4601100300800a,0xea6480403f6801,0xfac21c040c9c4,0xfda738041708c,0x104a66803ed1cf],[0x1001006048002007,0x101802600500400f,299079,4098504]]) (
  TL [[0x107507607700100c,5],[0x104400705b00100c,0x5004003008026,4122628],[0x107507600107700c,5],[0x100102605b04400c,20494,4122629],[0x7001044,0xfaa21403ee882,0xfa626003e98c9,4106394],[0x102600c049043044,24,0xfa221803ec884,4112791],[0x8048044006,0x105c48803ec912],[0x6705504400f,61448480]]))) (TN (TN (TN (
  TL [[0x100300b012017002,0x2000800a,0xfa222803e8888],[0x101601301401700c,8193],[0x102600100201700c,0x1003005004027008,40,0xffe23003e888a],[0x100101200201700f,0x30005004031,0xfae638040c88c],[0x100301200201700f,0x2f030008031032,0xfae63c040c88c],[0x103001200201700f,200754,0xfae638040c88c],[0x103700a035017012,0x36008003002034,0xfae22803ec089,0xfae63c03f818e],[0x1002034037017012,0x39038036035,0x103222803eb889,0xfe063c03eb98e,4145371]]) (
  TL [[0x1014030020010017,33669125,0xff261003e9084,0xfb421803f4085,0x4fc642c13f110a,0xfae23c13ca10c,61452433],[0x100107a082002016,0xc00500400f,0xfa220403e8880,0xfae21403eb884,0xfa672403e8886,0xfae65803eb9d2],[0x3001700200f00c,4112524]])) (
  TL [[0x6200b020002056,0xfa623c03e98c1,4161753],[0x100e04f00300b002,40992,0xfb270c03e88c1,0xfa224003ec88a],[0x100800304f064002,14,0xfaa72003ea8c7,0xfde24403ec88f,61446426],[0x104f00e003002017,8,0xfaa70803ea8c1,0xfae23c3a9990b,4110739],[0xc020002010017,0x4f2843003ea8c1,4110479],[0x5001068067066,0xfa220c03f8882,0xfaa21403f8884,4106643],[0x100c002067066052,83890282],[0x101600a003014001,0x500804406f,0xfa221003e8883,0xfb021803ee085,0xfb065003e9993]])) (TN (
  TL [[0x1002049048026007,0x4701800e,4186568],[0x1002006001026007,0x500a04900e048,4098504],[0x1002049048026007,0x4701800e,4098504],[0x104e04d010011017,0x1a00201f,0xfb023003eb88a,0xfb074c03eb98f,0xfae25813bea13,0xfb025c03ec196,4112536],[0x101d01f002007005,32,0xfa474c03e90cc,4110549],[0x101101f008002017,73742,0xfaa72403ea8c8,0xfae65c03eb894],[0x5105002001d01c,0xfaa53003eb004,0xfaa03413be9cc,20697551],[0x101101f049005008,118816,0xfaa21c03ec1c4,0x105c23003e908b,0xfaa73c03fe1ce,4112793]]) (
  TL [[0x6207500b020001,0xfec20c03e9880,0xfc421803e8884,0xea6836403e99c9],[0xb055001,0xfaa82c03eaa0a,0xfa686c03ec111,61448478],[0x104901d048003001,0x7a00e044018008,0xfda21003e8881,0xfaa73803e8886],[0x104404900300b001,0x500a02004800e,0xfb221003e8880,0xfaa72403e8885,4102551],[0x67055044,0xfae42c03fda09,0xea6a48003f3111],[0x49007044,0xfa241c03e8901,0xfde43803ea908,0x105c48803eb912],[0x101c00501001d007,180226,0x104a32c03e9001,0xfae34013df90c,61452443],[0x101a00c010020005,29,0xfa621003ea880,0xea6c2180412885,0xfb002c03ea9c9,0xfb065c03e9996]])))
noncomputable def s53_h8 (i : Nat) : List Nat := s53_hT8.get [] i
noncomputable def s53_chk8 (j : Nat) : Bool := stOKF false s53_T s53_t 7 6 s53_st7 (s53_st8 j) (s53_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C8_0 : sp s53_chk8 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C8_1 : sp s53_chk8 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C8_2 : sp s53_chk8 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C8_3 : sp s53_chk8 8 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C8_4 : sp s53_chk8 8 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C8_5 : sp s53_chk8 8 40 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C8_6 : sp s53_chk8 8 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C8_7 : sp s53_chk8 8 56 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C8_8 : sp s53_chk8 8 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C8_9 : sp s53_chk8 3 72 := span_ok (by decide +kernel)
theorem s53_C8 : sp s53_chk8 75 0 := (range_split s53_C8_0 (range_split s53_C8_1 (range_split s53_C8_2 (range_split s53_C8_3 (range_split s53_C8_4 (range_split s53_C8_5 (range_split s53_C8_6 (range_split s53_C8_7 (range_split s53_C8_8 s53_C8_9)))))))))
theorem s53_I8 : LevelNF false s53_T 8 75 s53_st8 := levelStepF s53_B s53_W s53_I7 s53_C8
noncomputable def s53_stT9 : BTree (Nat × Nat) := TN (TN (TN (TN (
  TL [(0x4003002001060,0x25006005),(0x4003002001018,0x2500600502f),(0x5004061002001,151558),(0x5003036002001,151558),(0x400300a002001,0x25006005),(0x400300a002001,151558),(0x4003062002001,151557),(0x4003038002001,0x25006005)]) (
  TL [(0x4003002001073,0x25006005),(0x50004003002001,0x25006005),(0x74004003002001,0x2500600502f),(0x4003002056001,0x25006005),(0x3002031020001,0x25006005004),(0x4003002020001,0x25006022),(0x4003002020001,0x2502c005),(0x4003002020001,0x2500600502f)])) (TN (
  TL [(0x4003002031001,0x2500601e005),(0x5041003002001,151558),(0x5004003002001,151656),(0x5004003002001,0x25006042),(0x5004003002001,24642),(0x43004003002001,151557),(0x3002001030027,0x25005004),(0x300204e001027,0x25005004)]) (
  TL [(0x10003069002001,0x25006005004),(0x8004003002001,0x25006005),(0x5004003002001,151673),(0x4010003002001,0x2500600502f),(0x4003002001017,0x25006005),(0x5004003002001,0x2502c022),(0x2f004003002001,0x25006022),(0x4003002001034,151557)]))) (TN (TN (
  TL [(0xe004003002001,151558),(0x5004003002001,151653),(0x400300200101b,0x2500600502f),(0xf004003002001,0x25006005),(0xf004003002001,151558),(0x66004003002001,151557),(0x3e004003002001,0x25006005),(0x3e004003002001,24581)]) (
  TL [(0x4003002031001,0x25006057005),(0x4003002031001,0x2500600502a),(0x4003002031001,0x2500606b005),(0x10003002031001,0x25006005004),(0x4003002031001,0x25006022005),(0x4003002031001,0x2502c005),(0x4003002031001,0x600502f),(0x77004003002001,151558)])) (TN (
  TL [(0x3002020001030,0x25006005004),(0x3002031001030,0x6005004),(0x4003002001030,0x2500600502a),(0x4003002001030,0x2500606b005),(0x4003002001030,0x25006022005),(0x4003002001030,0x2502c005),(0x4003002001030,0x600502f),(0x500400306c002,151558)]) (
  TL [(0x4080003002001,0x2500600502f),(0x2f004003002001,0x25006048005),(0x5004003002001,0x25006048)])))) (TN (TN (TN (
  TL [(0x4003038002001,24581),(0x4003019002001,0x2500600502f),(0x39003002031001,0x25006005004),(0x4063003002001,151557),(0x403a003002001,0x25006005),(0x4039003002001,0x2500600502f),(0x500400303b001,151558),(0x5004064002001,151558)]) (
  TL [(0x4003002001015,0x25006005),(0x5004075002001,151558),(0x4051003002001,0x2500600c005),(0x5004003002001,151670),(0x5004003002001,0x25006052),(0x5004003002001,24658),(0x55004003002001,0x25006005),(0x3002031056001,0x25006005004)])) (TN (
  TL [(0x3002020001027,0x25005004),(0x3002031001027,0x25005004),(0x4003002001027,0x2500502a),(0x3069002001027,0x25005004),(0x4003002001027,0x2500502f),(0x4049003002001,0x25006005),(0x4b004003002001,0x25006005),(0x4003002001030,0x2500606a005)]) (
  TL [(0x2f004003002001,0x2502c005),(0x7a004003002001,0x25006005),(0x5004003002001,151675),(0x5004003002001,0x2500607c),(0x5004003002001,512006),(0x4003002056001,0x2500600502f),(0x2f004003002001,0x2500607e005),(0x5004003002001,0x2500607f)]))) (TN (TN (
  TL [(0x1c004003002001,0x2500600502f),(0x3f004003002001,0x25006005),(0x3002001027012,0x25005004),(0x3002001030012,0x25006005004),(0x3002020001012,0x25006004),(0x3002031001012,0x25006005004),(0x4003002001012,0x2500602f),(0x4003002067001,0x25006005)]) (
  TL [(0x5004003002001,151672),(0x4f004003002001,0x25006005),(0x45004003002001,0x25006005),(0x2a004003002001,0x2500600502f),(0x4003002059001,0x25006005),(0x5004003002001,0x2500604d),(0x47004003002001,0x25006005),(0x5004003002001,151644)])) (
  TL [(0x506d003002001,151558),(0x6e004003002001,151558),(0x5004003002001,151663),(0x2a00400204e001,0x25006005),(0x1000300204e001,0x25006005004),(0x4070003002001,24581),(0x5004003002001,151665),(0x4003002072001,0x2500600502f)])))
noncomputable def s53_st9 (i : Nat) : List Nat := getW swAt (s53_stT9.get (0,0) i)
noncomputable def s53_hT9 : BTree (List Nat) := TN (TN (TN (TN (
  TL [[0x100a009008007006,3,0x4e2270803e8942,0x4e2670c03e9943,0x4e2e31003e8804,0xfac028138c184,0xfa203c138c88b,0xfa254c03e9952,0x4e3465c03ea956,20492442],[0x100c00b00200a008,0x100500101000300f,17,0xfb070c03e89c2,0x4e2e41003e8804,0xfa201c3a98a04,0xfa222c138b107,0xfb023403ee08c,0xfa204403e888e,0xfa265803e8894,0xfb066c03e999a,4112796],[0xb005002001],[0x15005002001,61444179],[0x101800f005002001,102408,0xea683683a998d1],[0x19005002001,61450318],[0x1a004002001],[0x1b003005002001,0xea6633c03e880f,61452442]]) (
  TL [[0x8003005002001,0x4e2e31003eb844,0xfb201803ed144,0x4ece32813898c6,4192282],[0x104406f005007001,3,0x4e2620c03e8843,0x4e3221403ee004,0xfb054c1388886,0x4e2e35803e8816,61538458],[0x106f002016014013,0x100300100b01200f,0x18010008,0xfa621003ff883,0xfb02180418085,0xfa66580429087,0x4e2e46803ec197,61538589],[0x104904801601400f,0x1001031013002061,4,0xfae500138b880,0xfae50803e8841,0x4ed421003eb803,0x4f1e21813c1885,0x4f6672003e8948,0x4ec072403eb949,0xfae54803eb80e,0x4e4c65c1393196],[0x100f007061005001,0x3044042040,0xfa220403e8880,0xfb021803ec885,0xfa672c03e8887,0xfb067803ea9d1,4098210],[0x1047003011042018,34013210,0xfaa10403ea840,0xfb201813b2084,0xfae13013da1c8,0xfb004413930cc,0x4f6a65c03ea952],[0x101a04201d030005,0x10002071,0x4ec821013c9080,0xfb201813c1885,0x4efa72403ea949,0x4f6a65813930cc],[0x100303100100800f,0x100c00b01a040012,0x503000a010061,0xfa272403e8887,0xfa225003ec1ca,0xfb066803e8996,34979]])) (TN (
  TL [[0x1001049048026007,0x100804701800e002,307231,0xfa223003fe1c9,0xfa22483aa410c,0xea944883aa491b],[0x4c01a011003002,0x4eea51813ba046,0x4eec1383aa484a],[0x1f004003002,0x4ee251813b9046],[0x101a026011003002,0x500c04b001,0xfa202803e8947,0xea942303aa408a,0x4eee24413bb98f],[0x1a011003002,0x4ee251813b9046,0x4ef05243aa5849,20690957],[0x1f01a002,0x4ef851813bd846,0x4efa520138d048,0x4e3412813bf049,0x4efa13413be80c,0x4efe14813be84e,0xea9815013be853],[0x104f02000801f002,5,0x4e3232003e9008,0x4ec672403e9149,0x4ec632c03e904b,0xfb215003e9152,0xea9c26c3aa6895],[0x105205102001d01c,0x101f00801a011002,5,0xea9e80413bd181,0xfaa51013bd183,0xfac02c13bd9c4,0x4f0083c13901cf,20697558]]) (
  TL [[0x100207b001066056,0x103001100300f008,16,0xeae884c3abaa10],[0x1067068066055002,0x806a07b001,0xfaa0243aaf887,0xfaa028138f089,0xfaa0583ab684c,0xfb606013a40d6,0xfb60683abb0d8],[0x1c010005002],[0x100a01700200f00c,0x100800b013012003,69648,0xfb663c03ec08e],[0x100100301a011002,409608,0x4e2e30403eb001,0x4fae70803eb002,0x4e2e31803f7006,0xeab6330138b0c7,0x4ec823c03eb00d,0xfdc0543ab7051,61585626],[0x107f00c07e01a002,0x8001001c,0x4efc22813da889,0x4efe63403ec00c,0xeaf036013ec0d7,0x4f2436813ec8d9],[0x101a02601100300c,0x8002017065,0xfb610c03ec040,0xeab82183abb884,0xfb052003f7947,0x4e4c22403ec009,0xfb653413de88c,0xeaf065013da18e],[0x1000501c002,0x4fbc50813ef041,0x4fc051013ef844,0x4fc232413ef045,0x4f0613413c98ca,0x4ec45403ab784e,61589588]]))) (TN (TN (
  TL [[0x2301a011003002,0x4e645181398846,0x4e68138139984a],[0x1c010005002],[0x100b01300201700c,0x102900a010008003,0x2c02b02a,0xfb67083a9d201,0xea768101398202,0xffe25003eb891,4161941],[0x102f03002e00f002,0x1008031005004001,51,0x4e8c22403f5807,0x4e8e22803ed149,0x103203013a098a,0x4e9063803ed14e,0x4e9463c13a488f,0xea7836003ed811,0x4e9876413a58d9,61466842],[208898,0x4e9c51813a6846,0x4e8252013a3848,0x4e9e52413a1049,0x4e9213013a104a,0x4e9203413a514c,0x4e9614813a484e,0xea7c14c13a6152,20596820],[0x1f01a004002,0x4e7e518139f046],[0x103502d036034002,12289,0xfa602403e9947,0xfb21281389889,0x4ea0230040c94a,0x4ea263803e994e,0x4ea224403f814f,0xea7835803f8016,0x4e8a26c3a9f89a],[2,0x4ea651813a9046,0x4ea852013a8048,0x4e8252413a0049,0x4eaa52813a084a,0x4e8a03413a880c,0xea8014813a280e,0x4e8a14c13a2952,0x4e8a05013a8953]]) (
  TL [[0x1026007001048044,0x101800a00e00c049,126984,0xeace21403e8880,0xeacc42c03e8887,0xfb067003ec09a,20834592],[0x101d00700200b001,0x5008048055044,0xfec20c03e9880,0xfc421803f4884,0xfa672803e9887,0xfa602c3ab2a0a,0x4f7882c138990b,0xfa634403eb8cc,0xead037813df111,0xead248003e9820,61558946],[0x106300700b048001,0x101c00e00300c049,83918877,0xfda21003e8880,0xfa221c03f4085,0xfa203003ea9ca,0xead6448139310c,61563170],[0x1044066069001007,0x103001100300f002,0xa00800507b067,0x4e2682803fd9c9,0xeada65403ec00c,4112546],[0x1002065049007048,0x104701800e001026,20488,0xeadc21403ea880,0xfde72403f7887,0xfb002c03ea9ca,0xfa2230139310b,0xfb0244138990c,0xfb067003e8892,0x4e2248813de920],[0x1a01001d007005,0x4e3420003e9840,0xeade2140412844,0xfa652413c8886,0xfb0028138d1c9,0xfb055813930ca,61571226],[0x104801301f01000b,0x14003001,0x4e2c20003e8840,0xfa21040434140,0xffe10c3a9c142,0xfa2110040c943,0x10f051013b6084,0xea8e21403f6845,0xfa25203aa8086,0xfb002413e01c8,0xfa2028138b1c9,0x4f7a62c03e880b,0xfa203c03ec00e,0xead454803e8810,0xfb005803e8953,0xfb005c13e0996,0xeae066013de997],[0xb003002001]])) (TN (
  TL [[0x100300f001002042,0x1008006040005011,397321,0x4e2e40403e8801,0xfa20083aac201,0xfb271003e89c3,0xfb223003e8888,0xfa274003ec88d,0xfa205003e99d1,0xfa226413c7914,0xfb267c03ec99e,4098210],[0x100101f009006007,45058,0xfa200803e8801,0xfa651003e8943,0xfa201413c69c4,0xfa211c13b60c5,0xea8812c03e8848,0xfa25383aa688c,0xfa653c13889ce,0x4f1e34003e8810,0xfa655803e8814,0xfde56403e8957,20744602],[0x102005500100b002,0x9008006,0xfa600803e9801,0xfa22103aaaa02,0x4e2e41003e9804,0xfa631413a8a04,0xfa625003e9811,0xfa608003f801e,0xfe02883aac920],[0x100300c00100b04f,0x102000200601c00e,0x9008063,0xfe070c03e8801,0x4e2e41403e8805,0xfb803003ee08b,0xfa225003e8812,61526306],[0x101800606504f002,0x900800e026,0xfaa70803ea8c1,0x4e2e41403e8885,0xfb22443aad90c,0xfde25003e8892,0x4e224883aae120],[0x1005009020010002,26,0x4e3430403e9801,0x4f2431003e9844,0x4f2642c03f8144,0x4f2224403ec84f,61532314],[0x101201f01701000b,33878019,0x4e2c30403e8801,0x4f1670803e8942,0xeaae70c03f8143,0xfa201403e8804,0xfa212803e8847,0xea8a22c03ee00b,0xfa25343aa708c,0xfa203c042914e,0xfa204013c788f,0xfa254c03f8152,0xfe055813c7993,0xeaba6603aae197],[0x1c00b002001]]) (
  TL [[0x100201201700f00c,0x3001000800b013,0xfb603c03ec08e,61594127],[0x100300a05b02600c,0x805c00b,0xfb621003e9883,0xfb021803f8005,0xfb002803f8087,0xfb023803e888c],[0x100201705b02600c,0x100500a001080065,3,0xfb610c03e9840,0x4e7421003ee804,0xfa651c3aaa085,0xfb002403e9948,0x4e8c22803e980a,0xfa653413e088c,0x4f9263c13e418d,20703636]])))) (TN (TN (TN (
  TL [[83894273,0x4e425343a9b84d],[0x100f017013014012,0x101a00800c00b016,0x1800200101b,0xea664443a99110,0xea6c4503a9a112],[0x101e00200b001007,0x1f00801d,0x4e2642803e888a,0x4e2244003eb8cc,0x4e2647403ec0db,61456546],[0x101d01c01a004002,32799],[0x100102000600b002,3,0x4e2622003e8808,0x4e2623003e880a,0x4e2e34c03e8813,61458586],[0x100102001700b012,0x201a00800c00f,0xfae22c03e8889,0x4e2e4583a9c08e,0xea724641391917],[0x21005002001,61460563],[139266,0x4e565181395046,0x4e5a5201396048,0x4e5e5241397049,0x4e60030139704a,0x4e60138139800d,0x4e6014c1398012,20545620]]) (
  TL [[0x101a072005003001,471048,0x4e8270c03ed143,0x4e2231803ee006,0xfb803013968c9],[0x1a00b005003001,0x4f3650813cd042],[0x107500200107200c,0x1f00800500b,61540642],[0x501f004003001,0x4f6e50813db042],[0x100200500c003001,106612,0xfa211003ee942,0x4e222181388884,0xeac22543ab1193],[0x1a005003001,0x4e825081396842,0x4f705101388844,0xeac85403ab1850],[0x100106f078007044,0x500300a002079,0xfb200c03e9840,0xfb40101396883,0xfaa028138c885,0xeaca63403e994d,0xfaa53c13de18e,0x4e3465003ea953,0x4e2e35803ea816,20492442],[0x1008001014016007,0x107a049048044005,397331,0xfa220403e8880,0xfb221403eb981,0xfa221c03ec086,0xfa672c03e89ca,0xfae34403e89d0,0xeacc84803ec1d1,0xfb067c03ec19e,4098210]])) (TN (
  TL [[0x104200501d01101a,262227,0xfaa11c13bf1c4,0xfaa12013b1087,0xfb203013b208b,0x4f0473803ea94e,0x4ec473c03ea94f,0x4f0634403eb851,0xfaa55803ec015],[0x100501d00801f007,0x20011002049,0xfa401c138d1c4,0xfa4020138c887,0xea9a2303aa104b,0x4f0873803e914e,0x4e3273c03ec14f,0x4f0634003ec010,0xfc455803ec014,61505691],[0x105501d01c054002,0x8011005020,0x4ef460803ea942,0x4ef461003ea944,0x4f0a42813bd0ca,0xfaa03c13bd08d,0xfaa040139008f,0xfaa06403f1011,0xfba06813b10d9,0xfe006c3aa88da],[0x105601d01f00801c,0x59011005002,0x4efa7103aa9202,0xeaa674c03ee00b],[0x101f01101701a008,0x5002012020,0xfb011c3aa61c3,0x4ec622803ee00a,0xea9c2303aa188b,0xfb053803fe14d,0x4f0623c03ec00f,0xfe05483aa8091,0x4f0664c03ee153,0xeaa865803ec156],[0x100105d02000600b,3,0xfac01003e8840,0xfa202013b1885,0xfa20281388888,0xfa65483aaa9ce,0xfa204c13a89d2,0xfaa558138b8d3,20732058],[0x103502d036034002,12289,0xfa602403e9947,0xfb21281389889,0x4f1a230040c94a,0x4ea263803e994e,0xfe005803f814f,0xeaae2683aab0d6],[0x100c02604b00204f,0x1f05e00600a00e,0xfa270803e8801,0xfb822c03f81c3,0xfa225003e8812,4161948]]) (
  TL [[0x101403002001000c,83980290,0x4f2420c03ec040,0xeaf221413b0884,0x4e4c2243aae886,0x4efa6483ab808c,61587859],[0x107500102000b002,3,0x4fc822403e9809,0x4e4c73c03eb84a,0x4e4c35803ed816],[0x1c010005002],[0x107f07e01f01a004,16785537,0x4eac60803ea840,0x4fcc21003ed004,0xfaa02813a3088,0xfaa53413a308a,0xfaa53c13e298d,0x4fd064013f398f,0x4fb266413ec994],[0x1a01c010003005,0x4eae508139e842],[0x100b01203003100f,0x1401301000800c,0xfb021803eb984,0xfa272403e8887,0xfa225003ec1ca,0xfb066803e8996,4112795],[0x100100301401300c,0x800a00b,0xfda21003e8883,0xfb021803e8885,4098183],[0x100201602000c00b,1,0xfae50803e8840,0x4ed220c03ed843,0x4e2e21003e8844,0x4f1e21813c1885,0xfa202803e8809,0x4e4c7343abd08a,0x4f9264c13da192]]))) (TN (TN (
  TL [[0x102f00f02d017012,0x100800203400b03a,0x3503601a,0xfae22c03ec08a,0xfae644040c88e,0xea7a46c3a9e11a,61471005],[0x100800500102f002,59,0xfb402403f5807,0xfb402813a3089,0xfb452c13ad88a,0xfb6038040c80c,0xfb603c13ae18e,0xfb654013ae98f,0x4ebc75003ed811,0xfb455c13afa14,0x4ec036003ed818,0xea8236803ed81a],[0x101c00501101a002,249864,0x4ec430803eb002,0x4ec470c03eb003,0x4ec631803ee006,0x4ec825003eb012,0xfb80603aa1055,61479131],[0x100800600f03c002,0x101100303f03e009,48,0xfb870c03e8802,0xfac72803eb0c9,0xfb225c03ee00c,0xfb866c3aa2099,0xea8a48803ee022],[0x104103101a03000f,0x104003e002042,0xfb451003eb143,0xfac02013ad9c4,0xfb203013b208b,0x4ed273803eb14e,0x4ed434403eb94f,0xfae55803ec815,20652441],[0x100100200f03c007,0x101100303f005008,0x41046030,0x4e2e40403e8801,0xea8c80403f6981,0xfc470c03e8802,0xfda01c040c9c4,0xfac22013b6107,0xea882383aa108d,0xfb474403f69d0,0x4ed444803ec892,0xfda66c03ec897,0xfda088041299f,61487394],[0x101201703c03000f,0x100a04603100201a,8,0xfb650803f6941,0xea8270c03ed943,0xea8622c03ee047,0xfda5343aa288c,0x4ed423c041814e,0xea8e24403f694f,0xfb654c03ed952,0xfb655813b4993,20646295],[0x1018047011003002,0x4a00800500101a,0xfa203013b89c8,0x4ee43343aa40cc,4098065]]) (
  TL [[0xb005002001],[0x103107c03005500f,0x100400200106607b,32773,0x4f8820803ea840,0x4eb4210138b883,0xfe001813b1085,0x4e8c2243aaf087,0xfaa5343ab404c,0xfaa54803ea94e,0x4efe65013a4193,0x4f8a3643ab88d8],[0x100107502005600b,3,0x4f8e20803e9840,0x4e2e20c03e9843,0xeaa221403ed844,0xfa60243aac886,0xfb61281389889,0xfb654c3ab488c,0xeae235803ed816],[0x101700100202000b,0x102600c013016012,0x1000800300f,0xfb820c03f8082,0xfb621403e9884,0xfe021c03f8086,0xfae22c03ec08a,0x4e4c8443ab508e,0x4f9085803e9996,0xfb606803ed997,0x4f928683ab891a],[0x101801a003011001,0x1d00800507a002,0x4e2e20003e8840,0xfae00c138f081,0xfa211813ac084,0x4f9872403ea809,0x4e4c33003e880c,0xfae1603ab58d1],[0x101601100c00300b,0x502000101a002,0xfb250803e8840,0xfa211013b4883,0xeab4218138b884,0x4e4c22803e880a,0x4f9c64c3ab608c],[0x100205601c00b001,3,0xfba00c13e3882,0xfb6110139d083,0xfb654c3aa9885,0xfb605813e81d3,61575382],[0xb005001,0x4fa450813e8842,0x4fa850c13e9843,0xeae813c3ab9884,20885839]])) (
  TL [[0x1c00b001,0x4f2e50813cb042,0x4f3250c13cc043,0x4e2c03c13c0084],[0x101a01100b003001,28,0x4f3650813cd042],[0xb005001,0x4f38508139d042,0x4f3c50c13ce843,0x4f3e03c138e084],[0x205201c00b001,0xfae00c13d0082,0xfe201013d0883,0xfaa54c13bd085,0xeabc35803ea816],[0x100f002001066052,0x106900c030011003,0xb005051068067,0x4e2c82c138f20a,0xeabe85413cfa0d],[20481,0x4f4a5081388842,0x4ea650c13d3043,0x4f5051013d3844,0x4f5413c13d4885,0x4f5814013d594f,0x4f5a04813d6950],[0x1c010005002],[0x101200100201700c,0x100a01000800300b,0x6e06d00506c,0x4e2e82c03ed9c9,0xfb025003eb891]])))
noncomputable def s53_h9 (i : Nat) : List Nat := s53_hT9.get [] i
noncomputable def s53_chk9 (j : Nat) : Bool := stOKF false s53_T s53_t 8 75 s53_st8 (s53_st9 j) (s53_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C9_0 : sp s53_chk9 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C9_1 : sp s53_chk9 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C9_2 : sp s53_chk9 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C9_3 : sp s53_chk9 8 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C9_4 : sp s53_chk9 8 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C9_5 : sp s53_chk9 8 40 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C9_6 : sp s53_chk9 8 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C9_7 : sp s53_chk9 8 56 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C9_8 : sp s53_chk9 8 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C9_9 : sp s53_chk9 8 72 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C9_10 : sp s53_chk9 8 80 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C9_11 : sp s53_chk9 8 88 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C9_12 : sp s53_chk9 8 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C9_13 : sp s53_chk9 8 104 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C9_14 : sp s53_chk9 3 112 := span_ok (by decide +kernel)
theorem s53_C9 : sp s53_chk9 115 0 := (range_split s53_C9_0 (range_split s53_C9_1 (range_split s53_C9_2 (range_split s53_C9_3 (range_split s53_C9_4 (range_split s53_C9_5 (range_split s53_C9_6 (range_split s53_C9_7 (range_split s53_C9_8 (range_split s53_C9_9 (range_split s53_C9_10 (range_split s53_C9_11 (range_split s53_C9_12 (range_split s53_C9_13 s53_C9_14))))))))))))))
theorem s53_I9 : LevelNF false s53_T 9 115 s53_st9 := levelStepF s53_B s53_W s53_I8 s53_C9
noncomputable def s53_stT10 : BTree (Nat × Nat) := TN (TN (TN (
  TL [(0x4003002001018,0x25006005),(0x4003019002001,0x25006005),(0x4003002001081,0x25006005),(0x4039003002001,0x25006005),(0x400300200101b,0x25006005),(0x1c004003002001,0x25006005),(0x4003002001012,0x25006005),(0x5004003002001,0x2500601e)]) (
  TL [(0x5004003002001,151596),(0x4051003002001,0x25006005),(0x8b004003002001,0x25006005),(0x5004003002001,0x2508c006),(0x2f004003002001,0x25006005),(0x5004003002001,0x2500608d)])) (
  TL [(0x4003002020001,0x25006005),(0x5004003002001,0x2500600c),(0x4003002084001,0x25006005),(0x5004003002001,0x25085006),(0x4003002031001,0x25006005),(0x4003086002001,0x25006005),(0x2a004003002001,0x25006005),(0x4003087002001,0x25006005)])) (TN (
  TL [(0x4003002001027,0x25006005),(0x4003002001027,151557),(0x5004003002001,0x25082006),(0x4003002001030,0x25006005),(0x400300204e001,0x25006005),(0x4083003002001,0x25006005),(0x4003002072001,0x25006005),(0x74004003002001,0x25006005)]) (
  TL [(0x5004003002001,0x2500606b),(0x4003088002001,0x25006005),(0x5004003002001,0x25089006),(0x4003069002001,0x25006005),(0x4010003002001,0x25006005),(0x5004003002001,0x25006022),(0x408a003002001,0x25006005),(0x5004003002001,0x2502c006)]))
noncomputable def s53_st10 (i : Nat) : List Nat := getW swAt (s53_stT10.get (0,0) i)
noncomputable def s53_hT10 : BTree (List Nat) := TN (TN (TN (
  TL [[0x100300a005002001,4,0x4e247081388942,0x4e2870c1389943,0x4e2a3101389844,0x4e26114138b144,0xea623181389846,0x4e3212c138d84a,0x4e22130138e08b,0x4e26144138b04f,0x4e3c54c138e952,0x4e3e65c138b156,0xea641681390059,20486235],[0x1b004005002001,0xea684383a9990d,0xea6c43c3a9a8cf,0xea703443a9b910,0xea741683a9c911],[0x100301c00b002001,40965,0x4e4612813911c3,0x4e4a558139208b],[0x101d00b01c001002,131076,0x4e4c1281389088,0x4e3653c3a9d84c,0xea7845013938d3,0x4e501643a9e8d5,61468762],[0x1005003001025002,147466,0x4e527083a9fa01,0xea828103aa0202,0x4e6a1343aa1205,0x4e6e13c139b14d,0x4e5c140139694f,0x4e5c144139c150,0x4e7414c139c992,0x4e74050139d953,0x4e78164139d055,0xea86168139e959,20566107],[0x400102d002,0x4e7e51c139f047,0x4e80128138a089,0x4e8412c13a094a,0x4e8413013a194b,0x4e8a53c13a204f,0x4e8814413a2010,0xea8a4583aa20d6,0xea8e3603aa3117,0x4eac1643aa4118,0xea9216813ab959,20586587],[0x100100303c01a002,5,0x4e2a3041391841,0x4e4600813ac141,0x4eb450c13ac9c2,0x4e465143aa51c3,0x4e2a3181391846,0x4e46120138d847,0xea981303aa588b,0x4ecc53413b284d,0x4ed013c13b394e,0x4ed65403aa688f,0x4eb45483aa7051,0x4eda64c1391853,0x4e461541391954,0x4edc65c13af157,0xea9e368139185a],[0x104b01a011003002,16385,0x4ee051c13b7847,0xeaa21303aa808a,0xeaa444c13b9851,0xeaa83683aa9919,61516058]]) (
  TL [[0x1001c005002,0x4edc10c138f840,0xeb3021013ee844,0xeaee1203ab3045,0x4f8652c3ac304a,0xeb2c53c13e694c,0xeb3214c13e6852],[0x102401f01000b002,83898369,0x4e4c12813d5147,0xeb346343abd94a,0xeb36850139314f],[0x100501f01c01a004,0x300a008001002,0x4e505041390040,0x4eac508139e042,0x4f8a53413a3048,0x4f9e64013f298e,0x4fb66503ace192],[0x101c010004005003,33558554,0x4eae508139e842,0xeb3a46c13f4885],[0x102400301001a00b,0x1f001002,0xea745003a99040,0xea861083a9f141,0x4e2e10c3aa4942,0x4fd450c138a883,0xea9e2101391844,0xeace2183aae885,0xeae012013d6147,0xeb3c1243ab9948,0xeb3e5243aba089,0xeb0e2303abc04a,0x4e2e5383ac614d,0xeb421483ad018e,0xeb466483ad1152,0xeb2e64c3aca053,61655444],[0x100501a00b010004,0x3011001002020,0x4e741081389840,0x4e2612013a2142]])) (
  TL [[0x106100301a005001,2,0x4e2a20013a3040,0x4e2c10413d8940,0x4e6e10c1393142,0x4ed011013a0143,0xeab22143aa6884,0x4e8c5203ab0846,0x4e8c02413d19c8,0x4e4c13013d91c9,0x4e8c1383aba0cc,0x4e8c5483aba851,0xeaec65813a3056,0x4e4c1603abb997,61587546],[0x101a074005003001,16386,0x4e825081396842,0x4f201183abc884,0xeaf61543abd10f,0xeafa3683abe119,61600026],[0x101d01a001005004,0x801100300201f,0x4e8450c1397043],[0x101a010005004001,2,0x4e86508139c042,0x4e3821013b5843,0x4e2c148138e085,20826263],[0x100202401f005001,0x1000a00b003,0xea622001389840,0x4e2610413dd140,0x4e5c10c3a9d942,0xea9c11013a1143,0xeab42143aa8944,0x4f765203ab1086,0x4e2602413d21c8,0xeb001283abf9c9,0xeb025283aba0ca,0xeaea13c138984e,0xeb0654c3ac1152,0xeb0a5583ac2056,0xeb0e2683ac3197],[0x100500300b002001,0x1c02400a,0xeb128403ac420f],[0x101d00b01c002001,0x20004003,0x4e72208138e840,0x4f8420c139d043,0x4ef411413ad044,0xeac61183aad885,0x4e3a1243ab6087,0x4e8c12813ca889,0x4e9053c3ac104c,0x4f8665013a4153,0xeb1435813a4056,0x4ec015c13e3156,0xeb1636013b0058,0xeb1816813e2859],[0x101c00301a00b001,0xa005002,0x4e8850c139d043,0x4f0e2141391844,0x4e9015813e51ce]])) (TN (
  TL [[0x101f01c01a002004,0x100a003001008005,17,0x4ef270c13921c2,0x4e38640138c847,0x4e4865013bd152,20504983],[0x1f00401a002,0x4e48508138e141,0xeaac70c138e143,0x4e4811c138e046,0xeaae1283aa5849,0x4f0252c3aac04b,0xeab2134138e14c,0xeab653c3aad04e,0xeab814413c3850,61532244],[0x101c010004005002,1,20730007],[0x102401f01000b002,0xa003001,0xea623041388801,0xeabc7081388942,0xeabe70c13c6143,0x4e2a3101388844,0x4e2211c3ab0144,0xeaae22c3aa604a,0x4f1c538138894d,0x4f2053c3ab084f,0xeac65483ab1091,0xeaca5583ab2153,0xeace2683ab3197],[0x100200501c00b001,0x2400a003,0x4e6a10c3ab4200,0x4eca110139f143,0xeab021413b7944,0xead282413ca9c9,0xead682c3ab520a,0xeada1583ab61d2,20779350],[0x400200b005001,0x4e6c10c1392082,0x4ecc110139f943,0x4f0221413b8144,0x4f4634c1388846,0xeadc45413d20d5,0x4f5c55813d6856,0x4f5816813d5058],[0x100306b005001002,10,0xeade82c13d79c8,0x4e2614413a304f,0x4e8c16413a3153,0x4e2616c3ab805a],[0x406f005002001,0x4ece1103ab8883,0x4f1c118138e085,0x4f60358138b153,0xeae61683ab90d8]]) (
  TL [[0x101a00b011003001,16386,0x4e36504138f040,0x4e8a508139d842,0x4f9621013b6883,0x4e8c1203ab2046,0xeb061303ac688a,0x4f9a65013a414d,0xeb1c3681393055],[0x100201a00b004001,0x1c02400a003,0x4e8850c139d043,20812238],[0x101a010004001005,33599516,0x4e88508139d042,0x4e482101391843,0x4e901481392085,0x4f6025c13e7896],[0x100300201c00b001,5,0x4e8850c139d043,0x4ee65101391844,0xeb1e7383aae085,0xeb221583ac8210,20523350],[0x100106900301a002,40965,0x4f5a51c3ab6847,0x4e2c52c13a304a,0xeb246343ac204c,0x4e9054013a404f,0xeb268503ac8851,61644890],[0x106501101a002003,16385,0x4e4a104138b040,0xeaca1183aca884,0x4f5c51c13d1047,0xeaec224138b148,0xeb0a130138a08a,0x4e4a14413a414d,0xeb2e3603acb194,20490458],[0x100501c01a004002,0xa00300801f001,20490637],[0x101c004010002005,106497,0x4e3821013af043,0x4fb625813ed085,20897943]]))
noncomputable def s53_h10 (i : Nat) : List Nat := s53_hT10.get [] i
noncomputable def s53_chk10 (j : Nat) : Bool := stOKF false s53_T s53_t 9 115 s53_st9 (s53_st10 j) (s53_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C10_0 : sp s53_chk10 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C10_1 : sp s53_chk10 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C10_2 : sp s53_chk10 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C10_3 : sp s53_chk10 8 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C10_4 : sp s53_chk10 6 32 := span_ok (by decide +kernel)
theorem s53_C10 : sp s53_chk10 38 0 := (range_split s53_C10_0 (range_split s53_C10_1 (range_split s53_C10_2 (range_split s53_C10_3 s53_C10_4))))
theorem s53_I10 : LevelNF false s53_T 10 38 s53_st10 := levelStepF s53_B s53_W s53_I9 s53_C10
noncomputable def s53_stT11 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,151558)]
noncomputable def s53_st11 (i : Nat) : List Nat := getW swAt (s53_stT11.get (0,0) i)
noncomputable def s53_hT11 : BTree (List Nat) := 
  TL [[36,0xea645003a98840,0xea685043a99841,0xea6c5083a9a842,0xea7050c3a9b843,0xea742103a9c844,0xea781143a9d944,0xea7c5183a9e846,0xea8051c3a9f847,0xea845203aa0848,0xea885243aa1849,0xea8c12c3aa284a,0xea901303aa394b,0xea941343aa494c,0xea981383aa594d,0xea9c53c3aa684f,0xeaa05403aa7850,0xeaa41443aa8990,0xeaa85483aa9852,0xeaac1503aaa853]]
noncomputable def s53_h11 (i : Nat) : List Nat := s53_hT11.get [] i
noncomputable def s53_chk11 (j : Nat) : Bool := stOKF false s53_T s53_t 10 38 s53_st10 (s53_st11 j) (s53_h11 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C11 : sp s53_chk11 1 0 := span_ok (by decide +kernel)
theorem s53_I11 : LevelNF false s53_T 11 1 s53_st11 := levelStepF s53_B s53_W s53_I10 s53_C11
theorem s53_L : LowN false s53_R s53_T 12 := lowSearchF s53_B s53_I11 (by omega) (by decide +kernel)

def stopT : Nat := s0_T
theorem stopB : baseOK stopT [0, 1, 2, 3, 4, 5, 6] s0_E = true := s0_B
theorem stopL : LowN true [0, 1, 2, 3, 4, 5, 6] stopT 11 := s0_L
def target : (Fin 7 → Bool) → Bool := fun x => (mk128 1230913399410332991 1519143809990989119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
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
theorem mtopL : LowN false [0, 1, 2, 3, 4, 5, 6] stopT 12 := s53_L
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
theorem tooSmall (h : PEqualNP.MetaComplexity.HasCircuitSize 7 target 12) : False := by
  classical
  obtain ⟨C,legal,hs,correct⟩ := h
  have hs' : C.gates.length ≤ 12 := hs
  have goalEq : (execute C.gates theInputs).getD C.output zero = neg graph := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((correct (sample r)).trans (theTable r).symm)
  have hsum : C.gates.countP isNot + C.gates.countP (fun g => !isNot g) = C.gates.length := by
    induction C.gates with
    | nil => rfl
    | cons g gs ih => cases hg : isNot g <;> simp [List.countP_cons, hg] <;> omega
  by_cases hge2 : 2 ≤ C.gates.countP isNot
  · obtain ⟨k,hk,run⟩ := physical_true C legal correct
    exact excludes (u:=true) (L:=11) stopL k (by omega) run
  · by_cases h0 : C.gates.countP isNot = 0
    · have hnm : ∀ g ∈ C.gates, isNot g = false := by
        intro g hg; cases hgn : isNot g; rfl; exfalso
        have := List.countP_pos_iff.mpr ⟨g, hg, hgn⟩; omega
      have hout := hmon_step ⟨0,by omega⟩ ⟨127,by omega⟩ C.gates theInputs legal hnm (in_0_le ⟨127,by omega⟩)
      have h1 : bit ⟨0,by omega⟩ ((execute C.gates theInputs).getD C.output zero) = true := by rw [goalEq, bit_neg, g_bit0]; rfl
      have h2 := getD_mon hout h1; rw [goalEq, bit_neg, g_bit127] at h2; exact Bool.noConfusion h2
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, hgs, hgn, hpre, hpost⟩ := split_one_not C.gates h1
      have hlen_pre : pre.length ≤ 11 := by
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
        exact excludes (u:=false) (L:=12) mtopL k (by omega) (eq ▸ run)

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [18]⟩], 19⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 13 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by unfold target; decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 13 ≤ t := by
  intro t h
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  exact tooSmall ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_96015__k13_aux

theorem PEqualNP.Outside.V_meta_96015__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706344455822238389912411373853152575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706344455822238389912411373853152575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_96015__k13_aux.upper, PEqualNP.Outside.V_meta_96015__k13_aux.lower⟩
