import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102274__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffff0000ff000000cc00000000000000ffff0000ff000000cc00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffff8800ff000000cc00000000000000ffff8800ff000000cc00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffff0f0ff000000cc00000000000000fffff0f0ff000000cc00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffff8f0ff000000cc00000000000000fffff8f0ff000000cc00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(24, 88), (26, 58), (26, 90), (42, 58), (48, 112), (50, 58), (50, 114), (56, 58), (56, 120), (72, 88), (74, 90), (80, 88), (80, 112), (82, 90), (82, 114), (96, 112), (98, 114), (104, 120), (106, 122)]
def r1sG : List Nat := [24, 26, 26, 42, 48, 50, 50, 56, 56, 72, 74, 80, 80, 82, 82, 96, 98, 104, 106]
def r2sG : List Nat := [88, 58, 90, 58, 112, 58, 114, 58, 120, 88, 90, 88, 112, 90, 114, 112, 114, 120, 122]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [90272465317976, 90375141873776]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5050505000000000505050500000000a0a00000a0a00000a0a00000a0a000140014001400140014001400140014020202020202020202020202020202025050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x781f80f3ef81e3eb2377fe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7d1fafffff8bebeb2777ff55
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_122 goal_122 := by
    have h0 : isConstB dom_122 goal_122 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_122

theorem low_122 : Lower dom_122 roots_122 goal_122 6 := S_122.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(24, 88), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (42, 58), (43, 59), (43, 107), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (56, 58), (56, 120), (57, 59), (57, 121), (72, 88), (73, 89), (74, 90), (75, 91), (75, 107), (80, 88), (80, 112), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (96, 112), (97, 113), (98, 114), (99, 107), (99, 115), (104, 120), (105, 107), (105, 121), (106, 107), (106, 122)]
def r1sG : List Nat := [24, 25, 26, 26, 27, 27, 42, 43, 43, 48, 49, 50, 50, 51, 51, 56, 56, 57, 57, 72, 73, 74, 75, 75, 80, 80, 81, 81, 82, 82, 83, 83, 96, 97, 98, 99, 99, 104, 105, 105, 106, 106]
def r2sG : List Nat := [88, 89, 58, 90, 59, 91, 58, 59, 107, 112, 113, 58, 114, 59, 115, 58, 120, 59, 121, 88, 89, 90, 91, 107, 88, 112, 89, 113, 90, 114, 91, 115, 112, 113, 114, 107, 115, 120, 107, 121, 107, 122]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [91376288690264, 62858615019578, 91504735049840, 109071422929520, 56192457005114, 115634364635243, 109209398761584, 90272482160984, 91583255638104, 114590455904856, 82649455548523, 47396363982906, 82580064647768, 115694262500184, 90276777062488, 56261176481850]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 7
  | 5 => 57
  | 6 => 114
  | 7 => 33
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc36915219c49d4cc9488ded46d036107654da4f51a5c67870ce14f18
  | 5, 0 => 0xff64d68eebefb9aee70bef10e24f52dee1f1ee4bd0736f86d02b860cc41b06c3c354d275bd8c1d77b91bb5bab6bae5e1b5411caea05057509e9bde4f9886be7c9354f504920de5f2906988a48e89ef118e7d0f128d93496585591f3081514c137cd727e475ad10a27075db176abd4d8b63e6a8635876deb256bcd17a5697198e46aae23c44f6693b431c2cca3bc9fff334e8d4c933cec68332195a312c6ac93e2b19ffea29d0fb2029b167c02816d52427abd6ff2553118f2453f3262331b2d01f26e9281ed517731aabac6e1085804b05cfe53204cdd01c04bfb81e0455e96e033923e4
  | 6, 0 => 0x75ad10a26dc929406cc4fbe86aafed8663e6a863634c08956191650a5ebc9a965d53606b5b089e315a8f51925a5049005548aee35221c2404f22d4904b4ae3804819b5bd439962c1435caf9d425eb76941e4e9c04172085a405153053fbcc3833eb0634e3db772c03cf7e42b3b016e093a6bb2233a51eacf38c7d61c37abcd053623bdfa3341d9a732d5202b31d2fa822eca0ab92c3c2ef52c25f297291c484a2712f18a26d5997e26ca6ecb249a578421b5bff2202033551ff75add1f5beff41e4628e61a613ac918a6fbb8140d0c2b10c68f3a0fc770d10ec0290607cdb0cd06f8bd640695693605aa185c045de627017475f4012ff42d006bb0cc00036e50
  | 6, 1 => 0xfc45a9d0fc153af2fbf8fdf6f3ef82caefe1089ee9f1b767dedcc2c7de82192dde623581dd4895a6d717d1f4cd1a0691c2852d10c11bfd75c015c6afbd8c1d77bad819c4b82792ccb486ad7cb0743ff6b0142933ae29c769ac2eb2d4a54966e9a394ede8a2cb3473a22e638ca0f0d5c69e5d4a479e5110449dad3fee9add00909662dc619382feaa9304383690df352d90c94cf58e2dc6118c6510fe8b786f968b6051ec864a5bac849e699d83a6438a81d0377d7f2c1f5b7de128657d3b667078c925c776c2c74b
  | 7, 0 => 0xe388f41bdf0605d7da6193ead717d1f4cd1a0691c8bc1351c2852d10bfe114eea097e20390717f2f7dacd9be60d528e860128e285f6186d85ae762a94e9cd50441e4e9c03f074be33a0d165434901c96344d270631d42deb2a4cf9df249a578423b408a92020335517019fdc11d9147d0d8d18330d6fd83d05e26ce301e4172800801e3f
  | 8, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f000f000000000000000000f0f0a0a000000000f0f000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f00000f0f00000000000000000000f0f0f0f000000000f0f0f0f00000000f000f000f000f000f000f000f000f00c0c00000c0c00000c0c00000c0c0000f0f08080f0f08080000000000000000
  | 0, 1 => 0xf0f00000f0000000f0f00000f000000f0f0a00000000000f0f0a0000000000f0000000f0000000f0000000f000000f0f0f0f0f0f0f0f0000000000000000c0c08080c0c08080c0c00000c0c0000f0f00000f0f00000f0f00000f0f0000c000c00000000000c000c0000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
  | 0, 2 => 0xf0f0f000f0f0f000000000000000000c0c0808080808080c0c080808080808f0f0a0a0f0f0a0a0f0f00000f0f0000c0c0c0c000000000c0c0c0c000000000000000000000000f0f0f0f0f0f0f0f8080808080808080c0c0c0c0c0c0c0c00005050f0f0f0f000005050f0f0f0ff0f0a000f0f0a000000000000000000
  | 0, 3 => 0xf000c000f000c000c000c000c000c00f000a000f000a000f000a000f000a00c0008000c0008000c0008000c000800f0f0f0f000000000f0f000000000000f000f000f000f0000000000000000003030303030303030303030303030303f0f0a0a0f0f0a0a0000000000000000f0f0c0c0f0f0c0c0000000000000000
  | 0, 4 => 0xf000f000f000f000f000f000f000ff0008000f0008000f0008000f000800f0f0000000000000f0f000000000000f000f000f0000000f000f000f000000f0f00000f0f00000f0f000000000000f0f0f0f000000000000000000000000f0f0a0a000000000f0f0a0a000000000000f0f00000f0f00000f0f00000f0f
  | 0, 5 => 0xf000f000f000f000c000c000c000c0080808080808080808080808080808080000505000005050f0f0f0f0f0f0f0ff0f0a0a0f0f00000f0f0a0a0f0f00003030707030307070303070703030707c0c08080c0c00000c0c08080c0c0000f000f00000000000f000f0000000000c0c08080c0c08080c0c08080c0c0808
  | 0, 6 => 0xf0f0f0f000000000f000f0000000000c0c0808000000000c0c080800000000c000c000f000f000c000c000f000f0000000000f0f0f0f000000000f0f0f0fc0c0c0c0c0c0c0c0c0c00000c0c0000f0f00000f0f00000c0c00000c0c0000c0c0c0c0c0c0c0c0000000000000000f0f0f0f0f000f000f0f0f0f0f000f00
  | 0, 7 => 0xf0f0f0f0f0f00000000000000000000a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0ff0f0a0a0f0f0a0a0f0f0a0a0f0f0a0ac000c000c000c000c000c000c000c00a0a0a0a000000000a0a0a0a00000000a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f5050505050505050000000000000000f0f08080f0f08080f0f08080f0f0808
  | 0, 8 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cc0c0c0c0c0c0c0c0c000c000c000c008000800080008000800080008000800f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a4040404040404040404040404040404f0f0f0f0f0f00000f0f0f0f0f0f0000a000a000a000a000a000a000a000a00c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f
  | 0, 9 => 0x30303030f0f0f0f030303030f0f0f0fc0c0c0c080808080c0c0c0c080808083030303000000000303030300000000a0a0a0a0a0a0a0a0000000000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cc0c0c0c0c0c00000c0c0c0c0c0c000050005000500050005000500050005005050505050505050505050505050505
  | 0, 10 => 0xf0f0f0f0f0f0f0f0f0f00000f0f0000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cf0f0c0c000000000f0f0c0c00000000e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0ac0c0c0c0c000c000c0c0c0c0c000c00b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0000505000005050000050500000505f0f0f0f0f0f0f0f0f000f000f000f00
  | 0, 11 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0ae0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ef0f0f000f0f0f000f0f0f000f0f0f00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0000a0a00000a0a00000a0a00000a0af0f0c0c0f0f0c0c0c0c0c0c0c0c0c0cf0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x63429041e2440c41c3428c406085844142440740c08284406080804
  | 5, 0, 0 => 0x8410540314003147c40c5000c51e3a3140031408a19500701051011418d0a2021b6000c5023465400304044185000c685105d40031408b0c5000ca820a11400a0c0828c50028114101d40130628112500281052231400e140828c5
  | 5, 0, 1 => 0xc50250314003140958c5000c5025431400314082995000c5021631400314a138c50029485101d400314094195000c5054e654003149828c5003c11410314025481440c5004d08a0415400314082905000c5020a01402304144225
  | 5, 0, 2 => 0x845020a31400a6a21a0c5000c1331011400304c84315008450250314021141538c5000c51e28314030142440c5000c52f5c31402d0628105500845020a654003140890c5003d4851031402c4a0828c50084502283140211408d0c5
  | 5, 0, 3 => 0x21147828c5004c18a04a14003700808c50029b85106d400304a100c5000c1325c31400304150195000c5026c31400314d440c5
  | 6, 0, 0 => 0xc502802063001408a0868318003140a09a18c005028021a0c60028e020a2063031434288186dc00314082887ec0018a040570c600f818a0414630006e05020a318003145042718c001bd147828c6000c50278ec6300062841a4e3180031415d2718c0018a04146396
  | 6, 0, 1 => 0x4c18a04157300063c105103180301408a0818c0018a04144196000de820a8063008e2811410318003041572018c0018a051840c6000d1820a206300062813c8a318003151010518c0018a045040c6000c5020b0c63000628108343180424a0828818c0018a0415d0c6
  | 6, 0, 2 => 0xc50296218b00062812810318013060828840c0018a052840c6000c505109c6300062811490318003582810518c0018a782061b6000c5020a20c300062810592318003140a41a18c0c50278206047000c505829c63034a082881811c01306f45020ac00505109da0c6
  | 6, 0, 3 => 0x18a04a0628006282af103180030415da018c0018a042268c6000018a0414ca80062814b5c31800a04dc28818c0018a0b2138c6000c502122063000628105093180031435e0818c0018a04f208c6004c18a0416630006286858231800a04160b418c001820a8064c6
  | 6, 0, 4 => 0x6281051010db800608a084031800314082d118c0018aa01441b6000c10834806300422810510318003140844f18c001bd1408a0c600c05290a20630006281145c3180037a2811a18c0018a04b8d0c6000c5029c2063007c4c18a04158003422810518c0098314082bb6
  | 6, 0, 5 => 0x1545020a206300062810550318003140aa0518c00185109d00c6000c1056420630006f4502503180037a282a718c0018a045064c6000c5026620630006282ae4e318003140a98818c0018a046864c6000c502a4686300260c50228218013062810834c001bd14082996
  | 6, 0, 6 => 0xca8a04146300260c5020b218003149028818c001820b2100c6000c502b22063000628105b031800314082d218c001d704144046004c18a041443000608288403180037a2810518c0018a04146196000c5054e32630000845020a314003ac0808818c0098314144276
  | 6, 0, 7 => 0x314082880ec001820a82d0c6
  | 7, 0, 0 => 0x62814b0a20638314082881811c18a041442018e4c18a041440c7062810d0a2063b006281051031c0031408a0818d1c18a041440c7000c502106863031408288186dc18a041443418e0ee0a041440c7062a8020a206383156c1051031c18a041440c62e0018a0415d8c6
  | 7, 0, 1 => 0xc5020a326303ac281051031c013062810510c001820a2100c6075c5020a20638006f45020a31800314082ae18c0c5020b7840c706f45020a206380062810590318003140828818c0c502ba1440c706281052820638314082883431c18a04a428818e0018a0a2138c6
  | 7, 0, 2 => 0xc5020a0440c7
  | 8, 0, 0 => 0x18a041440c6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc03e00000da0007fe00c73c381e7f000ff000000ffc001fff03e000ff81ff003c001e0f018ffc00000
  | 0, 1 => 0x1ff8fcc00007ff80000001e00fffffff80000063c301e0f000ff07fe3fc0000000700daccd665b2
  | 0, 2 => 0xf83ffe0000018c0c079b036bff5ff8ff1c000079c0000001ffffc18c0c079fcc97ffe001fcc0ffd00000
  | 0, 3 => 0xc00038007f0c000d781bf000030006f3ff0007fe00f8003e00000e30f1f860336bff4000031cffe00000
  | 0, 4 => 0x7ffc01f8000000c781bf000001ff803e0000781ff003fc1ff803ff00000000368001ffe03ff00f801c0
  | 0, 5 => 0xf8003e007f018c0c061b0c9400bffffcdaff07ffbff9c3cfe190c18f00079bcf80001e070018f0c079bc
  | 0, 6 => 0xffc001e07001800007980c0003e007fc00fff8003fc73c381e0f000ff00783cc73c3800003ff00ffffff
  | 0, 7 => 0xffffc000000daccd7ffff36bff5ffeff0000e001fc36800199600dfffd67fb2c94cca0000018ffc7ffbf
  | 0, 8 => 0xfffc39ffff31cf0e001fc000030006c0daccd7e5bfc10c0806133ffff07ffff300035806cb1cfff879ff
  | 0, 9 => 0x38ffffe18ff1cc0c079f038c001e1800daccd00000fffffe1e7f31cf00079fcc8000a601372533299a4d
  | 0, 10 => 0xffffffff8ff1cffe7ffffc70001fff00dafcd67dbec700381e7f0fbcfdfe7b3c9400a00103ffffff81ff
  | 0, 11 => 0x3fffffe65b2f7bf3d9f7fbe0fffffffffeb33ff97fcda00d00180c73ff81e7f0daffd665b2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffff55cafffaa87ffd4d73c38be7f2b7ff7d562bffeaa1fff53e855ffa9ff853c18be3f3fffffd572b
  | 0, 1 => 0xadffdfffbffffaa87ffd4a8155fea3fffffffd572bd73c38be7f2b7ff7ffeffd20020aa751daccd665b2
  | 0, 2 => 0xffffff55caf5ce0c2f9f4fffffffffff5ca082f9d4000000aa35158c0c2e9f400155e000affffffd572b
  | 0, 3 => 0xfa157fea7ffe855ffa9ffd21438aa7f3ffaa87ffd4fa157f404aca30f1d0603ffffff55caffffffd572b
  | 0, 4 => 0x5ea8015803e855ffa9ffadea81ffb53e855ffa9ffadffdfffbffffaa855700ffeaa1fff514800800100
  | 0, 5 => 0xfa157fea7fd58c0c261b0000000aa353ffffffffff28c3c74180f5cf0e2f9fcfa0021ea7535cf0e2f9fc
  | 0, 6 => 0xffeaa1fff535ca082f9d4d2157eaa7fc005578002bd73c38be7f2b7ff7ffeffd73c38144a3ffffffffff
  | 0, 7 => 0xffffff55caddaccd6edf6fffffffffff4850e2a9fc76a22199641dfeed677b2894cca44827ffffffffff
  | 0, 8 => 0xfffeb9ffff35cf0e2f9fc521030886c3faddffedff810c0826133ffffffffff721135886cb5cf5faf9ff
  | 0, 9 => 0x28d7df418af5ce0c2f9f428c28141801daccd44522fffffffffff5cf0e2f9fc88044a621362533299a4d
  | 0, 10 => 0xfffffffffffffffffffffffeaa1fff53defcf6fdfed73c38be7f1fbcfdf67b300000000003ffffffffff
  | 0, 11 => 0x3ffffff77bbf7bf3dbf7fbfffffffffffeb77ffb7fd4800800100fffffffffffffffff77bb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 95 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 95 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 95 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 95 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 25
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xdf0605d7d1a44cfacb1180a7c19369e0bfe114eeb37edee2aa47fc318fd05d4984574ada7dacd9be7c11cded7a82c5b960d528e859dbd8c5549050572f3cf4a12a91b45b25f99cd325e141c91af4975a128789690e53edc406d6224f06381e0500801e3f
  | 7, 0 => 0xacf257f68dcd670d8048d7964b992bdd2748436a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 57 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 57 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 114 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 114 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 33 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 33 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 9 := S_123.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(24, 88), (26, 58), (26, 90), (28, 92), (30, 62), (30, 94), (36, 100), (38, 102), (42, 58), (44, 108), (46, 62), (46, 110), (48, 112), (50, 58), (50, 114), (52, 116), (54, 62), (54, 118), (56, 58), (56, 120), (60, 62), (60, 124), (68, 100), (70, 102), (72, 88), (74, 90), (76, 92), (76, 108), (78, 94), (78, 110), (80, 88), (80, 112), (82, 90), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (96, 100), (96, 112), (98, 102), (98, 114), (104, 108), (104, 120), (106, 110), (106, 122)]
def r1sG : List Nat := [24, 26, 26, 28, 30, 30, 36, 38, 42, 44, 46, 46, 48, 50, 50, 52, 54, 54, 56, 56, 60, 60, 68, 70, 72, 74, 76, 76, 78, 78, 80, 80, 82, 82, 84, 84, 86, 86, 96, 96, 98, 98, 104, 104, 106, 106]
def r2sG : List Nat := [88, 58, 90, 92, 62, 94, 100, 102, 58, 108, 62, 110, 112, 58, 114, 116, 62, 118, 58, 120, 62, 124, 100, 102, 88, 90, 92, 108, 94, 110, 88, 112, 90, 114, 92, 116, 94, 118, 100, 112, 102, 114, 108, 120, 110, 122]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [94687758807128, 85959982602340, 116918914930800, 59503926335546, 83821360200280, 29043344696408]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 2
  | 5 => 6
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf24479ca760f0e67
  | 5, 0 => 0xe387da30b73daa5d9297435867526ecd1ec46a070bd0de45
  | 6, 0 => 0xfb022fceef1d8f74d37497c9afb03a38a17fd5a883f0f7ea77c76deb74fd95824900c2cb4121a499313480691007ca6d
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a155555554000000011111111000000002aaaa828000000002aaaa8280000000055555555555555550000000000000000aaaaaaaa00000000aaaaaaaa0000000154000001540000015400000154000002222222222222222222222222222222255555050555550500000000000000000
  | 0, 1 => 0xaaaaaaaaaaaaaaab55555555555555551111111111111112222000022220000222200002222000055550000555500004444000044440000aa00aa00aa00aa00880088008800880155554141555541415555414155554142aaa80002aaa80002aaa80002aaa800055005500550055005500550055005500
  | 0, 2 => 0x15401540154015401540154015401540002aaa80002aaa80002aaa80002aaa91111111111111111111111111111111aaaaaaaa00000000000000000000000111111110000000011111111000000002200220022002200220022002200220000000000555555550000000055555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x288244188204
  | 5, 0, 0 => 0xa94048a341d8451a4eb228d2808146a1048a941cc45
  | 6, 0, 0 => 0xd270d88c01a0e1a918034a0f4230d2838493700d283c88c01a50789180941c3023006911c24603c6941c2c01a5077118034a0ed23006a4a0246
  | 7, 0, 0 => 0x6941c246
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 39
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0f3ce3be3fc000036d80000000fffb03fffffc00000ff0000ffff00000003c003fccccca0db6d803ffcc00000
  | 0, 1 => 0xfffffffffffc36db600cc000d80d803fc0036036f000fc0034d803ffcfffeff00ff00ffc0ffc003f3c0f3f
  | 0, 2 => 0x3ffc0c3f0c0ff00ff003f00ccccd7c9249ff000000000330000036d80c000c80034d803fffc0003f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x55f0f3ce3be3feaa8ffffd2ffaaa3ffff4bfffffeadaedffaaa3ffff4a815573d253fccccca5db6dbfffffeadaed
  | 0, 1 => 0x54944bfffffffffff88cc485d94daabfd73ff53ff055fcf4bcfffffffffffffaaff5cffd4ffc157f3d2f3f
  | 0, 2 => 0x3ea80c2d0c05500a3002b00ccccd689249ffaaa3ab6b0332220976d92c044c854b4d80155700002d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 23 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 23 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 23 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xc9dcc0d154c670e047cb630814e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 8 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(24, 88), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 92), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (36, 100), (37, 101), (38, 102), (39, 103), (42, 58), (43, 59), (43, 107), (44, 108), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 116), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 120), (57, 59), (57, 121), (60, 62), (60, 124), (61, 63), (61, 125), (68, 100), (69, 101), (70, 102), (71, 103), (72, 88), (73, 89), (74, 90), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 88), (80, 112), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (96, 100), (96, 112), (97, 101), (97, 113), (98, 102), (98, 114), (99, 103), (99, 107), (99, 115), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121), (106, 107), (106, 110), (106, 122)]
def r1sG : List Nat := [24, 25, 26, 26, 27, 27, 28, 29, 30, 30, 31, 31, 36, 37, 38, 39, 42, 43, 43, 44, 45, 46, 46, 47, 47, 48, 49, 50, 50, 51, 51, 52, 53, 54, 54, 55, 55, 56, 56, 57, 57, 60, 60, 61, 61, 68, 69, 70, 71, 72, 73, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 96, 96, 97, 97, 98, 98, 99, 99, 99, 104, 104, 105, 105, 105, 106, 106, 106]
def r2sG : List Nat := [88, 89, 58, 90, 59, 91, 92, 93, 62, 94, 63, 95, 100, 101, 102, 103, 58, 59, 107, 108, 109, 62, 110, 63, 111, 112, 113, 58, 114, 59, 115, 116, 117, 62, 118, 63, 119, 58, 120, 59, 121, 62, 124, 63, 125, 100, 101, 102, 103, 88, 89, 90, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 88, 112, 89, 113, 90, 114, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 100, 112, 101, 113, 102, 114, 103, 107, 115, 108, 120, 107, 109, 121, 107, 110, 122]
def mpG : Nat := 0x7fffffffffffffffffffffff
def pool6G : List Nat := [86995358202456, 93721411598936, 109226645280880, 115651611616363, 67273841399866, 51811522599482, 87063806237796, 59503943178554, 116780953199984, 91583255638104, 109192419760235, 95894258735216, 95792323585112, 109054441186411, 116811994191930, 85891551542104, 60676670976058, 86996344792152, 56192522806330, 51811656685626, 115874949912683, 109054541846635, 67205121929274, 117000231344235, 109071487100016, 115651611619435, 116974900500587, 115824051056728, 87123935516772, 115789050569835, 84925183900248, 83821377043288, 109054981593195, 85959999445348, 60607750494266, 94894675423576, 67308201138234, 60607951496250, 94687775647064, 115823715047536, 95791447958616, 91376356058200, 115694326670936, 93721410878296, 116923562684504, 116918931773808, 87064748251243]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 4
  | 5 => 115
  | 6 => 1033
  | 7 => 2539
  | 8 => 927
  | 9 => 44
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf3aac343c951351bc3b408dd8faceaa2
  | 5, 0 => 0x86fa3f9c8654147982d93b2b827c57c98213ddfe8170910d8059e9fe7db6cd0e7d00d3ed77299576772601387678cd4a75fcd4637509ba246da2e1336bcea7246b9f80c16ae4b1e768cc44936729a0316463f27463089bc0611c1ebd5e052c825e01854c58eaf4f54a00d88149afaed3499313a648f2b4aa4743608846c534a5443d23284438e6bc433c188240ddb63f390be2f538f566ab351a7a2e3174f50e2f63bc702ef2d864276dc72b2762f65d22d28493224777a7213a186c1eea19f21d2060be1c89c81f1c44ea2f169f932c14517cbe123d59bf1221744309c86e5008f6a533063ea66e0638925104a54778038308cb02aa854e01d83a840117bd06
  | 5, 1 => 0xff197a87fea8f38bfcd87eebfacee2cef964091af8f737daf4a388bcf2c9331cf0f1121dee0cef52ea4bee72e9fbb70ee9e45e85e65f907be5a67a01e44799b4e2609192e2079b19e1e2ac3ae1568fb9e021cc81df71fec3de10fa77de0cfa0dd5d42dc5cdb73a35ccfd9151c9c59affc7dfb00dc2120ccfc181114eb933d2c4b517e6f3af3e1a24af177edaab8ba467ab1e2061aa2a97afa3441539a1e47d69a0a5d412a0022d539fdb736c9abd42e2981f363297d8ce5b96fa34e193399a2291f8f8f38f1895b18968893a
  | 6, 0 => 0xe65cc8d0e437fc80deb00d30db6a65d0db140450da4120c0d83c58d0d1ef11c0d0341300c98dbee0c8712ea0c7965ed0c52cb8b0c4eb0900ba9051f0b6ff06f0acd767b0a8fe9820a2f024c0a276fb709d210e409a901a909925fae0967c96e093d9a56093c916808fb7f9d08e5d9ee08cb8877087cf91f0863b3ff085a0a3d0841e5ce08064d68075a15f80752ae6706bbeed106a1dacd0641cbc4061a405d05ac4ebf0518e21504e7ca2304c94855047c4d10047958ca0465146c04426fbe0425aabe03fe9eba03eb20ac03d0530a038f712603869e06030419e902fb651402c1501d0207ef2c01e21a6a01c9de1e01c6b55201b1e65201735e18003fdc58
  | 6, 1 => 0x21b7d722219a7d89216f94c9213c20d720c228181fcb72131fb82d731f64f9e21f2d64881f293ee01ec7fd361ec74b2e1e4937331e344ad11db437791da5f8f51d7b666a1d4275801d1101b61cf88f811c9e00011c3b263f1c046bd31bf062291b5f270c1b4a65341acc16fb1ac924401a734302197bc2c218fe09c618d70c1d181863001804497d17f6bf5a17f33b3216acae38161cb83715f026b315c6f8a81596114a14ffec7a149dbdfb1486977c139381df12f62ab612edb92612bf505c1282fa2411bb65ea119b943111614ffe108d63d2106179d710613b5a0f7935cb0f6dbb7f0f52579c0f4445360f42895c0f28ba4e0f16fb550f126c620ec86721
  | 6, 2 => 0x2db2f07e2db057312d28b6502d1fedf52cf8cf7a2cbbca5a2c697b592c5aabf92c407c392c31b3ae2c0b55da2babd8972b103b572b041f822ac82f732a3990d52a206e882a17ad1029f4497529b05f1429a4785529a0407a293d0a2a292db5a429022ed828f5b1f228eb5c8d28685bca2806c1db27ef05252777449f2755386f274de056270d9af6270d2e0e266add1f25d16b5525ad1d0b257e2727256cedb8255c8e092554cb7b253870e2253024c424f5051124f4e31b24e7761824dc53a524d8077c24d139542495a00a23ce812123aaa174237af0732336f2e5232f8d6f22d8b02022cf08c42281a701227f91d7222eebbc2217890721fe232b21e4b552
  | 6, 3 => 0x41031ea0406b1781402dbfbd3f1d5d3d3e07fc893dfe97ab3dc53ec43d9b873f3d8eb2593d6b88653d4adaa13d1d4a953d1cf1893d0225f83c7f1bfa3c37af9e3c1c43f43be836963bd50b3e3bc255ad3b96a0e83b38b43f3aac625f39d10b2e39703c8e393cb7cb3927e42338d8359637f486d637ea9a4a37dbcef537aecd143789c915374ac37037037b213701c37136f0850736ca0a3d3651b677353a5d483531428e3518d2a3350968e134f2d1b2347aa6c6340d56a933beb25b339f362031905c1731901d4e3128c5693110a18f30ebe833300f96e92fff98942fe1b5352fda68312f654a5b2f22f7072f2033262ef959b92e8bacbc2e8678072e1925a2
  | 6, 4 => 0x515a13045156c23f50b3ce75507c2b11502b96f84febebbc4fc1f5864f9d25d04f9bfc504ec0eae04eb5e7be4e5d17a64e3590424e219dfc4dcf16744db589434cc564384c8280ea4c6852ef4c4b17a64c2f4f4c4c1de78a4c08c7484bb1d7e24b06844d4ab86ccc4a722e714a259e88497e38104906ac3c487d0113486a74e047e8dd6347683aa24719afc146e1331e46d9b8fa46798c484669e735465e42fb465065c54603bc73459a6b1c458038db44dcad9344d79c8d444daf1b442f1a90440de20043e86c3b43af043e432c53cb4328f20c43059ad942b1ca5f4267b6d24256583f424fae9042066b3e41f89fcc41f40a4b41edef87418dfebc415b0781
  | 6, 5 => 0x6123558461190ac96116d51e60e140b160426563602f597b601dfd165ffebe4b5f8d6ca05efacc6c5eabe65b5e2696f05e1cf2695d3febd55cd8e8ee5c8e2ac95c4f2d535c0c814d5b458e435b203e1a5acd97eb5abd7b2e5a5f06865a553e3459f825c159f23fd559d2702e59cf9bcf59b7a49d596fd25a5960bc74594311d4592eb28558f8838e58f50f9058423f08574051ba57378b4c57163378569f2e1c56594c9c55f35ad755e3185255deec0f55bd240055a41e6f55217fe7550e711954dbfbae549143af54810320546f6d42545b5d9c5436924d54266915539d8d6e538d40895315499652ad0a7f5299d53d522f309251f76fca51d149075191480d
  | 6, 6 => 0x727950b6720f48c771c80f357106f45370a1b75e7049a6a070425a697009635a700816366fe5bf1f6f7d7d336f393fa56f0cd3196ef49c936ee75c656ee4cd1b6e444f696e25cd9b6d3886796cd957186cd06b466c7b9cc46c66dd3a6c4a6f366bab9f066b848de96b83d0f46b0424506ae1bae46ad7fba06aa0d4ae6a80df0b6a778d9b6a1b2cd26a188c086a01ee9269ec81ab69a7b6d1695de2d469442884688e850e685ab239680e9825680481a367d0c4fa67626a3366e8ac06669638c26650654665b44e5965ab4bdc659c8adf65940af0653db4786520e49264cceaec645b748863fd13dd63562bd462f5d83262e61e0662534b7f618d1b326139beac
  | 6, 7 => 0x80f3d3c780ef268f80668f8b7ff504007fdb07187f8cf9197f54d1e87f49363b7f237dee7f02c6247e7c803e7e3febe37de191a77d4621b07cc4362b7c611fbc7c2d56747c24531b7c1a72c57c06c20b7c02d72a7bf153b77ba40be47ba217f97b358d517abdd5447a813ee37a03163579cd74b17972dd33795a1eb87946b01e78c742ee78ad37fa789afcba7880efc6786ef1a8780051ce777dbebf777b7202771ee49c7715ce847714852b76e08272764bdec4763c1816763b062f76281247760baf8c760b179775e2df4975ae7333756753ca755f9ba9755db6707521280874fc5d4b7472ab707457dfdf741a191f73ab235f73036c7673035da972c38ca8
  | 6, 8 => 0x8f881c218ee5be638eb9ed9c8e427e658df00f598d98b05c8d817df48d4adf938d14b7438d0925e48cef75218cdb9e198c9852738b7658a98b740e4d89c3dcd589acf65189a98ede89881206894f40a4890e09fe88f4729688ad703488590ac8881aec0987feafca87fa7ef687dc5ec087d7df6487a5bc79872d0c408700558286ad881386a69a418692ba1e865e9a3a865e3c678635b1788617e09f860c142a85e0620785ba96b585a0da26858214c6853bfdba8511a35784dadc6484950cc38453e34383e69b0c837c35ca837bed8f8371525d82ed125b82e46cf482ae67d482a8ffb881e3624e817bd17a8162435b8126580f810f1cdb8100a8b380f48f6b
  | 6, 9 => 0xa00ac4469f8954a89f4a6c0b9f10b2649f10665c9ef6f8729ef24dd59ed8ac339dc423759c5a85719c4b79369c0a5f4a9bdb4c8c9bac10fa9ba8ec309b758a229b33724d9b0def6d9aff24ce9acbc6bc9ac30a2c9aabe5bb9a9a336a9a08a7b199f12f3c99eec22499b5d36e99af525299aa09f699928ad0996b496d9936ed7798aa92bf97e14a9f97b31121977a974b977179c0974a5d499709c9fd96d61ff896c5216b9687651c965048c5964888f796184fa09617c5c395ea13e595974b3f94473f0e943b82379403b81f93e1238092e7c5af92d3fd14923649e992295209920676bb91f6124391dc000991b4c06d915eb73c915045da9130a6558ffef769
  | 6, 10 => 0xafa18480af8aefedaf87d619af831903af11018faeff87bcaefcc231ae687dc5ae397018ae234f4dadfc73a0adf9d021ade04cb2adb5d840adab0ba8ad84065aad2a618eaccbf74dacb41e7bacb3463aac3c8ddbac355d46abf47c4fabd9196daba36734ab83c9deab2b95ffaa917546aa4007d6aa1fd181a99c9a41a96d396da93b089ba8f6f390a8df038aa8101d4ba7eeed23a7c58787a7a89b94a792dedda6a272ada69a6feea67ad22ca64f53a0a4edac6ba4d06aaea4a0a765a4854a1ca4416bbaa3dc2956a337385fa2e23af9a2993d11a28f3273a270155aa225edf4a1ee93e6a1cd4782a1b7bf6ea15ff497a0e41120a05c4e64a038174ba035da68
  | 6, 11 => 0xbdf8c20abdbeeccebdb7e2e2bd559667bd430d15bd10509cbcaa8974bc79849bbc71dbe5bbdce0babbdafeb5bbb5e68fbb7b8236badc8891bac15506bab34785ba96ea2cba2f803eba23f9bdba1a5619b9f8ae9fb9ddd3b2b97aa961b9745e23b96108cfb91c3eb8b8aebcb1b8a28333b85e6ad5b84b6af6b81b225fb7fe809fb7bdabbab798594bb6ef4b12b672c7fcb5eacb2db5d0df42b58de96ab5741829b54fb889b50012d4b4b3c42eb484353cb37d4853b32de9fdb3149fb2b2f57cf0b2dabd56b2c6843fb2afb3f5b26afd93b2536edab238ce8cb1eddfeeb1c02771b1841617b169cf96b14341cfb01f3d7cb01158c3b00b3dffafd9bab4afafe856
  | 6, 12 => 0xcbbf558acbb9cd70cb7beee0cb4faa3bcafdb21dcaca242fcac7439acab23545ca9643f2ca7af238c9f3e1fac95f110bc9439cb4c93a3d31c8dac9a6c863bf80c84dee38c7831c36c702fd6ac6f4f36dc6d95c72c690e8efc6905772c675f673c653389ac63c0ad2c5eb707cc5cf0c20c4f72b7ec4d737dbc472bd48c4474379c405e489c3f32d43c39f0062c322e27dc2e87bdfc297485ac294fbe9c27bb747c1bdee8fc18e893ec18e6182c14d4ac5c0db7437c0bb27cac0959fe3c07200ffc067cfb8c046b3a3c02136febfe084e4bfdddb97bf8d8499bf7ff242bf70a5f0bf5f408abf4fc9a1bf446e33bf2e0c2ebf289201bf191d62bf00a3b5be9c87e6
  | 6, 13 => 0xdb9a3c65db38a892db30ca76dae7fef5da942eefda09ca12d971cb0ed9649b7cd92967ecd8ecde23d8ddecaed866754dd8317976d7f40ee9d7ba627cd755e02bd6edc5e1d6a71806d647ae60d5b09462d57a4c7ad54a388bd4e1cc67d4993ca6d40c32cdd4096d42d34035b4d3361101d30e5cb3d3043c17d2fea617d2a0adcad29c27bfd256d7b8d1ef4e40d1df8b0ed1a6d0e7d1809773d0d970c8d0ae1057d057b64bd043bda2d03966f1d0236fbbd019cb6dd013b748cfe1a27bcfc4ad9fcfaa30fdcf8ef8eccf47f510cf063c7fcef2f74bced5fdcdce980190ce8ba80bcdee3e2acdd3115bcd9b62cbcd05125fcc50b4e1cc243874cbdd043fcbdbb585
  | 6, 14 => 0xebc4faa1eb90175ceb3fe794eb1c2d79eaf607daead6ecddea60fd01e9e6b785e96680a1e954f971e94bff9fe8f59c95e8dffbfae8cdeabbe88a92d4e888d66fe87ffb4ee824142ae81a7401e7d1f96be7ac0757e7a99f8de7a8c4dbe768ec66e767b3eae704dad0e65e68b6e5b3c075e588234fe5398056e41be055e3fe1362e3a6d338e3805f3fe34217c4e32a30ebe3157cc8e2bd823fe2ae2dede2a71c50e2a4813ae18e8dece18af533e15be786e10e99b1e0ed13e1e0a272b6e08cdeb4e05d2cebe0530d16e01141addf9518d8df4548b4df3e4717df295f8cdec3d910dea1a886de069cccdda7ca24dd4248efdc4a3bd8dc2b1645dbe3ace8dbd7c590
  | 6, 15 => 0xfed2a6f2feaaaf92fea8a6c2fe1c03edfe11ef7efdc970c5fd98077dfd1ce449fc8ff7dbfb7065a6fb6e45bff99952ecf97cee42f9070b91f8ce2a07f7cd0cc3f77cc70ff7726c68f74c949ff74b0d6af6de033af6c177d0f673878df630e75af5d78a13f50faf21f507db61f4c06d23f432c101f3988693f3284a41f3203ed4f2fa2e40f2affc07f25bdc11f25bafb9f2192581f1f6347ef1d26badf1b9dc37f1b5900ef0dd1021f02cf6c9f0295605f00641c6efe8d7c9efe1ee1cef524c03ef3d31eaef2f55ccef1d3e5feef51199eeef0306edda6addedc35eabeda255a1ed4f6599ed0a36efeca62c8eeca03eb3ec96d591ec8bd5b7ec428274ec40f23a
  | 6, 16 => 0xffd73b1dff942431ff64e739ff43fe7aff3d272fff3a5160ff1e92ddff1bcd52fefe2cf3
  | 7, 0 => 0x7944ffa07778738076b1da607689f9506efe27e06e6a5af06e0b53e06cb4f90069ee059069311150648ba3e06477c68062a64c9061b55f70606bd6e054191a1053ecb6c0534e27e052a474c051def140508f76c04c9cdcd04c9485504b838b304b758f40448e2bc03d63cb303ab2eb5039d8bc8039ca40c0393a405038ed979038c13ee03688d6502e3c52702dd727602c3a51a02bc342702a5da07029cf2ff02884e510285c8da0241e29602308880021f21580210f54d01e7b0e201d9bbc601c8edaf01c1d4af01c0a2e701a020d901626240014b17eb0145ee0800faa88400d8376400bd337000b9ea4b008cadbf007c50790061072c0035752d0026efe0
  | 7, 1 => 0xe7231730e393a150debac260da8d0900d6683470d4eb07c0d4d055b0cff68d80ce5b7c40c8712ea0c7697f70c703de10c52c6710c52304c0c18f2de0c18ba750c0222b40bffd5c00be626c50bcbc8620b9faaee0b840eb90b802fe30b7defd80b6f40850b4e86960b4507a70b37ca880b36d09d0b35b8ad0b2b8db80b1cf3e20aef37990aec1de60ac65b250a91bd830a8910280a885b390a61ec200a5779500a3338700a15f3e709fcc31209e8b8d709a901a90998f671098f4acd09717e68095079ec0940c292090bc3260908571508ff05a508d7ea3a08b20ca808aec6690891d3ec08809e490846faa10827c1c5082364b407c812d8079c6dbe079798d6
  | 7, 2 => 0x13ecef1313df42de13db80c413d5345f13cbfe0713ba68ce1394c5631385109f137d159a137367a5134bd769132b6a561320877213093ac912e3be4f12dfbd1b12d65d8612a578e812a19c3012885ca5126d91141265f565124b489e1234443f1220e4a11210122411ed677b11ec4a0911e7b8d411e19e1011dcad8f11cf79c411ca90d311b5688e119bc0bd119b4df51191ad5d118f859a11614ffe11523d8b114315eb112d69cb1129b4bb11191dab10fa400110d1c58610cbaac210856c4710315fad101631ce0fec53740fc78a690fa5401f0f9d2ef00f6354fd0f544ec70f4c529b0f00ef090ef334d10ee2c0970ee0f71e0ea00bde0e9bbe830e9ae28d
  | 7, 3 => 0x1bce40da1bbca6341baa94c31b8fdf631b6db82a1b072cbb1aefe2661ae187861ad32a771ad056141acd78dd1abab8251a7b5e1e1a4307a91a321dac1a05dbac19f6988819edad7f19bff799190d62d618ecd0c9188ddd5718879ead186ae17d18544b11184dc4d1182d10ee1815c0da17bf34b4179f56e0178e88c9177fd67d17650aec175808f016e0664516d9da4616d5435716c6989e169dd27e168e6279167f3364166259e6165ad6cc165248d91651f184163d2d17162a77ff1610978315e7beba15cdc5e315c6f8a815c215b015670eae153bfe36152e3375151fd902150d896314e9bf2214e04d8314c03f5f14a27132149703f314415da413f42cec
  | 7, 4 => 0x218f833b2182218f2175bda52174f911216f96e6212c02512116864820b904b820b3af6f20ae554020a9d5a3209df35c208cfc252086e9f0207ba2a3205bea2e204dcd23200418631ff036351fd811c61fcbfa8d1fc36eba1fb8a6361fa43fc11f8e29041f60509a1f3a81811f13ed181efd96b61efaa1a31ef8e0651eeae19e1ed15e401ec9a6f71ec773911e78be8a1e6fda161e6747a31e4bb9171e483a121e1359b71dffd69e1df8bd821de50b0d1dd69aee1db2a8401d79596f1d63285b1d172a851d1043301ced1ce61cd9d5571cd19f961caf01861cadccc41c9b82401c9097a41c8e841f1c71e4881c27c3031c1b4f211c0f84c21c0c404f1be0f111
  | 7, 5 => 0x267a268c2676b7c72673f23c26668a4326653d7e26566d8426401784263cde68263428a32608a2b82604191425fbf88525fb628a25f6fac725ea264325d99be225ca672f25c8bcd825c807b925be996725ba81a2250f809b2507996624dbb8c024d8077c24d2d63e24d1ae5b24b2ba812490f636248f15d7247d0fd3246cacb8241df10324115f1d23ec7f8923e6a35b23dea53123d66c0123cbd7ca239e6b4b238fa2e9238c1e28237f6d0823576d9f2303c0fb22e8322522cbbd5722c9928a227eed50227b48a9227764612271615e22508b89224850102238671a22272db3221789072203a0be2203053221bd9baf21b8a3e121af3d4421a61c892192358f
  | 7, 6 => 0x2ba14e5f2b92157d2b775dd72b6be6042b57f9062b4a4e572b03cfe62adb17f52ab129b72aafe87f2a994cca2a8749b32a6230c02a5c92ff2a529f2e2a2a827c2a23497e29ffda8d29f2bae429e3487529dbb78d29b8cb4329ada222299b36692992dce729804164295b615629529a61294bd3cc293ffe74293cc1c1293a71f92931c02929018c1128fb3b4428ea922228d8faf328c747de28a985ec289cf0c8289c02ca2891e9e22879f2b5285c4dd92856dfbd284d8d952829122c2822d25f27dc8a7c27daf61927cfa7ba27c49a3a27b7cc6d279ef905278b7ca527893e31278674e227848d53277ca5ed2763609f275e42542757fe68274327e327240e7a
  | 7, 7 => 0x3245dafa3233e70f3203985531fa49f931ebeeef31d1db6931c432ee31b1172131a30c97313a5c54311d50783117495c30fc9c9530cc821c30c1874830bb4465306c48763065364c300855543001560e2fda68312fce003c2fca71a22f9746aa2f8cd8d72f40f00d2f3f51972f36e0852f3605002f1457f32f0d14b62edc79862ed985482ec3067e2ea2529b2e4893422e3eee8a2e30869a2e2d98992e2c100c2e1b1a982e0e63d32dff58162de207d32dd1e7c02dcabd7e2db7a5782dade7902da88bcb2d920e5c2d8fa4172d6d37de2d4f0c542cd3970b2cbc7aba2cbbca5a2cb24ee02c46766c2c1954252bf013192be83dee2bba257a2bb31bf82ba56a5f
  | 7, 8 => 0x3b03a9783af7f12a3a6dfa2b3a3594ac3a15bdcf3a12801f3a0ddb393a04e49639c3ebeb39ab11f439a480be3976a0a939732b503969f3d6395d73d2393cb7cb3927368d3904278738d1d5df38b4604b386169bc3844886a37fb6b5037e5da1437c37a0f37878bda3783701d373c43c53730aaf536ee023836ae235836a54b32367e9fd2366f70bd365c1b033652973f364a85543633f71235bd0c753582d5673580e82b352a87163524f8263506e00b34f43fd534ee810e34dbcbf634c7b03434c2984734c1eb7a34b1ebf234b07cb83433f148340361eb33c70d4133c571b833aaa627339b81943352c39633153461328181fc327c845f326242f3325632be
  | 7, 9 => 0x40b572d74084be1e406ff8b6406732c940615e6b405c40e340438986403878c83ff90fc23fe2f8b73fd7371e3fa462ac3fa39e573f9cedd33f8f08e43f7e665d3f67d1eb3f66c3a93f61959f3f4384b93ed82e5f3ecaee313ec2225c3e9267dd3e59480b3e5784fc3e47ef593e4151ca3e2400eb3e1509da3e14c40d3e0109173df1af803db910c83da6c0433d8a41553d7ef9fb3d6d90453d4d10723d459d153d4349033d3fcc723d0b30453cd70c963c7756cb3c766e513c763adf3c7613233c5f2e903c2e3a943c19e0613c0990d83be0fc763bc325d83bb7bdcc3bae26813b8dcaae3b8770e43b801cbc3b523aaf3b4a39333b41eb9b3b3596cf3b28c4d6
  | 7, 10 => 0x485aadf048471d16483fac194803ee5847f4ffc147e3e39a47bfe51347aa70d0478b049c4776b23b47555d4e472b46ac4723bd6146ec3db946a7880d4685813f46343317462bf693462bb237461e97fb45f9c48845f2406645791cda4563981445553f884551b885454b59c2453e4e0444e90a1544da728f44acb68144a83e89448c9cec4483c76c4482dbe744607cb8446036eb444e344d443b71ab44376a15440e2e5c43f6006e43c44e0143865724434e2aa443442cca431c0f57429820a94286ca784274894542549c7242482ee8421ddd7141fd432741eaaf0b41e127b141dca50e41c1df4a41add908417fc0944173eeaf412fd0714128b85840fe280f
  | 7, 11 => 0x4fecd8164fd24aa64f794c924f30de944f2f8ef04f2366ae4ef1aff64ec9c2a14e6507c84e4a033f4dd8066a4db3d8414d745a754d599d444d5727714d2bcbe84cec7a084cdeec904cd089404cbf4ce24cbb127f4cafc42b4ca055284c940c4e4c84b7a04c4da15a4c1f5fb94bea8d404be803844be2eb4c4bb054c54b96cca04b78277d4b5a72b04b526d134b49022a4b0b215c4af7ca634ab3b23d4aa191504aa167104a77870c4a4c44124a43093d4a1511f04a0ee07149dd75b749d0cf3749c3820049a8dea7498c6bec497b7dc2496638ed49597aea494dc8ea494a500e493db084493c1125492d7257491384b748f03d5148d7f3d048a6f855485b9b8f
  | 7, 12 => 0x55cf124055beaadc55a41e6f5596417f555b6abc553e7d385510b39e5506e36754ff352254ff0d6654f0ea9854ef06435498acb3549851f05497707f54789e8f5476faa35462dc16545a9bac54323c225422d80d541c01f05410e65d53da5f2753b8979f53b74a9a53b26fec53877f18537e628e536a91e2533a1fd55302960f52f635d452de27e452b978cc52ab4345529eb812529265b75283bea75270df81525c07005259417552411d3d521abe4551f7152151f3d5ae51d1fa4751cf51f151b27c0b515f6346515c6a365156c23f5132601451234980510786b550f773b750e3cf25509bc787508cb812504b4d28503ffe965033f4515025c54b4ff41704
  | 7, 13 => 0x5c5e381e5c2afb815c16ec3d5c13b8715bf9ce315be9bf4c5bc1c96e5bb5aa935b7e98335b6d81d35b50d13e5b4549cd5b2f385c5b2601d15b21f82e5b0e71645ac05dc05aa9b1995a9d9cf05a9ac02b5a91c5055a68e39e5a55f5c85a518d535a438bfd5a3f1ea55a25d2055a15e14d59fde2ca59e6eac659df87b459b96e7759a76ea15973576b596e5c37593190ac5922ea865913de8958ecde9d58cf9cea58b6388d585f81d5581c756d580b66e458024fba57d83f5857bbc0105785f1eb5756bf365746a60f57105f875705487256f8a74456e49f1156cf2e8f56be6d8f56b5173b56b3893556832d6156764bea5612c54055eca32755deb7e255de241e
  | 7, 14 => 0x63d7187c63abe7b763a10d95637b8abd6359ddcd63522ea46324fa49630a18df62fa3f29627dd0fd6279d8166275a1f86219dbb5620cfb8261a49db961824b9e613cf9a561200dca610723526105ed1760e431f660b0a06660927ba86073d7436062c174603d677f601d7ba960171ebd600c5bfc5fe289355fd6dc105fbf91bb5fbe80c75f4ccf1d5ed32edf5ec9502f5ea340ce5e7a70745e2696f05e0547335e0501665dfd2e695ddeed875ddd122b5dca229c5da366f15d8b50955d8657255d7c42285d71d1135d5dca445d42b5bc5d2a089a5d2251fb5d2039a05cf5910d5cdc6b8f5cbea6015ca815a85c911fb65c8a03075c72d98b5c6f06355c5f392f
  | 7, 15 => 0x6b47c2456b2975c86b12ba756b0f69a26af397156ae643c26ac6aa1c6ac05b686abfb9166a9942516a7ae5b86a7750716a5d6d8d6a4092026a3f64176a24b6106a09992e69dc7ee569da8a6469d17f0b6989a0f6698375266938c5786937a9b768fdd11e68c9207468c8312968b495f2689985f4689745af687ffb5a687cc8ad680d38bc67e462e867dfa94067d0742167ba188f678cc44f67886c836770f194676ab943675f9fad66e9484066b53a3f66adc6b4669ef612669d7bca669225b2666162a1664e8db9662ab7876602d47966028f3c65fb578f65f834e665919b1e653b971b64e7d4c564d6b0c464cfb056643aed9763f73ea163e6d86863e67dd5
  | 7, 16 => 0x71ee1d6671caea7771b9222871aa5a76718f5416714dd095713c407e712365617114574c710b40f270ff6b9a70f2bb8470e76e8670e0224b70dfdc7e70d40c7e709b34bc708c04e07063380a705eacfd70217280700816366fe5dabf6fe36aab6fc74e8e6fbc41e66fb0790f6f3d2ef96f14064c6f0d31046ee4cd1b6ee49ddb6edb41df6ed9ebf36ed18d1b6ec573236e93a4626e6c0d696e6463096e43f5286e295eb96e2827466e0351376dff6f096dee6d9f6dd475796dc9e4816d42b3ee6d2c29ab6cfe579d6cf2dada6cf2899a6cec92016c895a616c8448876c30ddd46c0ef7276bfb4b7e6b9f19b56b956cd36b86da486b7f01cc6b72a6146b5c883c
  | 7, 17 => 0x77f6ef0277f5cd5477ebec5c779a698277967ecd77919002776d562d775bb9297759e1837756b3d077353d237730596e772f27b1770294bf76feaf8876fbec0476f2570576cf6a3a76cb073e76aa4bf876a42ad476a18abe769aab27768628ac766d6d307664c19b763e86c5762e75cc761b0032760bd1247603029975b65fd3758df98c75517b827516bf667514a64774ffc07c74c41937746f70fc746f14e67468dbe8743ee0ce7415c86473ae25e973a42e1673a2ad45738713bb73803e2a736600f473631c9173348dae7332ee9472d6cc9f72cd55e772bce2ca72b66a12729972dc726879007263c3e37257032272562a0c724ed3ca721de690721be5d9
  | 7, 18 => 0x7ec36c387e8f65687e8830077e6a34f27e5bbcb07e5ac8fb7e1cc0b37d996a0c7d8cc7717d89fc987d7f39fa7d78da657d4e079d7d475ee27d2177ed7d1f84c27d1b6d1a7d1437bf7cfc958b7cd8d37e7c8e66227c8bd1457c6316e47c35fc257c0960437bf58cb67bd4fcb57ba30c417b92d5907b7562417b4e4f277b4e07a07b3f20127b35e3317b303ff87b286e4b7b2246947b205a2c7b1d5f0e7b0f8c157a9af9cf7a64ef557a4dbe1a7a3c272f7a1ed5ca79f6d08479f31e18799459167982b67379802c0d797f781b795538f8794318fc792b006d78d1f4b478cfeaa478bfda4378af36c178a679a97895210d78860f82787a557c786ac26e78167233
  | 7, 19 => 0x842f58ea842ce84784219e82841b1ca4841918848411c8bc840eb8c683f37ebe83e2b03383b3d10983af9dc383ae5f9e83a36f53836a57f883420aeb833e1322832d9fb4832734518321d07083089a6582f8a7a782f8317e82e46cf482d63bc382aa160b829bc4ac827fdacf82729e028266625e82649a20823ae793821fc4888211b84281e3624e81bf0b0b81aa4a178168d1ec816145a28159c9f08142ead8813abf1b812eddf9812d36fe8117643680d89b0680b0623380980f6f807d561d806149548055fccb804fcc11804e43567ffa9d427f6e81b97f6653577f63ac617f61f45d7f34ac6f7f16c98d7f0d5c5f7efe8b0a7ef0b9af7eeebb767ee2ae6c
  | 7, 20 => 0x8aba84428a93a1ca8a543bd989fc154189f3052f89e0e4fd89dd6fd789d827e9897912928977fe13896d434e8951777288eb1ddf88ddddb188dc4f8288c3331f88bb8eed88856b3a881bae0988100a5d880cee8687f7e5ee87de59af87bd0df2876f01b1876543ae872572fa8717529286f8dd9a86f6180f86e9adc286e638ab86d2dcde86cc72ee86c9ad6386a5779886a47f5d8698f625868b2fe3868ac88b8687d549867d885d86721e10864f6fe98645f25586117be185fcbcd385caad4c85b6d66785ad787d85927dc0857a9b80854bebae8549889384c8866884a63bd984a2a9738496e31e84948c63848f9194848b0e3d847892e484518e92844e15b2
  | 7, 21 => 0x9004c8ca8f9cdb348f967dc68f89be728f7a7b728f71a4c18f7116658f4736618f203fe48f0fd9888f0c51aa8e51afca8e4e612b8e1d882c8e1bccad8e0bc07a8df00f598def5db18de891008dd132278dc931fe8dc0fb368dc0145e8dbf47778d86b0a18d817df48d5841f38d4c72af8d44168d8d38fc838d32f1478d31ab898d2c73ce8d142ba28d0e7f518d0962348d03730c8d01ff228cc4c84d8ca089dc8c8f94688c692abc8c5bedf68c4661908c3351a28c1c911a8c0003358bf5056b8befe1b18bee0bd78be79df08bd8affb8bbf66068bbd28898ba4d5568b48ecfb8b34b7658b26a4c38b1ba26e8b09f57a8b05909f8b00c48f8adf24788ac96ee1
  | 7, 22 => 0x96dbb83896cea20b96cc2a1996c38503966ae86f965f42d8965daa899659883f960ed42695d7360a959d0096957fab2195738f3a955aa24e954ffe07951c9cb2950e478c9506cb2f94e3145094c1eb0d94bbd04994b4569094b35c5a94ac6da7944781f6943b823794217deb9408121693ff3e4593e5cbe993b4f316939971f6937bc7e49334d6a19331cd6c92e1083492e0b0df928371ed927a71d19254013c9248a43491f6d31a91d10b0191c827d091bb27d091a1805b919a97cf91945fd99172b72491519451913fc5b29113a2ba9110daea90fc68cc90fb7e4b90f0952e90a0414b90716d3c9066cae390660a749045b6789031877b901edd429013cffa
  | 7, 23 => 0x9cf785229ce8a42b9cb401d59ca0039b9c59db959c44ea4b9bab27c59b8fb2109b680f909b534a2b9b0d9c679afabf3e9ae143e99a8e5a319a8db0ae9a8d30b19a82171b9a79d5be9a5d01ff9a552cae9a53094c9a3e72399a1405de9a0adbb499ffa31e99f0740999ed0e1c99d39a8b99c2e0bf99a7df6a9997dd09998ff0809964da9a99605ef1995eda82992c23bd991dcefd991a769d98f6b6c898d1428798b731ef98aa0e7c98a11a6e989affaa9886f9ef9876011e9873dad298318004981f8bc497bfb08e97b87b5b97a7e28097979627979656a29765e9559757d6ef9749778097467504973c4c07972ba97397258909971b8fdd9705111196ec295d
  | 7, 24 => 0xa34ec3d0a32a8da4a323c780a31ddd0da3120dc9a30a8dd4a2ff69a9a2d4f688a2d4b0bba2ca54bba2c6791ca257c8cfa23c6f93a23591f7a2323327a1d88848a1af4b50a17419bfa170f135a16a781ba147638ea13492f3a11fb591a11e80c9a0dff563a0d8e4b1a0c97d86a0893b6aa07a6f98a02cd5eda020cf0ba01da0619f9ed0dc9f8954a89f73db939f6954d89f473ef19f3571869f2e7a269f017de09f0120089ef5815a9ef135449ee672889ebda5b29ebae6bd9eb668fa9ea443139e7e74ea9e6d2d9b9e6b8d929e4b06549e28e6169e1e2fe69e0e98239e03b86c9dede79d9dd0b2869dbfc3e49d94ea5e9d2c109c9d1299bd9d0baa739d0b531e
  | 7, 25 => 0xa9efc862a9cdad30a9cc75e1a9c70475a9c19100a9430d46a92d2baba92d13a9a92cf8e1a8dc3fafa8d1e28da84fa4dfa84a0719a82e5aaba7e6b861a7bcc1fba78f31a8a76d6ab2a76b286fa75efc19a71a47eba6f4aca9a6f165d1a6daaecca6d67604a6b712faa6a8f0bfa6a2b598a699e0a7a68e99e8a67bea5ba6524194a638dc61a626a7f1a620dd3fa616e4bfa611727ba5efbd1fa5e60416a5cb811ca586cc79a5631d2ba5560739a53e5d47a52edc54a5151a39a500c3e0a4d55030a4b191baa47572e7a46037bda44f2b4aa417fd8ca4115710a400d09ea3ff13cfa3f21ffaa3d65963a3d1e73ea3c6529da39daa41a39b1c5ea38b0130a385af78
  | 7, 26 => 0xb0040d53aff6235bafdf39f1af9e39efaf8841d1af5c0aa0af4ca8e9af24759caf104157aedc33f9ae66b588ae609ac4ae42d19aae429fcbae322b3fae1cc239ae0157b3adf88a58adecdff4adeaa89dade8777fade04cb2adc0bf04adadf1bbadab6a14ada54cd5ad97e07ead8b5bf0ad3007c6ad0468fbacf5c393acbd1471ac9d4b7eac942925ac80bdd1ac65e7a8ac6165cdac5bd2c7ac5930fdac393ab1ac2ccb35ac16f3faac04fcddaba36734aba17a17ab956027ab951a5aab8d39dcab7fb32bab51ddd3ab4a57d0ab40e85fab392a54ab3111f6ab2b35feab1e6490aaf7b587aaec41d9aabce0f0aaa477dfaa5056b2aa36fc99aa1d5a1caa0b4670
  | 7, 27 => 0xb75b6273b739b4d9b725aa10b71603e4b6fcb986b6d0dfbbb6a35d6db6608a90b6584a1db6456f25b6453b97b5f8b825b5f03dbbb5ece8e1b5d55140b5d0df42b5c738d6b5c72fceb5ae0107b5a4d64fb5a3bbd3b55bb435b54488cab532e75fb50cda0bb4f05d68b4ec3c8db4acccbbb4ac0da2b48a66c7b47a15a8b430c5d5b4098ec8b3e0c6e7b3a34628b363f10bb34a013ab335e757b2eb96a9b2d0ee38b2cbb00fb2b0923cb2ab3aa7b29efa65b28623cfb2754e97b253f4acb24ac5edb2115aa0b1aaa775b1935d20b17d4069b17be717b16a8b51b150aad5b125e16cb0c05a58b0b93c27b0b75cd8b096b845b0853f51b05ddf64b044a1abb00e470f
  | 7, 28 => 0xbf071140bedf9ff7bed35d5dbe70644dbe14056cbdf350febdc78934bdb777b3bda6d551bd8f8998bd7b3ee4bd51e54fbd482c64bd34167abcd248e1bcb82618bc9a7581bc53f60abc42ac35bbe8989fbbe2090bbbd24414bbc864ccbba7e2a8bb9e36b6bb8d5eefbb7b8236bb30c93fbb144307bb0557aabafdfc0cbaf5f67dbae0d912bace1b3bbabe8c3abaa2c51ebaa18680baa00935ba97ccefba1a5619b9fc4fa0b9d3c315b9b1511cb9ada751b9a4f6d3b966b376b9509c4ab94cd0e8b93fae28b9388b3db8f93c85b89a4bd5b88b3d03b85cbcd7b84bc6d0b8328c42b829badab7fe05cdb7d0aaf6b7d04792b7c8b347b7b5fe2fb7ae08a2b78d3159
  | 7, 29 => 0xc4083ae5c3ec82f8c3e9993ec3e25d53c3ba0607c3a6e476c39e6c5bc39b3570c3931b8dc345d5f9c33e592bc3246cf4c31dbbbfc313fc70c30144a4c2dee86bc2938dd3c25696b2c24e5a2fc248e519c244f79fc21db6f2c219e298c2043e02c1ff50b4c1d7e97bc1864a7fc18604b2c17e92afc15ab574c14190a0c13b75dcc138de42c1342807c132c639c12b4a28c1275bc5c1206a73c1122da3c10ff2eac0f31e4bc0c99b53c0c1e7abc0bb27cac0b3447cc0ad224fc0979772c06a3f94c047c27ec029304abfe9d392bfe2099ebfb78c9abf96f89dbf7ad17dbf6e1062bf6c937fbf5f408abf55ebf3bf3fd4d6bf3f0888bf16cc31bf127549bf0ab204
  | 7, 30 => 0xca4e20e1ca3efc4eca148ff1ca0578e5c9f3fa85c9e265edc9dbe0cfc9b8d592c9817139c974ab1ac96dabebc963a642c95abd92c909674cc8cc729fc8bc9a67c8af9a56c871f6cbc861f688c83d4fd1c813aa97c7e7b523c7e6de3bc7d6f5bac78689bec76058dbc75404f1c730266bc7211be5c7185bc7c715877cc6f4f36dc6b66a53c69ba01fc67ed741c660c04bc61e73d1c61b2b47c5fce653c5e5c489c5d447b1c5bbbe75c5abc950c5a24412c59b4121c59affd8c579d2b2c5469705c5464492c537b917c53154c8c5134f11c4dc9ef2c4d737dbc4d5dc71c4a1cf13c4a11116c492adb3c490a242c47e3942c47709d4c4497720c42598aac4198dc8
  | 7, 31 => 0xd1d9204fd1b12bfdd16d7dc2d15ac8aad140e82ed140a754d126e5d9d124ce39d120e6c4d0e8f49cd0e5cc5ed0e5aa67d0d19668d0ced0ddd0c0fb7dd0563805d04e8caed045cd86d02fd559d013b748cfcce651cfb91ec9cf8e34becf40c71fcf007eb0cec838b8cebd4ff2ce980190ce860bb7ce85770ace21b9b5ce143b7dcdee3e2acde4a846cdd53e1bcdd1fc9ccdc1954ecdb9d1e7cd964610cd886acdcd7b9949cd2dcdf1cd2671d1cd224311cd19a312ccbd058bccb0237dccaba200cc8c7936cc88d239cc6b54afcc669e25cc496e56cc493475cc2b7762cc0d5595cb82671bcb7526edcb66181bcb308965cb214f4fcb10e67ecae227fcca5cb037
  | 7, 32 => 0xd79fc674d786c149d77d77a0d776dbbbd755e02bd74b9fccd73a597fd739dc77d7377236d723b091d71006a7d70c6e5bd6ecf6dfd6e6c563d6dc6f81d6cee20ad6cdde00d69cffafd68ad725d675aa21d670a0d3d66adc9dd66a4724d63069a2d62da417d6159a45d5fe0f03d5f63ab4d5d8c46bd5aab7c9d58d2b10d582a74bd544f7e8d54000eed4eb6a13d4ac1b9bd4a41cafd49d8724d48e1c56d46da0e1d45cea96d4550fcad43ee6d4d42dbc0fd40d082cd3eace02d3c7b23dd3beedddd39c51fed39c40ead3984e2ad3885ee8d321735fd2c8d0b7d2c617f7d2bf91f9d27a56d6d275bea4d240b5b8d2239776d21b2731d202a09cd1f036bad1e01d20
  | 7, 33 => 0xdd1950dedd191330dce9a11cdcc2863adcc12330dcc11cffdc8ee90edc40dd8fdc3351e5dc2f9540dc198727dbef145fdbc2816ddbbbd8b2dbb49797dbb46fdbdbb380bfdba99926db5ed6a3db57c61adb4036e2db31edb9db2d59dedb2656a1dae8fa02dad63e3adab1d0d2dab1787ddaa84752da83980bda78f9f4da706628da2b0fa7da17b84ada0b0183d9ec8cf9d9caaaf8d99397fcd98405e5d972d370d96da4bdd9541a87d951f17bd94f2bf0d8c49050d8b3a6c1d8a943e7d896998dd889e4bdd88220ead84cc917d83d9c09d838efc3d825779ad823e535d8233b4ed8211faad818a4a0d7e9df34d7c0e84fd7bdf7b7d7b888aed7b762f6d7b0b789
  | 7, 34 => 0xe3ae8bf7e3aa4360e3873068e37b7936e36cade1e330be7de32084a6e31ab5a9e2f11c14e2dbfd61e2d27f00e2a5312be293de15e28e07fae2713d1ae2446f84e22c6feae2279065e1e899f6e1db59c8e19c86b9e17f25fde172a024e15be786e14ed034e12bb335e11b01c6e119059ee0f8803fe0efbecce0d06929e0cf0ae9e0a04c60e06c77bfe02fe6a6e02ea024e0277a65e01c9ac7dfe41a30dfdf8bdfdfdd4bbcdf8a22f0df7cdfd0df6f9a27df565032df358e02df2ab0c3df1ac800de8b973fde50faa1de495e59de471fb8de1a2cf5de1622acde0c226bde096a95ddd5b523dda7b50cdd99ddf7dd8c6fafdd87a3d8dd7ee344dd455094dd213b03
  | 7, 35 => 0xea5ac554ea267ae4e9f0726be9ecc5f3e9d2a346e9cd6afbe9c7d1f7e96eb876e9614a7ae95de944e92f0392e91819bce8bdf12de89db55be8975068e8555ecde83f33b2e824142ae81b4a50e80c1189e807e96de7ed8c62e7e545a2e7e1bd1ee7df2950e7962871e776c717e772088ce74bdd42e7151fd0e6fb93abe6f61e3be6aebda8e69350a7e66c3f8ae668c321e604c103e5fdd998e5e5d6b4e5d3c32de5d309aae592816be5661d35e54fd431e523c675e4fa7372e4f43369e4ae3a4ae49b3e57e48cc53ee48b1455e485ba91e482eb0ce4802607e47c4251e44b8c35e44924d3e44858dae435a3c2e3f0f065e3dca0a4e3d9d697e3c0d0a5e3b08f7c
  | 7, 36 => 0xf170cccdf1378f9cf115c86cf0fa7973f0ec4dbef0ca90eaf0b3f493f0b138d6f0adf601f0a226bdf0980234f040f900f008d9a9effca145efd50b66ef9d6152ef2bee39eee2d643eec41471eeaaa534eeaa9cb3ee9d5c85ee5ea42fee587d50ee48f986edff08a2ede3cc74edc280a3edb4ffc6edb1d2a7edaa811fed853575ed784389ed36b700ed1e88abed0e748aed0991efecc76e41ecc76811ecb0f16cec96d591ec8630b2ec85960aec4e636dec48cf8fec319ce4ebdb1f48ebc4faa1eba62559eb8a2c20eb7388ebeb50b2f4eb4dbf57eb477ce2eb27efb9eb1cbbc8eb1ba777eaf44f31ead661aceab89a10eab87239eab46117eaafa8c7ea72a264
  | 7, 37 => 0xf5a78820f59c2682f590aed7f59009adf5506818f54c1832f53df61cf53c2b1cf53ae9b1f5353541f51b9b1bf510cbeff4f981c9f4f61812f4d944e9f4d3bca8f4cee2faf4c4b163f4ba130ef4b52652f494a606f48dc47df47c8197f4668ef8f44aa8f3f42e624af4162c1df40ddffff3f424f1f3d24e53f3d037ebf3c3f0e4f3ba0ee0f3aef48ff3a0b23af38ac399f3667e36f343574af342bbfbf33664ddf3304a19f32aeefaf3288bb9f2fc3cbbf2f380f6f2e64f6cf2d95ea7f2cf0fadf2b0ac2df2affc07f2a5904bf29d48ebf2840f3ff26323a3f25cf699f25c0211f2536c16f25253aef2366f09f234ecb7f22a0267f21c923ff1d41850f180fe26
  | 7, 38 => 0xfaffa50dfafe024efafd0f78fafc7260faf3cfb5faebec65facbcf63faa3dbfefaa06856fa7c244efa73d564fa72eb9afa6d2ca9fa51a22ff9fb3edcf9edf692f9deadd5f9dc8960f9a04097f99952ecf986b781f97bbcf7f9573119f93ef3d4f926833ff91d257df906bdb1f8e643b8f8e4b3acf8d54773f8c94348f85763bff8230059f7ea53a7f7c38884f7bb82e7f7b651eef7af1987f7ae3510f7a0f4e2f7a09d8df79e4b70f7716dc5f76e4c96f76bee8ef766e720f7481018f72cb833f702fcf0f6e335e7f6c177d0f6be1b59f6ba9977f6b5523af6ad9525f6851e78f665e77af6620b80f64e6eebf6316362f5f1064ff5ef30d3f5d1d857f5aa601d
  | 7, 39 => 0xffb09ff9ff9b55d6ff8e117aff68985bff3fcb85ff07b797feff169ffefe2cf3fef49eacfee120e7fe8e9fb3fe8323fafe50734cfe204b9ffdf80596fd9c6aa0fd942647fd5d2f32fd5c31f4fd5aec58fd3b8b21fd31deb4fd1e2335fcce3241fcb48e90fc792c06fc6db308fc6a6169fc5978d2fc38c45cfc1d4b35fc098cb2fc09642efbf6ce7cfbf0b3b8fb9fd784fb7d7ad1fb7065a6fb44f4a7fb3400ebfb16ef62fb0291e7fb028d24
  | 8, 0 => 0x12034bf411f56dd811aa665d1134d98b1133706110fb98ac10cf47f7100673930fd78a7a0f6354fd0f4b63b70f3fa5900edacd9f0ebc67fb0dcb36fc0dadfa5a0da60f790d1f0d050ca67d530c96cc030c7be21b0c6477820c0d30c80bfe0a830b0c56a20b0609310adca4e30abeb7b10ab35a530a944c7d0a7c280e0a7084620a6e173a0a4627ff0a39349c0a332f510a1fa6d609b19a3509362f25090539cd089092cb0833f081077fc41e07778738074f616d072f7f9a0706b2c405133d1404f0cf2c0455b239039fa6b50335e21d030b9f2e02c61e3b02b2e7c0029f3d0302364b0c0207384501dbcf08015fae6701203cb5011ae94c00e40cbc0028e6e6
  | 8, 1 => 0x264ef7d72629e4ba2603f20d25c7729b252c39f925050bbd24bbdf59247c3e7f23d66c0123d4433c23c8f7f123511c7e2337f35b22cbe4a5224ab5592192b39b211ed87820e76f1520d44a15209f67772073dbac1f6c42e51f598dcd1f233dd11eb998df1d6cc1251d48f2521cf51ab41bff427b1bfa5e071b7a5e6c1b2e88f71b2c93f61afe2ed51ac0a6871a8a871e19adf713198c7073191da05119056fde18f6971718d249fc17d0b1b8179e925316a9a7d6168f19c11674c53815c9f8f41566e6f2152eeb8e1526407d1472a59a13f1825713e03d4013d5d67113b9b299139e092c1398ef5013741cbf13525e141306919e12afea60127e084312125046
  | 8, 2 => 0x33fa8a6f33c6600133af252d3380ffa732d3b478326090e2322fe9df321af59831e4c1ee31b98c5b31b1172131a90883316461b0315b8c383157935130f8a76830ef0df92f407caf2efb36e42ed6cecf2ecb0af82eb4e17b2e8161812e1d54c32de250752dc2dfc42d964cd22d8fa4172d85324f2d616a342d0125432c76797b2c6d94d32c6412602c54b4db2c07c3d52b7606152b6edaf12b61d0852b57d14a2b1fd4852adb030f2a4383fa2a23fcd82a134ad92a03bd0c29cf964b299e18fb2993b03c298482ee28f77bf628e43b1e28d33cda285ea28a283e12892835eea327fb74ab27b71d74279ef9052788a41f277001772739bf7127335ae826bb1858
  | 8, 3 => 0x450a30424504157e44cc331244a1f9124483c76c4464ac9d43a7e3b5431145a442f46acb4273a13c426ce242423aaae842315488422334834210a9cf41dca50e41ce8a6741a5e61041579f7d41533fe14129e34b4127055140cb0052407127ea404bf1994005044c3fb6052e3f3c68383f2f8ff33f236fb03f22939f3ea9d6383e8e344a3e70b6583e5686343e26646d3dc259163d4653de3c44578e3bef7fd43b6409d33b6203c23ac240543ab903833a909cad3a4adc8f3a292a3239c157c739b9f0063969f3d63958a0f3394fb8b437db8c59378e462f37839df337599ab236b8da2f3665029135a63ddb357b3705351f28e73517af4534ee810e340a2dc3
  | 8, 4 => 0x5a3189ca5a04d7e259e10fc75985c23758d9d41758afec955843cc14583fe4dd57fe302e57b36da45709eed657071c3856cab36256bc14ea55802c59555817c955432b3054faa4b65497707f549491a253e616ec53af9a6d536d36bc52d9dbb3528778155259d3f651e8ca4851b693ab5184b1504ff417044fb656414f3dc68f4f2eb7bd4ef8d9b44ee79c974eca5aec4eaf31d84e456e254d654bd94d625a1e4d1f0d0a4bb054c54b7de2204b4f885c4974c047497468f2493fdda948c49ed048812873485d335648262bfc47fa03ff47aa8650479eb2bf4763d5124747e7a84732c7a147311ff74729fcca46a7880d467d24f346710d20465f838145c7f056
  | 8, 5 => 0x69a020e96990f2506905f1de68cac9576810f87c67fe436467e462e867c383356718f76466a00faf669636966633c4bb661c891c65a9e55465a3f96a659bd6d4657e3cb164f452d764bf70396439c0ca641f140363c0dad363457f7262ece91062e4a824623d59bb61ea5a3f61c4ca0961705634615fcb7161437d3a610435b360de9ed75ffebdc45ed814615ec4e5225e7a70745e46c38d5e10b92b5dfdfb1f5dd3a1255d2578a05d2251fb5d220a4f5d17cb925cf92bd15cd9d4965ccd19515c99a7b05c84385a5c5f392f5bf1e6dd5be9bf4c5b79572b5b4549cd5b0a368f5b03cc9f5b0107145aaf22835aabb59f5aa50f235a9e160e5a85d80d5a659f51
  | 8, 6 => 0x79eac4a479e4cdcf7914b7d478f08c7778bbf1df789c2ad678684b4e78668a1477cf2def7761408c775fe21d76f5200b769239d8768099a476808453767fbeac7656ba3b75f5044775a3384475846a727546e97a7506df3b75001a6b74b531aa749a9120744b2fc674202eff741e5852741b9d7c73ff13d173f5bfea73f2d57473effae773e2a59b73d65445739aba4d737eae2a736600f472f0848b72de8bd97265fc27716e180b712eded37124643071219ea5709f29e0709007b36efb5b9c6e9f6f316e99fac66e6463096def1a866ddf391b6db13d6a6d7021b16d0443e06ccba2d86c9dac1a6c7230226c3fb0cc6c2af9786c21c35c6be756ea6ad2bbe8
  | 8, 7 => 0x87d44ae6878f7c00878bfb778754b390874219ae873a781286b12f5d86ae6631869920c38679d8ee866a8faf85d3cf8785618e7784a4eb0984554d618429fe2383f51b858379858d8335bccb8319792382af41db82912c5381a96b4a81825f16817a4a4981544ac58108163e80f8674380bf2f298096d1e380761e00805cdfa18059a252802e66107f4e6f717eb1fcf27e6dab6a7e29b6107dc3de7e7da9a8a77d8efbe07caee35a7cacc4a47c9d6db97c5cd0ed7c5b23ec7c5139427c35fc257bf5a68f7be224367be06ce07b71e4607b6994847b36ec387b34b1e67b2665c67a915ed17a7d51517a72d5957a4dbe1a7a4a86af7a32246e7a2aab2279eed83c
  | 8, 8 => 0x95b644f095a5e402959819669575775e94c2039894ba15be94964da3943c37c093ef512a93ed392e93b4f316936e5d7d9354b5ac92e0a5cc92b76c1d924c0e4492251e7692239134916cbbed913f15cc913ca0a89117501e90f3b9b090e1f93d909eb9969016997d8fd5b8278f9deae28f7e85b78f76f72b8f532f108f50254b8ed83cbc8ebfc4d98ebcff4e8e53f6198e51afca8e446f9c8dbb17a38d8d8c8c8d6ad0bf8d0962348cf9d90f8cf5db518ca131358c9532ee8c39ef2c8c11d1b58bfe1f158bf9ac1f8bd8affb8b44b64e8b313f378af104c38aebb8cd8addefd28a59084f8a4c211089e55ab8897f98c8888cc9de887fc317887d9a7e8836d176
  | 8, 9 => 0xaa913bfaaa8f5ebaaa3c91deaa0ea173a9c4022ca9167427a87d0737a86d7689a82ce72ba7e690a5a7b45779a7325707a707e295a6ca2c42a69ea38aa6132c8fa5efcd55a5979a20a5863b51a570bcdca54897d8a53e5d47a51d260fa4df4548a4b1058ea41dbc29a3bc95ada381d7eaa32a8da4a2bcd0bba2856c09a2801d8da250b03aa230c1eda22ad984a0cdf1f5a01ea3699fabd1cf9f796eda9f7083209d9b0b2d9d99e6009d88b8ae9d74f3089cf9dcd99c702a6a9b2729919a6fb1559a1ae87b99f3538199e605dd99563c299953801d992597cc98a02c339856c76d975d6505973ed5bb971b78fa971b0b0c96f806e596bfd52d961097e395f61702
  | 8, 10 => 0xbda79e73bd919daabca76cc7bc9a7581bc61b383bc2f8825bbec2fc5bb73ec4ebb57e24fbb314856bb004d94ba5dd02cba0d321fb9797ea2b91bb9acb917cd8fb91526ddb8a6039ab87c35b6b77b7096b5c96880b574d8fab54ee1f2b41962a2b4125d4eb3a73663b36f1e86b359fd8cb3491b5db3294770b2f97e81b2846bcbb270e6dfb21132e4b1c7f7b8b1b9b89cb1aaa775b1935d20b1902a73b1835a13b074c118afb0dd90afb0ccd5af262ccdaed3962eae42d19aae320383ae0204a9ad414d38acfa78fdacf5c393acb3705eac857047ac6a2aeaac65906aabd6dc81abd1ae2faba938e9aba72f48ab8d39dcab5143c1ab31a285aaf8f363aaab0016
  | 8, 11 => 0xcfe6bf07cf7e006acf1e1ca8cee80324cee4c0d7ce88a557ce791111ce2f4783cdfdc547cd8669b3cd75390ecd12eb77cbf8a2e1cbf453a8cb9ed109cb53f772cb0bf4d2caada87dca6f605dca68ec72ca5fb61aca4e20e1ca247a61c9819739c9723d2ac8f9ad78c87dfbd2c8755623c8200e9bc8056c20c7d6cdfec7b2b977c7a1eb60c74fc98cc749d4ecc6b13515c665ab70c57e8c6bc57678aac5535e2bc541960cc4fea445c4c3a943c397ce49c35c2706c30c1d85c2938dd3c267a10bc25b793ec24ca125c249bed2c23db30dc2054b3fc1c7c6d9c1905420c1666d39c0b1d38bc0847af0c007f3c7bf932072bf604b5fbf344d4bbe3cff8dbdadf2e6
  | 8, 12 => 0xe4c3df4fe3e7eb29e3db6be9e3d8d44fe2699555e25122e0e1b418c1e17f6a1ee144e1cae11b01c6e06f6898e02ff8c6dffc3c88dff6d8e6dfdf8bdfdfdc66f4df80c0bcdf7e4a35df632782df3041e7deea97d0de635fcdde2301cdde1a2cf5dd4e61d9dd2676c2dc400327dbfc84aadbced63cdb6181a4db22e5a3db194a79db1011a3dadfddefdab1a916d9b0c9aad96314cbd8bf007fd866e599d85153c2d8233b4ed7575791d702bf77d6d774dfd64c5e49d621e117d60cd6cfd6069045d56e1b5dd4f91132d4f48d21d4289873d4029aa7d3803890d3261dd9d2e7ae7fd2cc32a8d289d360d2239776d220727dd1bae1c4d134612bd0c5d5bfcfe6e6c3
  | 8, 13 => 0xf4e5aef1f4c26ffbf4a8c1edf4a87c20f42ebc7ef42190f3f412b20ef3efffe7f3af6996f383df66f2b86089f29d48ebf2806609f2301733f1c13b9ff16dda4df1585dc2f1551f9cf0ec9208f0ca0198f0c94cbff09d6ea6f09436cef02010b5efa70086ef83ac5cee7ae469ee5c5056ee43f5cfedc89cd9edaebc5ded529dd5ed4cb68ced407379ed235708ec622596ec49cb77ec489f2bec02065ceb937f53eb6e52dfea7dd9e1ea5ac554ea35bd9ce9f35729e9b0e5b2e98d012ee90c618ae8b74285e8975068e857eb01e7b46f4be7ab016fe7489cb8e7484ecae6dd75bfe6c9add1e6b6c017e682d354e5e6e061e5d309aae56d3d5be5439b84e4ee52be
  | 8, 14 => 0xffdc5800ff6babe3ff4ee851ff42f187fea82cddfe1aa226fe02d276fdae81a5fd7c02acfd04dd5bfcfd74c7fc1715cdfbdf11d5fbd7cab9faea3f8cfa8ae9a3fa551912fa3b72c5fa15893bf9cf5244f9305a69f8213c27f81e769cf7c38884f7705476f6ba45b7f65a6128f60d202bf5d284e5f50052a3f4eb2b32
  | 9, 0 => 0xfb97cd91f98822def7e6f7f4f4ea3e47e0183b01dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956ead4d2290aa83b7faaa179779a11191f4904481bd7be7163e6aa615615e7a48b85c19f3644328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe41acd78dd19d937851467593812859ef0120d0f3e0a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000cc00cc0000000000ff00ff00ff00ff000000000000000000ffffffff00000000ffffffff00000000fffff8f0fffff8f00000000000000000fffff8f000000000fffff8f000000000ff000000ff000000ff000000ff000000cc00cc00cc00cc00cc00cc00cc00cc00ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffff00000000ff00aa0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff00aa00ff00aa000000000000000000fffff0f000000000fffff0f000000000ff00aa00ff000000ff000000ff000000ccccccccccccccccccccccccccccccccffff0000ffff0000ffff0000ffff0000f8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0
  | 0, 2 => 0xffff0000ffff0000cccc00000000000088888888888888888888888888888888ffffffff000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ffff0000ffff0000cc000000cc000000cccccccc00000000cccccccc00000000aa00aa00aa00aa00aa00aa00aa00aa00fffff0f0fffff0f00000000000000000
  | 0, 3 => 0xffff0000ff000000ffff0000ff000000cc008800cc008800cc008800cc008800aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaff00fa00ff00f000ff00fa00ff00f000cc008800ff00aa00cc008800ff00aa00ffffffff00000000ff00ff0000000000cccc8888cccc8888cccc8888cccc8888ffffaaaaffff0000ffff0000ffff0000
  | 0, 4 => 0xffffffffff00ff000000000000000000cc00cc0000000000cc00cc0000000000ff00aa00ff00aa00ff000000ff00000088008800880088008800880088008800ffff000000000000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00cc00cc000000000088888888000000008888888800000000
  | 0, 5 => 0xff00fa00ff00fa00ff00fa00ff00fa00fffffaf000000000fffffaf000000000fffff8f0fffff8f0fffff8f0fffff8f0fffff0f0fffff0f0fffff0f0fffff0f0ff00ff0000000000ff00ff0000000000ffffaaaaffffaaaa0000000000000000ff00ff00ff00ff00cc00cc00cc00cc00aa00aa00aa00aa000000000000000000
  | 0, 6 => 0xff00cc00ff00cc00cc00cc00cc00cc00ffff0000ffff00000000000000000000ff00ff00ff000000ff000000ff000000ff00aa00ff000000ff00aa00ff000000cccc8888cccc0000cccc8888cccc0000ffffffffff0000000000000000000000ff008800ff008800ff008800ff008800ffffffff00000000cccccccc00000000
  | 0, 7 => 0xff008800ff008800cc008800cc008800fffffafafffffafa0000000000000000fffffafa00000000fffffafa00000000ccccc8c800000000ccccc8c800000000cccc8800cccc8800cccc8800cccc8800ffffffff00000000cccc000000000000ffffffffffff00000000000000000000ffffffff00000000ffff000000000000
  | 0, 8 => 0xaaaaaaaaaaaaaaaa0000000000000000ff00f000ff00f000ff00f000ff00f000f8f0f8f0f0f0f0f0f8f0f8f0f0f0f0f0ffffffffffffffffcc00cc00cc00cc00faf0f8f0faf0f8f0f8f0f8f0f8f0f8f0aa00aa0000000000aa00aa0000000000fffffaf0fffffaf00000000000000000ffff0000ffff0000cccc0000cccc0000
  | 0, 9 => 0xfffffcfc00000000cccccccc00000000ff00aa0000000000ff00aa0000000000aaaaaaaa00000000aaaaaaaa00000000ff00aa00ff00aa00ff00aa00ff00aa00ffffffffff00aa000000000000000000ffff0000ffff0000ffff000000000000ff00aa00ff00aa00ff00aa00aa00aa00cccc888800000000cccc888800000000
  | 0, 10 => 0xcc00c800cc00c800cc00c800cc00c800ff000a00ff000a00ff000a00ff000a0000000f0f00000f0f00000f0f00000f0ffffffafafffff0f00000000000000000cccc0000cccc0000cccc0000cccc0000ff00fa00ff00fa00ff00f000ff00f000ccccc8c8ccccc8c8ccccc0c0ccccc0c0fffffafa000000000000000000000000
  | 0, 11 => 0xcccc8888cccc8888cccc888888888888cccc8888cccc8888cccc0000cccc0000cccc888888888888cccc888888888888cc008800ff00ff00cc008800ff00ff00f8f0f8f0faf0faf0f8f0f8f0faf0faf0cc00cc00ff00ff00cc00cc00ff00ff0000000000ffffffff00000000ffffffffccccc8c8ccccc0c0ccccc8c8ccccc0c0
  | 0, 12 => 0xccccc8c0ccccc8c0ccccc8c0ccccc8c0fffffafa00000000fffff0f000000000ffff0000ff000000ffff000000000000fffff8f800000000fffff8f800000000ccccc0c0ccccc0c0ccccc0c0ccccc0c0ff00cc00ff000000cc00cc0000000000ff00fc00ff00fc00cc00cc00cc00cc00fffff0f0000000000000000000000000
  | 0, 13 => 0xf0f0f0f0fffffffff0f0f0f0ffffffffffff0000ffcc0000ffff0000ffcc0000cccc880000000000cccc88000000000055555555555555555555555555555555ff00ff00ff000000ff00ff00ff00000000000000fffffffffffffffffffffffffffff8f8fffff8f80000000000000000ff00aa00ff00aa00ff00aa0000000000
  | 0, 14 => 0x8888888888888888cccccccccccccccccccccccccccccccccccccccc00000000cccccccccccccccccccc0000cccc0000fffff0f0f0f0f0f0fffff0f0f0f0f0f0cc33cc33cc33cc33cc33cc33cc33cc33cc888888cc888888cc888888cc8888880000ffff0000ffff0000ffff0000ffffffffaaaaffffaaaaffff0000ffff0000
  | 0, 15 => 0x33333333cccccccc33333333ccccccccffffccccffffccccffffccccffffccccaaaaaaaa000000000000000000000000ffffffffff000000ffffffffff000000ff00cc00ff00cc00ff00cc00ff00cc00ffff0000ff000000ff000000ff00000000ff55ff00ff55ff00ff55ff00ff55ffccccccccccccc0c0ccccccccccccc0c0
  | 1, 0 => 0xffffffff0000ffffffffffff33333333333333333333333333333333ff00aa00ff00aa00ff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ffaaaa8888aaaa8888aaaa8888aaaa8888ff00f800ff00f800ff00f800ff00f800fffff0f0fffff0f0f0f0f0f0f0f0f0f00000000000000000ffffffffffffffff
  | 1, 1 => 0xcc88cc88cc88cc88cc88cc88cc88cc88aaaaaa00aaaaaa00aaaaaa00aaaaaa00ff00ff00ff00aa00ff00ff00ff00aa00ffffffffffff0000ffff0000ffff0000ffffaaaa00000000ffffaaaa00000000ffffffffffffaaaa0000000000000000ffffaa00ffffaa00ffffaa00ffffaa00ffff8888ffff8888ffff8888ffff8888
  | 1, 2 => 0xfffff0f0fffff0f0fffff0f000000000fffffafafffffafafffffafafffffafaff00ff00ff00f000ff00ff00ff00f000cccccccc00000000cccc000000000000ffffffffffffffffcccccccccccccccccccccccccccccccc0000000000000000ccccc8c888888888ccccc8c888888888ff00aa00ff00ff00ff00aa00ff00ff00
  | 1, 3 => 0xff00aa00ff00aa00aa00aa00aa00aa00ccccc8c8ccccc8c8ccccc8c8ccccc8c8ffffffffffffffffffffffff00000000aaaaaaaaaa00aa000000000000000000cc008800cc008800cc000000cc000000ffff0000ffff0000aaaa0000aaaa0000ffffffffffff0000ffffffffffff000088cc88cc88cc88cccccccccccccccccc
  | 1, 4 => 0x33333333ffffffff33333333ffffffffcccc8888cccccccccccc8888cccccccc8888888800000000cccccccc00000000ff00bb00ff00bb00ff00bb00ff00bb008800880088008800cc00cc00cc00cc0077777777777777773333333333333333ff00ff0000ff00ffff00ff0000ff00ffcc00880000000000cc00880000000000
  | 1, 5 => 0xaaaaaaaaaaaaaaaaaaaaaaaa00000000cccccccccccc0000cccccccccccc0000fffffaf0fffffaf0fffffaf0fffffaf0cccc8888ffffaaaacccc8888ffffaaaaffffffffffffffffffff0000ffff0000ff00ff00ff00ff00cc008800cc008800cccc8888cccc8888ccccccccccccccccfffffff000000000fffffff000000000
  | 1, 6 => 0xf0f0f0f0f0f0f0f0fffffffffffffffff8f0f8f0f8f0f8f0f0f0f0f0f0f0f0f033ff33ff00ff00ff33ff33ff00ff00ffff888888ff888888ff888888ff888888fffffcfc00000000fffffcfc00000000aa00aa00ff00ff00aa00aa00ff00ff00cccc888888888888cccc00000000000000000f0f00000f0fffffffffffffffff
  | 1, 7 => 0xfffff0f0fffff0f0fffff0f0f0f0f0f0cccc8888ffffffffcccc8888fffffffffffff0f0fffff0f0ccccc0c0ccccc0c0cccccccccc008800cccccccccc00880033337777333377773333777733337777aa00aa00ff00ff00ff00ff00ff00ff00fcf0f8f0fcf0f8f0fcf0f8f0fcf0f8f0ffffffffffffffffff00aa00ff00aa00
  | 1, 8 => 0xfafafafafafafafa0000000000000000fffff0f0ccccc0c0fffff0f0ccccc0c0aaaaaaaaffffffffaaaaaaaafffffffffffffafa00000000aaaaaaaa00000000ff00ff00ff00ff00cc000000cc00000033ff33ff33ff33ff33ff33ff33ff33fffcfcf8f0fcfcf8f0fcfcf8f0fcfcf8f03333cccc3333cccc3333cccc3333cccc
  | 1, 9 => 0xffff0000ffff0000ff000000ff000000ffffaaaaffffaaaaffffaaaaffffaaaacccccc00cccccc00cccccc00cccccc00ff000000ff000000cc000000cc00000000ffffff00ffffff00ffffff00fffffff8f0f8f0f8f0f8f00000000000000000ffff0000ffff00000000ffff0000ffffcc88888800000000cc88888800000000
  | 1, 10 => 0xaaaa8888aaaa88888888888888888888fffffafaaaaaaaaafffffafaaaaaaaaacccccccccccccccccc00cc00cc00cc0000ff77ff00ff77ff00ff77ff00ff77ff33007700330077003300770033007700fffff0f0ff00f000fffff0f0ff00f000bbbbbbbb00000000bbbbbbbb0000000000000000ffffffff33333333ffffffff
  | 1, 11 => 0xffff8888ffff88888888888888888888ff00ff00ff00ff00ff000000ff000000ffffaaaaaaaaaaaaffffaaaaaaaaaaaa00ff00ff00ff00ffff00ff00ff00ff008888888888888888cccccccc88888888fffff0f0fff0f0f0fffff0f0fff0f0f0ccff88ffccff88ffccff88ffccff88fffffffff0fffffff00000000000000000
  | 1, 12 => 0x33777777337777773377777733777777ccff88aaccff88aaccff88aaccff88aa0000ffff00ffffff0000ffff00ffffff88888888ffffffff88888888ffffffffffff8800ffff8800ffff8800ffff8800cc000000cc000000cc000000cc000000cccc88cccccc88cccccc88cccccc88cc33333737333337373333373733333737
  | 1, 13 => 0xff55ff00ff55ff00ffffff00ffffffffffffff00000000ffffaaaa0000000033ff77ff33ff77ff33ff77ff33ff77ff00000505ffffffff00000505ffffffffffffaa00ffffaa00aa00aa00aa00aa00c8c8c8c8c8c8c8c8cccccccccccccccc33337777ffffffff33337777ffffffffffff0000ffff0000ff00000000000000
  | 1, 14 => 0x8888888800000000ccccccccccccccccffccaa88ffccaa88ffccaa88ffccaa88ffffffffccccccccffffffffccccccccffccff88ffccff88ffccff88ffccff8833332222333322223333222233332222ffaaaaaaff000000ffaaaaaaff00000000000000ffffffffffffffff00000000ffcceeccffcceeccffcceeccffcceecc
  | 1, 15 => 0xffffffffcccc8888ffffffffcccc8888aaaaaaaaaa00aa00aaaaaaaaaa00aa00fffffafafffffafaaaaaaaaaaaaaaaaaffffff00ffffff00ffffff00ffffff003333777777777777333377777777777788008800aa00aa0088008800aa00aa00ffffaaaaff00aa00ffffaaaaff00aa008800880088008800cccccccccccccccc
  | 2, 0 => 0xffffffff00000000ffffffff000033003300330033003300330033003300cc88888888888888cc88888888888888fffff8f8fffff8f8fffff8f8fffff8f8ffffccccffffccccccccccccccccccccccffddffccffddffccffddffccffddff8888888888888888cccc8888cccc8888ffff0a0affff0a0affff0a0affff0a0a
  | 2, 1 => 0x50500000505ffffffffffffffffffffaaaa00000000ffff000000000000cccccccccc00cc00cccccccccc00cc00ffffccccffff0000cccccccc00000000ffffffff00000000ff000000000000008888888888888888cc88cc88cc88cc88ffff8800ffff0000ffff8800ffff0000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
  | 2, 2 => 0xcc88c888cc88c888cc88c888cc88c888fffff0f000000000f0f0f0f00000000000000f0fffffffff00000f0ffffffffffaf0f8f0faf0f8f0faf0f8f0faf0f8f0cccccccccccccccccc008800cc008800aa008800aa008800880088008800880000000000ffffffff00ff00ffffffffffcccc3333cccc3333cccc3333cccc3333
  | 2, 3 => 0xfff0f8f0fff0f8f0fff0f8f0fff0f8f0cccccc88cccccc88cccccc88cccccc88ffcc0000ffcc0000ffcc0000ffcc00000000000000ff00ffffffffffffffffffaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0ff00aa00ff00aa00cc008800cc008800fffff0f0fffff0f0fcfcf0f0fcfcf0f000ff00ff00ff00ff33ff33ff33ff33ff
  | 2, 4 => 0xbb00bb00bb00bb00bb00bb00bb00bb00ff00aa00ff00aa00ee00aa00ee00aa0088888888aaaaaaaa88888888aaaaaaaaffffffffffffffffcccc8888cccc8888cccc8888cccc88880000000000000000ffff8888ffff8888cccc8888cccc8888fff0f0f0fff0f0f0fff0f0f0fff0f0f0333377773333ffff333377773333ffff
  | 2, 5 => 0xccccccccccccccccccccddddccccddddccccddddccccdddd88888888ccccccccccccccccccccccccccc8c8c8ccc8c8c8ccc8c8c8ccc8c8c8ffff00000000ffffffff00000000ffffaaaaaaaaaaaa00000000000000000000ffffaa00ffffaa000000000000000000ffff0000aaaa0000ffff0000aaaa0000
  | 2, 6 => 0xff008800ff000000ff008800ff000000ffffaaaaffff0000ffffaaaaffff000000ff33ff00ff33ff33ff33ff33ff33ffffffcc00ffffcc00cc00cc00cc00cc00ccccccccffffffffccccccccffffffffffaaaaaaffaaaaaaffaaaaaaffaaaaaacccc8888cccc8888cc888888cc8888888888888888888888ffffffffffffffff
  | 2, 7 => 0xff00ff00ff00ff00ff00ffffffffffffff8888ffff8888000000000000000000007777000077770000777700007777aa00aa00aa00aa00aa00aa0000000000ffffaa0000000000ffffaa0000000000ffffffffffffffffcccccccc00000000fffffcfcfffffcfcccccccccccccccccffffffffffffffffff00ff00ff00ff00
  | 2, 8 => 0xcc008800cc000000cc008800cc000000cccc8888cccc8888cc008800cc008800cccccccc00000000cc00cc0000000000cccc8888cc888888cccc8888cc888888cc00cc00ff00ff00cc00cc00cc00cc003333ffff3333ffff3333ffff3333ffffffffaaaaffffaaaaaaaaaaaaaaaaaaaacc888888cc000000cc888888cc000000
  | 2, 9 => 0xcc00cc00ff00cc00cc00cc00ff00cc00cccccccc88888888cccccccc88888888cccc8888cc008800cccc8888cc008800aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0ff00ff00ff00ff00ff00aa00ff00aa00ffffccccffffcccc0000000000000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ff00ff55ff00ff55ff00ff55ff00ff55
  | 2, 10 => 0x70f070f070f070f070f070f070f070f0000ffff0000ffffffffffffffffffff33337777000000003333777700000000cccccccccccccccc333333333333333300ff00ffffffffff00ff00ffffffffffff00ff00ff00ff00ff00000000000000cccc880088008800cccc88008800880000ff00aa00ff00aa00ff00aa00ff00aa
  | 2, 11 => 0xffffffffffff0000ffffffffffff33337777333377773333ffff3333ffff000000000000ffffffffffffffffffffff00ee00ff00ee00ff00ee00ff00ee00ff00ff00ff00ff0000ff00ff00ff00fff8f0f8f000000000f8f0f8f000000000ffff8888ffff0000ffff8888ffff0000cccc000000000000cccc000000000000
  | 2, 12 => 0xcccccccc33333333cccccccc33333333aaaaaaaa00000000aaaa000000000000880088000000000088008800000000003333333333333333ccccccccccccccccffffffff00000000fffff0f000000000ccccccc0ccccccc0ccccccc0ccccccc00000ffff0000ffff0000ffffffffffffffffaa00ffff0000ffffaa00ffff0000
  | 2, 13 => 0xffffffffff00ff00ffffffff0000000000ffff0000ffff0000ffff0000ffff00fffff0f0fffff0f0ff00f000ff00f000fafafafa00000000fafafafa00000000ccffccffccffccffccffccffccffccffaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0ffffffffffffffffcccc0000cccc0000ffffffffff00ff00ffffffffff00ff00
  | 2, 14 => 0xffffaaaaffaaaaaaffffaaaaffaaaaaaaaaaaaaa00000000aa00aa000000000000ff55ff00ffffff00ff55ff00fffffffffffafafffff0f0fffffafafffff0f0ccccc8c8c8c8c8c8ccccc8c8c8c8c8c8ffaaaaaaffaaaaaa000000000000000033cc33cc33cc33cc33cc33cc33cc33cccc00880088008800cc00880088008800
  | 2, 15 => 0xccccccccccccccccccccc0c0ccccc0c0ffffffffff00aa00ffffffffff00aa00fffffffffffff0f00000000000000000ff00ff00ff00ff00ff00f000ff00f000ffffaaaaffffaaaaffffaaaaaaaaaaaaff00ff00ff000000ff00ff00000000000000ffff0000ffff3333ffff3333ffffffccffccffccffccffccffccffccffcc
  | 3, 0 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000cc888888cc888888cc000000cc000000aaaaaaaaaaaaaaaaaa00aa00aa00aa00f8f8f8f0f8f8f8f0f8f8f8f0f8f8f8f0cccc8888cccc8888cccc888800000000ffffaaaaffffaaaaffffaaaa00000000000055ff000055ff000055ff000055ffffffffff0000000000000000ffffffff
  | 3, 1 => 0xcccc888800000000cccc000000000000330022003300220033002200330022003333333300000000333333330000000000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000fffffffcfcfffffcfc0000000000000000ffffffff00000000cccc888800000000cccccccccccc8888cccccccccccc8888
  | 3, 2 => 0xffff0000ffffffff0000ffff000000ff00ff00ff00ffffffffffffffffffffffffffff000000ffffffff00000000333377ff333377ff333377ff333377ff88ff88ff88ff88ff88ff88ff88ff88fffafaf8f0fafaf8f0fafaf8f0fafaf8f000ff05ff00ff05ff00ff05ff00ff05ffffffaa00aa00aa00ffffaa00aa00aa00
  | 3, 3 => 0xf0f0f0f0f0f0f0f0fff0fff0fff0fff0cc00cc00ffffffffcc00cc00ffffffff00000000ff00ff0000000000ff00ff00cc00cc00cc00cc00cc00cc0000000000aaffaaff00ff00ffaaffaaff00ff00ffffffffffffccffcc0000000000000000fffffafafffffafafffff0f0fffff0f0cccccccccccccccccccc8888cccc8888
  | 3, 4 => 0xffffaaaacccc8888ffffaaaacccc88885500550055005500000000000000000088888888888888888800880088008800ffffeeeeffffeeeeffffeeeeffffeeeecccccccccccccccccccccc00cccccc00aa00aa00aa000000aa00aa00aa000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000
  | 3, 5 => 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb44444444444444444444444444444444333333333333333333ff33ff33ff33ffaaaaaaaaaaaaaaaa8888888888888888aaaa8800aaaa8800aaaa8800aaaa8800000f0f0f000f0f0f000f0f0f000f0f0fffffcc00ffffcc00ffffcc00ffffcc00cccccccccccccccccccc000000000000
  | 3, 6 => 0xaaffaaff00000000aaffaaff00000000aaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000ffff5555ffff0000ffff5555ffff0000aa00aa00ffffffffaa00aa00ffffffff88888888888888880000000000000000aa00aa00aa00aa00ffffffffffffffffffffffff00000000ffffffff0000ffff
  | 3, 7 => 0xccccccccffffccccccccccccffffccccffffffffffffffffffffaaaaffffaaaa88888888cccccccc88888888cccccccc11115555111155551111555511115555ccccccccccccccccccccccccffffffffffffaaaa00000000aaaaaaaa00000000cccccccccccccccccc000000cc0000008888aaaa8888aaaa8888aaaa8888aaaa
  | 3, 8 => 0xff33ff33ff00ff00ff33ff33ff00ff00ffff888888888888ffff8888888888880000aaaa0000aaaa0000aaaa0000aaaaeeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb3333333333333333ffffff0000000000ffffff0000000000ffffffffff00ff00ff00ff00ff00ff00ffffffaaffffffaaffffffaaffffffaa
  | 3, 9 => 0x333333333333333333333333ffffffffffffffffffffffffaaaaaaaaaaaaaaaaffccffccffccffccccccccccccccccccffffffffffffffff000000000000ffffeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaeeee0000eeee0000eeee0000eeee0000bbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaff00cc00ff00cc00ff000000ff000000
  | 3, 10 => 0x88aa88aa88aa88aa88aa88aa88aa88aaaa88aa88aa88aa88aa88aa88aa88aa88ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00ffffffbbbbbbbbbbbbbbbbffffffffffffffffffffbbbbffffbbbbffffbbbbffffbbbbbbbbbbbbffffffffbbbbbbbbffffffff
  | 3, 11 => 0x33333333333333333333ffff3333ffffffff0000ffff00ffffff0000ffff00ffaaaaaaaa88888888aaaaaaaa88888888aaffaaffaaffaaffaaaaaaaaaaaaaaaabbbbaaaabbbbaaaabbbbaaaabbbbaaaafcfcf0f0fcfcf0f00000000000000000ffffffffffffffffffff000000000000aaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
  | 3, 12 => 0xf0f0f0f0f0f0f0f0fffff0f0fffff0f0ffffffff00000000ffffff000000000033003300ff00ff0033003300ff00ff00ffff5500ffff5500ffff5500ffff5500aaffaaffaaffaaff00ff00ff00ff00ffffffffffaaaaaaaaffffffffaaaaaaaafffff0f0fffff0f0ffffffffffffffffffffaaaaffffaaaaffaaaaaaffaaaaaa
  | 3, 13 => 0xbbbbbbbbbbbbbbbb0000000000000000ffffaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaaffffffffffffffff0000ff000000ff000000ff000000ff0000005555000055550000555500005555bbffbbffbbffbbffbbffbbffbbffbbffffffaaaaffffaaaaeeeeaaaaeeeeaaaaff00ff00ff00ff00ff00cc00ff00cc00
  | 3, 14 => 0xaaaaaaaaffffffffffffffffffffffffffeeaaaaffeeaaaaffeeaaaaffeeaaaaeeccaa00eeccaa00eeccaa00eeccaa00fafafafafffffffffafafafaffffffffcc00cc00cc00cc000000000000000000aaaaaaaaaaaaaaaa2222222222222222aaaaaaaaaaaaaaaaffffffffaaaaaaaa00000000ffffffff00000000cccccccc
  | 3, 15 => 0xffccffccff00ff00ffccffccff00ff00eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa55005500550055005500550055005500cccccc0000000000cccccc0000000000aaffaaffaaffaaffaaffaaffaaffaaff888888888800880088888888880088000000ffff0000ff000000ffff0000ff0055554444555544445555444455554444
  | 4, 0 => 0xff00ff00ffffff00ff00ff00ffffffcccccccc00000000ccccccccccccccccaaaaaaaa00000000ffffffff00000000aaaa8888aaaa0000aaaa8888aaaa0000ccccccccddddddddccccccccddddddddffffffffffffffffff000000ff000000cc88cc8800000000cc88cc8800000000aa00aa00aa00aa00aaaaaaaaaaaaaaaa
  | 4, 1 => 0xfffffff0fffffff0fffffff0fffffff0cccccccccccccccccc00cc0000000000000000000000000000ff00ff00ff00ffccccccccffccffccccccccccffccffccfff0f0f000000000fff0f0f000000000ffffaaaaffffffffffffaaaafffffffffcf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0f0f0f0f000000000ffffffff00000000
  | 4, 2 => 0xf3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0ffffcccc00000000cccccccc00000000aaaaaaaaaaaaaaaa0000aaaa0000aaaa55555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa55555555550055005555555555005500ffffaaaaffff00000000000000000000aaffaaaaaaffaaaaaaffaaaaaaffaaaa
  | 4, 3 => 0xeeeeeaeaeeeeeaeaeeeeeaeaeeeeeaeaffffffffffffaaaaffffffffffffaaaaff00ff00ff00ffffff00ff00ff00ffffffffffffcc00cc00ffffffffcc00cc00ffffaaaaeeeeaaaaffffaaaaeeeeaaaa00005555000055555555555555555555bb33bb33bb33bb33bb33bb33bb33bb33ccccccccccccccccccccffffccccffff
  | 4, 4 => 0xffff888800000000ffff888800000000ffffaaaaffffaaaaffffffffffffffff5500550000000000550055000000000088cc88cc88cc88cc88cc88cc88cc88ccffffffffffffffff3333333333333333ffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff00003333333333ff33ff3333333333ff33ff
  | 4, 5 => 0xffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000eeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaaaaaaaaa00000000ffffffffffffffffaaaaaaaaaaaaaaaaaaffaaffaaffaafffffff0f0fffffffffffff0f0ffffffff44444444000000004444444400000000bbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa
  | 4, 6 => 0xccccccccccffccffccccccccccffccff55555555000000005555555500000000ffffffffffaaffaa0000000000000000aaffaaffaaffaaff0000000000000000ffff0000ffff0000ffff0000aaaa0000aaffaaffaaffaaffffffffffffffffff55555555000000000000000000000000ffccffccffccffcc0000000000000000
  | 4, 7 => 0xfffafafafffafafafffafafafffafafafafafafafafafafaffffffffffffffffaaaaaaaaaaaaaaaaffaaffaaffaaffaaccffccffccffccffccccccccccccccccffaaffaaffaaffaaffaaffaaffaaffaaeeeeaaaacccc0000eeeeaaaacccc0000ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000
  | 4, 8 => 0x555555005555550055555500555555cccccccccccccccccc88cc88cc88cc8800000000ffffffff0000000000000000ddddddddddddddddcccccccccccccccc55555555555555550000000000000000ffffccccffff0000ffffccccffff000000003333000033330000333300003333ffffffff00000000ffffffffffffffff
  | 4, 9 => 0xcccccccccc00cc00cc00cc00cc00cc00fefef0f0fefef0f0fefef0f0fefef0f000000f0f0f0f0f0f00000f0f0f0f0f0fee00aa00ee00aa00ee00aa00ee00aa00fffffcfcfffffcfcfffffcfcfffffcfccccccccccccccccccccccccc888888883333333333333333fffffffffffffffffcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0
  | 4, 10 => 0xfffffafafffffafafafafafafafafafaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ffffffffffff0000ffffffff00000000ccffccffccccccccccffccffcccccccccccccccc0000cccccccccccc0000cccc33333300333333003333330033333300aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee
  | 4, 11 => 0xff33ff33ff33ff33ff33ff33ff33ff33fffff0f0fffff0f0fafaf0f0fafaf0f0ccffccff00000000ccffccff00000000f0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcaaaaaaaaaaaaaaaaffffaaaaffffaaaafffff0f0fffff0f0fff0f0f0fff0f0f0aa88aa88aa00aa00aa88aa88aa00aa00cc00cc00cc00cc00cccccccccccccccc
  | 4, 12 => 0x44004400440044004400440044004400333333333333ffff333333333333ffffffccccccffccccccffccccccffccccccff00ff00ff00ff00ee00ee00ee00ee00ff000000ff000000000000000000000000000000000000003333333333333333aaaaaaaa22222222aaaaaaaa22222222ff00ffffff00ffffff00ffffff00ffff
  | 4, 13 => 0x55555555555555554444444444444444fcfcf0f000000000fcfcf0f000000000ffff3333ffff3333ffff3333ffff333333330000333300003333000033330000ffffffff00000000ffccffcc00000000cc00cc00cc000000cc00cc00cc000000cc00cccccc00cccccc00cccccc00ccccaa00aa00aa00aa00ff00ff00ff00ff00
  | 4, 14 => 0xcc00cc00cccccccccc00cc00ccccccccf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0f0f0f0f0fffffffff0f0f0f0aaaaaaaa0000aaaaaaaaaaaa0000aaaaffff4444ffff4444ffff4444ffff4444cccccccccccccc00cccccccccccccc0000008888000088880000888800008888ffffaaaa000000000000000000000000
  | 4, 15 => 0xaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000ffffffffaaaaaaaaaaaaaaaa00aa00aa00aa00aacccccc00cccc0000cccccc00cccc0000ffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffaaaaaaaa000000008888888800000000ff00ff00ff00ff00aa00aa00aa00aa00
  | 5, 0 => 0xaaaaaaaa88008800aaaaaaaa88008800ffffaaaaaaaaaaaaffff000000000000aaaaaaffaaaaaaffaaaaaaffaaaaaaff00ff00ff00ff00ff00000000000000000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccfffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 5, 1 => 0xff00cc00ff000000ff00cc00ff0000000000aaaa000000000000aaaa000000008888888888888888aaaaaaaaaaaaaaaa55555555555500005555555555550000aa00aa00aa00aa00aa000000aa000000f0f0f0f0fffffffff0f0f0f0f0f0f0f0cc00cc0088008800cc00cc0088008800ffffffffffccffccffffffffffccffcc
  | 5, 2 => 0x33333333333333333300330033003300f0f0f0f0f0fff0fff0f0f0f0f0fff0ffff00ff00ff00ff00fffffffffffffffffff0f0f0f0f0f0f0fff0f0f0f0f0f0f0f0f0f0f0ffffffff0000000000000000ffffffffffffffff0000000000ff00ffbbbbbbbb33333333bbbbbbbb3333333333333333333333333333000033330000
  | 5, 3 => 0x55550000ffff000055550000fffff0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfc0000555500005555ffffffffffffffffff00ff00ff00ff00ff33ff33ff33ff33ffffffffffffffffff00ff00000000000000333300003333333333333333333300005500000055000000550000005500ffffffff33333333ffffffff33333333
  | 5, 4 => 0xffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffaafaaaffaafaaaffaafaaaffaafaaaffffff00ffff0000ffffff00ffff0000fcfcf0f0fcfcf0f0f0f0f0f0f0f0f0f0ff00aa00aa00aa00ff00aa00aa00aa00cccccccccccc0000cccc0000cccc0000cccccccccccccccccccccccccc00cc00
  | 5, 5 => 0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0eeeeaaaaeeeeaaaa000000000000000000cc00cc00cc00cc00cc00cc00cc00ccffffaaffffffaaffffffaaffffffaaffaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaffaaffffffffffaaffaaffffffffffcccccc00cc00cc00cccccc00cc00cc0088888800888888008888880088888800
  | 5, 6 => 0xf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00fff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa00000f0f00000f0f00000000000000008888888888880000888888888888000033223322332233223322332233223322cc00cc00cc00cc00cc000000cc000000
  | 5, 7 => 0xffffffffcccc0000ffffffffcccc0000cccccc00cccccc00cccc0000cccc0000ffff0000ffff0000ffaa0000ffaa0000aa22aa22aa22aa22aa22aa22aa22aa22f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f0f0f0f0f00000000000000000ccffccccccffccccccffccccccffccccffff5555ffff5555ffff0000ffff0000
  | 5, 8 => 0xffffffff00000000aaaaaaaa00000000fffff0f0fafaf0f0fffff0f0fafaf0f0f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff00005555000055550000000000000000ffff0000ffff0000ffff3333ffff3333ffffccccffffccccffff0000ffff0000ccffccff00ff00ffccffccff00ff00ff
  | 5, 9 => 0xffaa0000ffaa0000ffaa0000ffaa000000000f0f00000f0f0f0f0f0f0f0f0f0fcccccccc00cc00cccccccccc00cc00cceeeeaaaa00000000eeeeaaaa00000000f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f503030f0f03030f0f03030f0f03030f0fffffaaaaffffaaaaff00aa00ff00aa00ffff0000ffff0000eeee0000eeee0000
  | 5, 10 => 0xaaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc0000000000ffffffff00000000ff00ff0000000f0f0000000000000f0f0000000033333333330033003333333333003300aaaaaaaaaaaaaaaa8888888800000000ffffffffcccccccc0000000000000000
  | 5, 11 => 0xffffff00ffffff00ff00ff00ff00ff0033333333777777773333333377777777f0f0f0f0ffffffffffffffffffffffff33773377337733773377337733773377aaaaaaaaaaaaaaaa8800880088008800ffffffffcccccccccccccccccccccccceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffaaaaffff0000aaaaaaaa00000000
  | 5, 12 => 0xaa00aa00aa00aa008800880088008800cccccccccc000000cccccccccc000000000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffffcccccccc000000000000000000000000cccccccccccc0000cccccccc00000000bbaabbaabbaabbaabbaabbaabbaabbaaf0f0f0f0fff0fff0f0f0f0f0fff0fff0
  | 5, 13 => 0xffffffffffffffff00ff00ff00ff00fffffffffffffff0f0fffffffffffff0f0cccccc00cccccc00cc00cc00cc00cc00ffffffff00000000eeeeeeee0000000000004444000044440000444400004444fff0f0f0fff0f0f0f0f0f0f0f0f0f0f055445544554455445544554455445544fffcf0f0fffcf0f0fffcf0f0fffcf0f0
  | 5, 14 => 0xffffffff00000000ffffcccc000000000000000000000000ff00ff00ff00ff00ccccccccffffffffccccccccccccccccff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ff33003300000000003300330000000000cccccccccc88cc88cccccccccc88cc88ffccffccffccffccff00ff00ff00ff00
  | 5, 15 => 0xffff3333ffff333333333333333333330000000000ff00ff0000000000ff00fffffff0f0aaaaa0a0fffff0f0aaaaa0a0ff00ff00ff00ff00ff00ff00ffffffffffffffff00000000ffaaffaa00000000ffaaaaaaffaaaaaaff000000ff000000aaaaaaaaffffffff0000000000000000ffffff00ffffff000000000000000000
  | 6, 0 => 0xaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa00005555555555550000555555555555aaaaaaaaffffffff00000000ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaaff00ff33ff00ff33ff00ff33ff00ff33ffffaaaaffffaaaacccc8888cccc8888aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb
  | 6, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000cc88cc8888888888cc88cc8888888888ffccccccffcccccccccccccccccccccc44444444444444440000000000000000ffffffff00ff00ffffffffff00ff00ff00000000cccccccc00000000cccccccc33ff33ffffffffff33ff33ffffffffff
  | 6, 2 => 0x55555555444444445555555544444444ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaafffffafafafafafafffffafafafafafa00ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffffccff00ffccff00ffccff00ffccff00aabbaabbaabbaabbaabbaabbaabbaabbffff0000ffff0000ffcc0000ffcc0000
  | 6, 3 => 0xff00ff00ff00ff00cc00cc00cc00cc33333333222222223333333322222222ffaaaaaa00000000ffaaaaaa00000000fffffffffffffffffffff0f0fffff0f000005555000055550000ffff0000ffffccddccddccddccddccddccddccddccddffffffffffffff0000000000000000000000cccc0000cccccccccccccccccccc
  | 6, 4 => 0x33333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff0000ff00ff00ff00ff00ff00ff00aa00aa00fefefafafefefafafefefafafefefafaff00fc00ff00fc00ff00fc00ff00fc00ffffff00ffffff00ffff0000ffff000088888888888888888888888800000000
  | 6, 5 => 0x333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00ccccccccccccccccffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffffaa00aaaaaa00aaaaaa00aaaaaa00aaaa00000a0a00000a0a00000a0a00000a0acccccccccc00cc00cccccccc00000000
  | 6, 6 => 0xffff0000fffffff0f0f0fff0f0f00000000000000000ffffff00ff00ff00ffffff00ff00ff00aa008800aa008800aa008800aa0088000000ffff0000ffff00ffffff00ffffff00ff00cc00ff00cc00ff00cc00ff00ccfffaf0f0fffaf0f0fffaf0f0fffaf0f0aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8
  | 6, 7 => 0xffffffffff00ff000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000cccccccccccccccccccccccccccc0000fffff0f0fcfcf0f0fffff0f0fcfcf0f0333333ff333333ff333333ff333333ff88888888888888888888000088880000ffffffffccccccccffffffff00000000
  | 6, 8 => 0xff00ff0000000000ff00ff00000000880088008800880000000000000000000000ffff0000ffff0000cccc0000cccc00ff33ff00ff33ff00ff33ff00ff33ffffffffff00000000ffffffff33333333aa00aa00aaaaaaaaaa00aa00aaaaaaaaffffffffffffcccc0000000000000000ccffccffffffffffccffccffffffffff
  | 6, 9 => 0xeeeeaaaaeeeeaaaacccc0000cccc00000000050500000505000005050000050500005555ffffffff00005555ffffffff0000000000000000ffffffffffff0000ffffccccccccccccccccccccccccccccf0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5ffffff00ff00ff00ff00ff00ff00ff00aaaaaaaaaaaaaaaa00000000aaaaaaaa
  | 6, 10 => 0x555500000000000055550000000055555500555555005555550055555500fffff0f0fffff0f0aaaaa0a0aaaaa0a0aaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000aaaaaaaaaaaaaaaaff00ff00ffffffffff00ff00ffffffffcccc8888cccc8888888888888888888833333333333333330000000000000000
  | 6, 11 => 0xaaaaffffaaaaffffaaaaffffaaaaffff33ff33ff0000000033ff33ff00000000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff00000000000000000000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff55555555555555555555000055550000
  | 6, 12 => 0xffaaffaaffaaffaa00000000000000000000000055555555000000005555555500000000000000005555555555555555ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeeeeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeee00000000ffffffffaaaaaaaa0000000000000000
  | 6, 13 => 0xffff0000cccc0000ffff0000cccc0000ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffeeffeeffeeffeeffeeffeeffeeffeeffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffcccccccccccc
  | 6, 14 => 0x550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaaffffffffffffffffffaaffaaffaaffaaff00ff00aa00aa00ff00ff00aa00aa00eeeeeeeeeeeeeeee0000000000000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaaee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffcccc
  | 6, 15 => 0xffff0000000000000000000000000000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccffffcccc00000000ffffcccc00000000ffccffcc00000000ffccffcc00000000
  | 7, 0 => 0xffaaffaa00000000ffaaffaa00000000ff00ff00000000000000000000000000ffccffccccccccccffccffccccccccccffaaffaaffaaffaaaaaaaaaaaaaaaaaacccccccccccccccc8888888888888888ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffffff000011111111111111111111111111111111
  | 7, 1 => 0xcccc0000cccc00000000000000000000ffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x300b0280040240801c0640140200404400c02004004
  | 5, 0, 0 => 0x50242502810500009038070900650142300808004006000090880e06415500009038210801550000507c0e078005014020481d0400660000c0241c028005000050240e06c005000090680e0640650000c0601402800500009038070580650001403817058155000050500804c00501402048110001060000903c0e0280d5
  | 5, 0, 1 => 0xc02434028005000090500801c0050000c024140cc0050000903826074325000090c40e0c00050b0090bc120001560002e0b0020280050000903821058155000050b402004005000050b002078005000090ac0e06427501409050120402a600005024080a4005000050080a0402850000502408004275014020981d000106
  | 5, 0, 2 => 0x5024430dc0050000c0080a108005000050b0020284150000c024140f000500005038400fc0050000c024140483e50f4090503c000106014090981d040066000050b0020ec0050b00204811000156000140383a0583650000302414004005000050240e078275000230500e0643950003803837074365000050d40a074105
  | 5, 0, 3 => 0x14090503c000106000091380e0284b501409050120f81060000c008011340050000c0244c048005000050240e0784b50004a1240e028155000050241400404501409008080980060000c0241412000500005008010404750002e024460280050b0020981d00015601409008450980060000502408110065000050b0020043e5
  | 5, 0, 4 => 0xc02414160005000050b00215c0050000502446028415000051580a1540050140913012000106000050240e0fc005000381300e0283650000c024140285450004a1300e028155000050b03114c005000050245202810501409050480001060b0090503c00050600005024141441050b009050120f8506000090504f040475
  | 5, 0, 5 => 0x9038620741550002303801074325000050246104047502414048101804760b0090503c000156000090381b1640050004a0500e17c1550003d0b0020040050000502414178105000230500e1743950000c0242f048005000090385c164005000050b0560280050b0090981d0540660000916c5a164005000050c40e100005
  | 5, 0, 6 => 0x91a00e0281550004a0500e0641550b00913012000156000050240e170005000050b00219c00500066024140281050b00905048000156000231300e0283950000c0d40a0740050000507c0800400500014038170801550006503801074155000640241418c005000050245b1680050000c00812044005014090bc12000106
  | 5, 0, 7 => 0xc00826074005000380500e064365000050241418c695
  | 6, 0, 0 => 0x90680e0286c0198000147402414174006000050240e1cc1d00180001414038721c4006000051c0090500a0418000b04a0500a074156000050246f1681d0018000146e0380107400600005024140386d00180001409038011b0276000230500e0283911d80003009050121340060004a0880e0281d05580008c6b0380a074396000140381205c1d0558001a84a0500e0281d6
  | 6, 0, 1 => 0x51300e028400018000244c038191640060004a0500e028151f58001f02303801074006000050b07b14c1d001800014090500a0f8106000051e80e028110018000240e02879164006000050240e084160018000300905078074006000050b00905077001800014090c40e0280060004a0500e1d81d055800014091300e1d4006000091300e0785900180008c140380a044396
  | 6, 0, 2 => 0x8003009050120758000142c00801134006000140380a074870d98000142c0244c0480060004a0500e0748605580008c140380a07439600080014092140e0298000140903848210006000090500e0c0830018000142c0248202800600005024142040a0f980020005024140381e60002c0e0140281d0d9800024380500a074106000090500e0747f0018000147e1300e14c006
  | 6, 0, 3 => 0x50244c038932498000142c02401074276000050300905091001800014092400e0280060004a0380a07484055800014091300e23c006000050b0020288e001800014092340e06400600005030090bc0a0018000302b0080a07400600080014090500e0658000148c0500a07410600005038290587100180022c090500e0288a60000522402038120018002201403853164006
  | 6, 0, 4 => 0x50b0091841d00180001414038192680060009908c4c0380a0018000244c0380a1640060b009050120001511dc00014090500e2600060002c0241a0281d01980025c090500a074156024020382607400055c002580c024140480060000c024950281d001800200050500e1001660003d030090500a0018000e0140381d218366000050240e1dc840018000e01403894074366
  | 6, 0, 5 => 0x52582c008010018000142c024140ec006000092840e0281d001800014091300e280006000090680e07486019800014090380127c0060000c024140281d0e58000142c024142780060009d024140381905580020005024140385e6000050240e00427271800024220380a1b0156000800142c008010758000e00e0281d2103660b0090501204400055c00014090940e26c006
  | 6, 0, 6 => 0x6a024220380a075800030091ac0a074006000050b014028710f98002a0091180a0740060000c02414074a70018000b066024140280060000c0241404820001800014090500e298006014090504f07400041c002000502414038a56000050244c1bc0a001800014092900e0280060004a0500e0284d0558002000502414038a3600080014090500e2898050240203826000477
  | 6, 0, 7 => 0x90880e1d81d055805024140484d000107000052b4091180a0018000241a0380a0182860002c024220281d0558000f42c02414218006000380500e0284d0d9800014090500e2b000600080014090500e12180001409038190a4006000052ac14038190d980001409038192a80060000502414038a90018000500e06471164006000051ec0e1001d0018000142c0242f218006
  | 6, 0, 8 => 0x80014090500e1dd805024020041d000107000090880e028151f5800014090500e2c40060003d0b009028840018002c005024140284760b0090501207415019c00128140380a2bc156030090501207400041c000142c02414028416000090500e1c8590018000241a1300e028006000050240e0ec84001800014090500e174006000230500e2b81d0e58000140e10029058006
  | 6, 0, 9 => 0x90680e0284d019800024220381d218156000050240e07800035800014740244c028006000050b009050010f9800014091300a000106000050240e074b5001800014092d00e0040060000505008004710018000242b0380a1b02760000507c0e004160018000140903801134276000b30241418c1d001800014090385a0004760000c024140284200180001409038012c8006
  | 6, 0, 10 => 0x5024490380a001800200050244c038126000050244c2e41e001800014092e00e0280d6000090e0140381900180020005024140200a6000b7200050241406580001409050b6004006014090500a0406011dc0001409038371b00060008802414038300018000141402871040476000050244c2040a0018000142c02414028546000090501207400181800014090385a044006
  | 6, 0, 11 => 0x50500e074c00018002fc4a0500a074156014090500800400055c0002414038be164006000050300202811001800014090385a0740060142b0080a07400041c000240e0c029074926000050240e0787900180001409050bd058006000050244c038bc0018000140c02414064006000050240e0041d0c98000240e0a416164006000050b009050bb001800014092e80e028006
  | 6, 0, 12 => 0x2c0242b0281d09d800014090c40e14c00600005024140041011d800014340380a1c4006000050240e168c500180001414038331c40060b0090502607400055c0001409038191e4006000090500e0c0160018000240e04821074156014960241404800041c0502414028c40001070143d0241402800041c0001409038c30580060000502414020c200180001409050c1028006
  | 6, 0, 13 => 0x50240e0a483001800200050b0090bc0a6000050241400400329800014140380a074c96000050244c2e40a0018000240e1686c1640060004a0500e0481d055800014091300e028396000050b0090dc1d001800014090500e320006000090500e048150a980001409038bb210006000b7014090500a31d80031809050120740060000c0500a134710018000142c02414160006
  | 6, 0, 14 => 0x50b04c02871001800014091300e29c006014090501208000041c000b0090500a1643e6000380500e0481d0d983d0b0090500a000507000050b0140080a0f9800014090d00e004006000800f42c02414029800014090380a1e40060000c0241404816001800014890380a32c00600080014090500e0ed8000242b0380a09c9c6000090ac0e0748609d800024220380a134156
  | 6, 0, 15 => 0x50240e0a420001800024220380a2bc156000050b009064840018000144c33c0e028006000053381f038010018000141403813058006000050244c038cd0018000142c008112180060000c024142b81d0018050b0020481d000067000090380101c1d0198000142c0242f15c0060000507c0e004240018000141f1300e0280060000c024140044d001805038373301d000367
  | 6, 1, 0 => 0x905008004590018050b0091300a000157000050500e178000d98000241a03812074066000050240e028d40018000b0091681d164006000051d0020041d0018000144c038861c40060000502414038d3001800014d202401074006000090500e344a700180001409050750741060000500801074000418000142c00801058006000b720005024141dd8000241403816340006
  | 6, 1, 1 => 0x53681f0041d001800014090500e364006000090500a1641011d8000142c0242f0283e6000230500e0286c0e58000142c0080a074d86000640b0090500a001800014890080e004006000090506f06459001800014140080a040476000050240e0dcd70018003580c02414048006000050b009130010018000141f0381d30800600005008810041d0018000241a038d5074066
  | 6, 1, 2 => 0x502414038e10018000142c02414380006014090080e1c800019c000f42c024140480060000502414114260018000140903837134006000050500e14cdf001800014093780a074106000dd08c140380a0e58002000502414038bb600005024dc0380a0758000142c0242f0480060000502414038db0018000f42c024140283e6000090ac0e0284d09d8000142c02425028006
  | 6, 1, 3 => 0xc050020284d00180001414038191c4006000050240e39884001800024380500e0282a600005024143043b0018000140e0041d394006000090d00e02859001800030140481d1c4006000090500e048e400180002414038331640060000502425038860018000242b0380a074326000050b0090c40a001800014e30500e388006000050244c03848001800014140381e1c4006
  | 6, 1, 4 => 0x5030090509e0018000144a1240e028006000050243103886001800014020380a3ac006000b701409050ea0018000241413c1d0001060000502414020260018000142c0041d32c006000090880e0481d0558000b0230500a0743960142c02414048000a9c00014090500e3a4006000143a00e0281d055800030ce024140480060004a0500e02816055800014090500e39c006
  | 6, 1, 5 => 0x5024f00381e00180502414048160001070000502414028550f9800014090d00e0cc006000800142c0080a045800014880240e0a4006000380500e028160d9800014090380a3bc006000ee0244c0380a001800200050b009050196000050500e04c2400180001409050b9004006000050244c038ed001800014090500e1c80060008001409038370758000b0090500a3b0006
  | 6, 1, 6 => 0x890080e02859001800200051300e02871600005024f6038010018003d4091300e0480060002c0244c028590018000142c338020040060001f0380107459001800014093d00e078006000050244c038f30018000240e1684d164006000050b00200424001800014140385e1c4006000050b04c0080a001800014093c80e004006000230500e074860e58003c4090500e0281d6
  | 6, 1, 7 => 0x502414038fb0018000244c038861640060142c0241402800141c000240e168fa1640060000502414038be0018050b0020041d000157000800140903819211800014f90240e00400600080014090500e3e18000142c02414028696000090680e02816019800014090382905800600080014090500e3dd80008c0e0281d210396000050244c038ae0018000140903801058276
  | 6, 1, 8 => 0x50244c0380a229800015000500a154006000050242f02800041800348090ac0a0740060b00905012000151f5c003fc090500e120006000050b00905057001800200050244c038016000090ac0e0481d09d80001414038481c40060000507c0e004fe001800200090385a07459601409050123f400041c00014fc0080e1c8006000050b002074c20018002dc050244c028006
  | 6, 1, 9 => 0x507c0e0981d0018000142c00812044006000050240e4087900180008c140380a134396000050240e1686c00180001414038771c4006000050b00927884001800014090500e4040060003d1d0090500a00180020005024250380a60007c0240e0981d001800014140384035c0060003d0241402800041800014ab03837074366000050500e06440001800014091300e0ec006
  | 6, 1, 10 => 0x800142c024141dd80020005024310380a60000c050020481d001800014093780e064006014090080e004000a9c00014091300e418006000090500e07859001800014090500e4140060000903826074150198050242b0281d040067000050b0090505d001800015040241418c006000380500e40c1d0d98000142c050021c8006000ce128140380a055800014092900e218006
  | 6, 1, 11 => 0xc02414028001f58000142c0d40a074006014ce0241404800041c001281403801074156015090241403826001c00014880510814c0060009908c14038190018000500e0281d41c006000090500e06459001800338380500e028366014230080e00424001c000140905045004006000090880e028160558000144a1300e028006000051300e048710018000142c024140283e6
  | 6, 1, 12 => 0x90500e4301d05580001409038290900060000942c0e0281d019800014090385d21000600005024140390a001800014091300e40800600005338090380109d8000680e0281d1c4066000090500e0e8160018000140903801090276000050244c0380a09d8000500e0c0400749260000538c02038010018000140e0041d1c42760000c22c090500a0018000500e10016164006
  | 6, 1, 13 => 0x14090080a07410019c2c024140484d000157000050500e4401d001800024140385e164006000800140903877211800014091300a15400600005024140385f001800338090680e0280660010f0142c024140298050250e0500e0040070002c00801074590018000242b0390d074276000380500e0041d0d9805024140200a000157000050244c4200a0018000142c0245a074006
  | 6, 1, 14 => 0x50240e074c209d8000241445812074006000050b02f028710018000242b03826074276000090500a13515001800014091ed14028006000050b1000500a001800014091300e44c006000050242503812001800200091300e0285960000502414020e20018000140903837448006000090380a07511019800014090506f064006000050244c038bb0018000b00905030058006
  | 6, 1, 15 => 0x50b0091301e001800014090500a46c106000050240e0291a001800014090500e280006000090ac0e0281609d8000241403807058006000380500e1d41d0d9800014140384020c006000800142c024142798090500e048150d84770000505119100160018000f42c0500a1c4006000090680e0041d0198000140903816460006000050500e0ec710018000142c0241445c006
  | 6, 2, 0 => 0x502414064000418050b0090bc0a0001570b02b0080a07400055c0001409038370580060000903830058840018000140947c1402800600005024340380a0018000241403848164006000050b00902879001800014090500e0cc006000050244c0391e0018000142c47401074006000090501a03819001800014090041d040066000050243103812001800470050240e0041d6
  | 6, 2, 1 => 0x50241420419001800014140392210000600005025211300a001800014740080a044006000090380a01c1d0198960b0090501200015700005024140392000183d0b0090500a000157000230500e0481d0e58000141f03801000476000050080a044000418000880e0281d1c4156000140380a05c1d0558000147402414064006000050b0090bc010018000142c0244c064006
  | 6, 2, 2 => 0x50240e49cc20018000140e4980a100006000090385a494590018050b0090981d000067000383780e0281d0d980001409038861e400600005024140392448d80002414038771640060000507c0e004110018000142c2201414c006000050088102811001800338090880e02815600005024460281d3618002000502414038a96000050b0020981d0018000f42c02414004006
  | 6, 2, 3 => 0x50500e2ec71001800014091300e1d8006000050b0090509e0f98000242203801074156000050b0091300a0018000244c038121640060000507c0e0041d001800014090500e4b4006000050240e1684d001805050020481d00010700005025210512c0018004ac140380a074006000230500e028394a9800014020380a00129600080014090500e175800015281300e028006
  | 6, 2, 4 => 0x50080107455001800014091300e218006000050240e168fa001800014090500e0643960b0090501208000055c0522c090500a000107000091300e028300018000148803853210006000050b1320080100180001409050b9078006000050b0090700a0018000240e0041d16427600005050cf039310018000240e1681616400600130014090500e4bd800014091300e4b8006
  | 6, 2, 5 => 0xce0242b0380a09d800024140481d4540060000502521050720018000313602414028006000090500e01c240018000142c0281132c006000050940e028000d9800014880c40e14c006000050241403931001800014090381d4d40060002b0380a0747109d800014020393407400600080014090385a0758000244c03933164006000050080a0741001980001409050b9064006
  | 6, 2, 6 => 0x50246b038190018000153b0080e028006000050240e364840018000b0090bc0a164006000050b0140647100180001409038013f8276000090500e4e82005580001409051390404760000503837074710018050240203819000067000050b02f0080a001800014094e00e0640660000c024140480011d80c024140281d054107000050253703812001800200090500e0c0166
  | 6, 2, 7 => 0x50240202001001800014090500e0780060142c0240107415019c000242b03801074276000050b00905072001800014880500e10000600005024142e40a00180001414038530013e600005050cf0381900180001414038534f400600005338090383700180003009050120440060003d0b0140080a001800024220380a4f01560000507c1403819001800024140383b164006
  | 6, 2, 8 => 0x11c0242b0380a0758050b002028110001570000522014039420018000e0142040a07436600080014090380a1e58050b00905019000157000050b0020040011d8000e0140380a50436600005128140385f001800014090382607427600005024140394000180008c140380a05839600080014091300e07980001409038e1210006000090380a0753f055800014092140e028006
  | 6, 2, 9 => 0x50240e1c8840018000140903844058066024140481d00010181c000f42c0242f02800600080014880500e14d8000385a07471164006000091ec0e0c01d0018000142c024290580060000502414039460018000241a039450740660000507c14039440018000240e50c1d1640060000503819210710018000142c00801044006000090500e12000055800200050244c038196
  | 6, 2, 10 => 0x50940e028710018000142c0241419c0060000c024140294c00180001409050bd074926000050254b03819001800014091300e0284b6000090500e0c01d5298000240e0c02905800600005024140385e001800014090500a5241060000502414028100a9800014095200e064006000050246107400041800338090385a164006000051300e00471001800014090d00e51c006
  | 6, 2, 11 => 0x502414038a20018000244c038120001560000502414039510018000140e10037074006000050240e0655000180008c140380a074326000090500e0481d0c98000240e53c1d164006000090500e2ec590018050b009050120003e70000502414039440018000140c024140283e600080014091300e029800014091300e53800600005024140394d001800014090509e000106
  | 6, 2, 12 => 0x80014090500e36d800014091300e308006000050247b03819001809050810481d0001570004a0500e0281511d800014090500e5540060000502414038a5001800014090500e07554600005224020383b0018000240e0281d54c276000095480e0281d055800014090500e28c006024140481d00015041c2c0241404816000157000053f002038190018000308c0500a074006
  | 6, 2, 13 => 0x90500e4e8160558000e0140380a0d84760009d0244c0380a055800014090c40e24c006000050242503801001800014090500e120006000050240e1881d00180001409038121e40060000502414005570018003b8090500e0640060004a0500e02811055800194140380a074156001560e0140380a0758000240e02821074156000051300e0289a001800014310380a1c4006
  | 6, 2, 14 => 0x50500e05c20001800338230500e0283960003d0241402855001800128140380a074156000380500e028110d9800014650380107400601409050120001011dc000b00905019164006000050240e0281d56d80003009050260740060000502414568010018000240e0dc1d164006000050b01400819001800015590500e560006014230080e0040011dc00014090bc0a154006
  | 6, 2, 15 => 0x90ac0e028fe09d800014090500e3b4006000b720005024143a98000141f03801074276000050b00905051001800014090380109c476000050240e169250018000b0090504f07400600005024140395e001800574230500e0281d6014090501204400041c00014090c40e004006000050241403877001800014095700e0640060002c0080a04459001800200050500e064716
  | 6, 3, 0 => 0x50241403964075800014090500e26c006000052ac4c0380a0d98002dc050241406400600163024140281d0418001300e02871164006000050b0025881d0018000140903801044276000380500e0281d0d98000140902001000066000140380a075610558000241a0380a01847600005580020380a0018000500e0281d57c39600080014090500e1c98000142c024142183e6
  | 6, 3, 1 => 0x90500e59c1d0018000142c0509e1c40060000903819210590018000142c0245202800600005024140392200182c0242b0281d054067000051e80e0041d0018000142c0240a2103e6000050244c038d5001800068cf0380a074066000090680e028110198000e0140380a598366000050240e11024019800014091300e048006000230500e0041d0e58050240203826594007
  | 6, 3, 2 => 0x91300e00459001800200050240e0a4166000050256d0281d0198000241a0380a074066000090500e048d1001800014094842f028006000090516c1bc0a001800014091300e5ac006000050b0020296a0018000141403969058366000050240e4980a0018000510b0380a0743660000502414038192298000140903801074276000050240e168160018005a00502408004006
  | 6, 3, 3 => 0x142c0241427800055c000500e0283a0743660000502414039700018000142c024140cc006000090e04c0380a0018005bc09038010741560000502408004840018000141f038011b0006000b7200050244c0298005a0090ac0e06400600005024142181011d8000f42c024140f0006000050380a0756e001800014091300e4cc0060b0ce0241404800055c00014090080e078006
  | 6, 3, 4 => 0x51d00905173001800024220380a05447600005024810dc1d001800014091a00e028006014090080e004005c9c000142c0241424400600005024140383b0018000140903837504006000050b0090bc0a00180001409028840404760000512814038190018000140c0244c028006000050b0090d00a001805024140481d040067000050240e07571001800024250380a164006
  | 6, 3, 5 => 0x50243403886001800014090380149c006000090880e028110558000257a0380a074156000090c40e028590018000148948402028006000050500e05979001800014095e008004006000055dc1f03801001800014140385d1c4006014090080e09824001c000241a0380a5d8066000050240e029750018000f42c02414028006000091bc5a074590018005d00c02414028006
  | 6, 3, 6 => 0x50b01f0041d00180001409050191540060140908c1402001001c00014095f00a074106000050240e0cc84001800030090504d2180060000502414420190018000244c03c0e02800608c140380a054361f5c090500e048150d87d7000050244c0390d0018005ec4a0500e028156000050241403947001800200050500e1dc71600005024140381909d8002000502414039016
  | 6, 3, 7 => 0xa80b0020281d00180022c090500e028396000050251f0c40a0018000140e1681d1c4006000092400e028590018050b0090500a0f8507000050240e50c1d001800200090500e0645960000c0240a13484001805024140981d000107000050b0890080a001800014091300e098006000b701409050770018000140202811154006000050500e05c16001800024220380a074156
  | 6, 3, 8 => 0x90ac0e0282711d800608090500e028156000052b42c0080a001800014020380a604006000090500e0281d601800014090517f07410600005224020388600180020005024140390a60000c024140486c0018000500e0c0161c4006000050b00913086001800014ce0240e1680060000502414028100a18005f8050240e0780060000c024140281d5f58003b8090500e0282a6
  | 6, 3, 9 => 0x90500e06589001800014091300e620006000230500e029870e5800014090500e618006000090680e029850198000242b0380a044276014090080e02800035c0001409051843340060002c02414278590018000142c05002278006000050240e53c1d001800014090500e2ec0060017e0244e0380a001800014090500e60c0060001f0ac0e0281d09d8002000502414020016
  | 6, 3, 10 => 0x50244c0398e0018000242b0380a074276000050244c0398d0018000242b0380a108276000090380a0758c0018000244c1bc0a164006000050240e078000198000140e028791c4006000050b0020046c0018000158b0380a074006000050240e0dc110018000144c0381e1c4006000050241418c1d62980001409484140640060b0140081207400055c000140903837000476
  | 6, 3, 11 => 0x50240e0dc1d0018001d0230500a07439600080014090500e0cd8000142c024140483e6000050240e00400035800014090880e06400600005024140398f00182c22c090500a000157000050b409050010018000144c038191c400600005030020041d0018000142c02414078006000380500e029490d980002414038a61640060000502414020440018000140903821080006
  | 6, 3, 12 => 0x50b0090503c001800264230500e1740060002e0b0090500a001800024140385d16400600080030090500a1358000141f03801134006000050b0090bc9e001800014091300e1c8006000050b00902991001800024140481d05410600005640020380a0018005a0050240e078006000050b009050190018000142c008cd074006000090500e2b05900180020005024340380a6
  | 6, 3, 13 => 0x1950240e0041d0018000144c0380a1c4006024020381204400055c000240e074b51640060140905008004000d9c00014090500e650006000090385a1640011d8000240e004b21640060008002414038771658000241403830064006000050240e0059300180001409038011e4006000050244c039030018000f42c024142780060000502414648010018000142c05040058006
  | 6, 3, 14 => 0x50244c03998001800014090080e0ec006000800142c0244c029800128140380a1b0156000800141f03801075800014090381921000600005024140481011d800014090500e3e00060000565c140380a0758000142c024141780060000c0241207484001800014090500e3dc006000090385a044590018000500e0c040058006001960241a0380a075800014090381e210006
  | 6, 3, 15 => 0xc024140298700180001409038010759a600005664090500a041800014090940e17800600005024144209e0018000240e168c516400600080014091300e219800014090500e398006000380500e0286c0d9800014091300e0040060000502431038190018000240e1681d164006000050384005884001800014095e00e07800600080014890080e029800014090c40e078006
  | 6, 4, 0 => 0x14090509e154006000090399e0759d001800024220399c074156000050240e0059b0018000142c02414120006000050240e17884001800014230d00e028006000050243403812001800014090940e028006
  | 7, 0, 0 => 0x50240e0448621000700005024140385320c007000056840e0281d680007000090506f028111640070000522c090500e218007000090500e0c01d218007000090500e02807074007000050b0095f00a074007000050240e24c162100070009d128140380a07415700080014090500a074557000090381207484164007000050b0090500a074d8700005224090500e004007000050511902840074007000050259f0500a074007
  | 7, 0, 1 => 0x502402038120440070000569c090500e02800700005024140380a001a67000050241403988074007000050500e0281d1c43970000502414038d569400700005690090500e06400700005025320500e0040070009922c090500e0280070000502414039a307400700005024230500e064007000050246b0380a68800700005024140380a37c007000050241403811634007000052fc4a0500a074007000050240e1d81d210007
  | 7, 0, 2 => 0x5258090500a154007000050240e02837074007000090380a0c01d21000700005338090500e02839700005024140381d6b40070000502414038016b000700000014090c40e028006000f5014090500e0640070000502414038016ac00700005024140080e1c800700005024140281d6a8007000056a4020380a0740070000502414039a8074007000050240e04821074007000050244c1380e0280070000508c020380a044007
  | 7, 0, 3 => 0x50b0090500a00028700005024140381d63400700005338090500e078007001680242b038120740070017e014091300e028007001b0024140380a0740070000502414038016bc0070015d014090500e0281d7000090500e029ae164007000090500e028fe16400700005025210500a134007000090396b07484164007000050500e0046c1c4007000050240e00416210007000050b0090500a0640070000522c090380a210007
  | 7, 0, 4 => 0x140905002038120800080000502414038120002a700009039330748416400700080014090500e6bc867000052ac140380a524367000050500e048201c4007000050500e0641d1c400700005024140d00e028007000054e00e0281d1c4067000056d0090500e028007000053f0020380a058007000090500e029b3164007000050241403893001b27001b120005024140380a7000050241403903000477000056a41403853074007
  | 7, 0, 5 => 0x5024140380a6e800700005338094e00e0280670000502414039b90740070009908c140380a61c007000051281403812074007000050b0090517f074007000050500e029b81c4007000090500e0298716400700005024140380a6dc007000051ac0e0281d1c4007000050241403903044007000090500e029b61640070000008c140380a07439600005024140381252400700005024140381d6d4007000050500e074a71c4007
  | 7, 0, 6 => 0x50257803801058007000050b0ce0500a1c400700005024220380a13400700005338090500e29c007000090500e6fc1d16400700005024140380107439700005024350380a074007000056f8091300e02800700005024140380a6f4007000050500e3341d1c400700005024140380a6f00070000502414039bb074007000090506f028c5164007000053f0091300e028007014ce024020380a000068000050247b0380a058007
  | 7, 0, 7 => 0x5024140380a3ac00700005024140380a71000700005024140380a70c00700005338090500e334007000050241403801001b27000090500e0484d16400700005708020380a074007000050241403872074007000053381f0500e02800700000200050241403819600005024140393a07492700005338091ac0e02800700005025c10380a07406700005024140381921800700005700091300e028007000090500e0486c000157
  | 7, 0, 8 => 0x50240e028192100070000533814039ca0280070000502414038120742770000502414039c963400700005025c80380a074007000050244c0389302800700005024140390307400700005024140386c3080070008001409484140281d7000053381433c0e02800700005025c70381d634007000800142c0241402847700005718090500e028007000050500e0047171400700005024140387613400700080014dd024140380a7
  | 7, 0, 9 => 0x5024140380a3440070000502414039cd0580070140908c1403801058008000050500e028406b0007014090080e0041d000068000051d0140080a074007000000244c0380a164006000050253803801074067000800142c0241402811700005348090500a07400700005024140380a075cc70000503801074710000670000502414039cb02800700005050020281d000107000050b0140080a058007000090080e0041d164007
  | 7, 0, 10 => 0x50246b0380107400700074024140281d164007000050240e02993210007000050240e00424000067000050244c0380a000067000050b0140041d1c40070000533814038861c4007000f50241403812058007024230500e0284d0001580007e024140383007400700005024140381d73c007000090500e02830134007000090500a074590001070002c0241402816164007000050241403819738007000050241442012074007
  | 7, 0, 11 => 0x502414038ae058007000050241403812740007000090e0140380a524007000050b009050010900070142c338090500a000158000050b0090504c02800700005024140481d154007000090500e029411640070009d024140380a1b01570000533809038010000670000507c140380107400700005050022040a07400700080014140380a058717000090380a1681d16400700080014090500e029c57000991d0230500a074007
  | 7, 0, 12 => 0x50240e0281d74c007000090500e4cc4d164007000000142c0241427800600080014ce0244c0380a700005050cf0380107400700005224140080e02800700080014090500e218477001d2014090500e0280070006a024140381207400700080014090880e0281d7000050244c0380a004007000050b0ce0241400400700005024220380a2bc00700005025380500e06400700009050810281d16400700005744090500e028007
  | 7, 0, 13 => 0x168014091300e0280070000502414038762bc00700005024140380a760007000050241403998074007000050240e5add7210007000053681f0500a07400700080014090500e24c167000050b0090500a758007000050b0090514e074007000050b0090500a2bc007000050500e7541d75000700080024140381207459700089024140380a164007000050500e028c51c4007000053380e028841c4007001680140e0041d1c4007
  | 7, 0, 14 => 0x53f00e0281d32c007001680242b0390d074007000ff014090500e06400700080014090380a210477000050b0091180a044007000094c8140380a16400700005024140281d001da700168014ce0240e0040070002c024140481d000157000b7014090500a058007000090500e0588616400700005764140380a0743670000502414038936b092700080014090500e1d81d700080014090500e044867001680140903801090007
  | 7, 0, 15 => 0x5338095200e028007000050500e029dd1c4007000050240e029dc210007000050b0090501d30800700080014090380a044847000800148b024140380a700080024140380a0c01d700005024140380a76c007000050251d0380107400700005374090500e174007000050241403801074007000090500e029ac164007000050241403801108007000050240e074c20000670142c024140041d00015800005024141300e218007
  | 7, 1, 0 => 0x51f8090500e064007000050240e028291b00070242b0080e0281d0001580000502414039d6218007000090500e029af164007000052ac140380a1b03670000502414038af21800700005024140381d77c0070000503801074841c400700005778140380a0740070006a274090500e0281d7000090500e048000547d7000140380a1b071164007000050241403875000477000090380a0588416400700080014090500e004167
  | 7, 1, 1 => 0x800241403933074597000050500e0281d394007000050240e029e3210007001e2014091300e028007000050241403875044007000050b0090500a20c0070000502414038d51b000700005368090500a074007000050241403819000367000050240e004242100070009d024220380a074157000050244c0380a210007001e120005024140281d700005338090500e120007000053380952c0e028007000057801433c0e028007
  | 7, 1, 2 => 0x5338090380a540007001e6024140380a074007000051f81403853000477000050500e0284000047700005024140381d794007000050244c0380a0009270009d0b0090500a074157000050b1a10281d210007000050b13602414028007000050080e0281100036700168014090381d308007001680242b03826074007000050241403801314007014090500e028150d87d800005790090500e028007000053380903801210007
  | 7, 1, 3 => 0x50b0090500a7ac007000090501a0394507400700005374090500e048007000090500e0281d16439700005220090500e14c0070000502414038017a8007000053f0ce0080e028007000050240e029d6210007000050500e7a40a1000070009d0241403876074157000050240e5381d210007000050240203826074007000050240e028af21000700005025e80380a0740070000579c090500a074007000050241403893249b27
  | 7, 1, 4 => 0x90381207484000157000050b0140281d32c007000055e00e0041d1c400700005024140390d074277000051f81403853044007001ed014090500e1dc007000050500e0284004400700005025210501207400700000014090500e1740060000502414039d5058007000050b0140281d7b0007000050b00905012000477000050240e0299b2100070009908c140380a0743970142c024140281d054108000051ec0e0281d1c4007
  | 7, 1, 5 => 0x50b00905012044007000090500e0281d7c000700005338091ec0e02800700005025780380109000700005024140384405800700005024140387507400700005025781300e02800700005024140392e7ac0070000502414038164180070009d024140380a0547d7000050241403886001ef7000090500e02859001b2700005024140396b1b0007001680242b0380a05800700005024140380a001ee700005025e00500e028007
  | 7, 1, 6 => 0x9051f41bc0a16400700005024de0380a0004770000502414039331b0007000050241403812714007000050240e074c2210007000050247b03893074007000050244c0380a0002a7000090500e0046c164007000002000502414038776000050241403844075f3700005338095e00e004007000050241403883218007000140380a1c5c51640070000502414038867c8007000050241403801774007001f1014090500e028007
  | 7, 1, 7 => 0x5024140380a7e000701423050020380a05800801409050020381205800800005050e80380a074007001f7014090500e028007014090ac020380a000478000050b0090500a0743e7000ce3b8090500e02800700005025f60500e02800700005128140380a0580070009d024140381d218157000050241403893248477000050500e048161c400700080014090500e0281970000502414039f5028007000054d8090500e218007
  | 7, 1, 8 => 0x50240e0041d6740070000502414038867ac007000050b0090500a7f40070000502422038120740070000502414039fc074007000050500e02840074007000090e0140380a1b0007000090500e04820164007000050b0090500a7ec00700080014090500e028287000053f00203801074007000090500e0641d16400700005024140390d7e8007000050500e0281d7e4007000094e00e0281d164067000b720005024140286c7
  | 7, 1, 9 => 0x9908c140380a0004770009908c6b0380a07400700080014090500e02a007000050b0ab0500a07436700005025ff03826074007000091ac0e0281d164007000f50500e0481d1c400700005338091300e048007000052ac090500a074107000050240e02883210007000050500e7f80a1c40070000502414038930449270002c0500a0747116400700005024f20500e02800700005024de0380a044007000090500e074a7164007
  | 7, 1, 10 => 0x5024f60500e028007000090500e3341d164007000056642c024140280070009d0240e0281d21015700005338090500e3cc007000054d8090380a210007000050241403a01074007000050b0ce0500202800700005030090500a1b00070140908c14038010900080000502414038930754a7000050500e0044d1c4007000050b00902829074007000050240e24c290580070001f0500e0281d164007000050240e3541d000067
  | 7, 1, 11 => 0x5025780381d3080070009908c140380a04400700005025320080e00400700005024140380a0582770001433c0e0281d164007000050241403812810007000f5338090500e048007001ed200050500e0287170002c338090500a164007000050240e02844074067000050241403a03074007000050b009050d5074007000050500e2b81d1c400700005052020380a074367000050247b0380107400700005024142040a504007
  | 7, 1, 12 => 0x5820090500a074007000090380a0c02907400700005024de0380a074007014090500e0041600036800005024144200a058007000050240e0281d81c00700005338090500e2b800700000014090385a074006000050241403a06074007000050500e0288e1c400700005338095700e02800700080014ce0500e028717000050240e04884000477000050240e028847ac0070008001605024140380a70013020005024140380a7
  | 7, 1, 13 => 0x50b07002414028007000b7014140281d1c4007000140381d21871164007000050240e04811210007000050260b0500a07400700005024140380a61c397000050500e029851c40070000502414038202180070000502414039fd21800700005828090500e028007024230500e0481d0001580000522c090500e0480070000502414039fb218007000090500e0c0120740070000502414824010740070000538c090500e004007
  | 7, 1, 14 => 0x90500e02842164007000050240e5ac01074007000b77b40502414028007000050b0140080107400700000024140383005800600005024140390d1b0007000090380107459000067000050240e0a41d218007000050241403a0c074007000090500e0484d000157000050b0090516b074007000050b0090500a278007000052ac140381d2183670000502414028161540070142c050020281d000158000053e4090500e028007
  | 7, 1, 15 => 0x583c2c0080a0740070000507c140380a3f8007000050b00905133074007000050240e029fd210007000050b0090500a0003e700080024140380a0585970b0090500a0481d000158000050240e029fb210007000050240e5ac840004770000502414039fe004007000b7014ce024140280070002c024140041d164007000ce0241403886164007000050241403a0e074007000050240e0281d834067000050240e0281132c007
  | 7, 2, 0 => 0x5024141bc0a044007001680240e0041d164007000050240e3541d21000700080014ce024140380170000502414038191c4007000050240e5ac112100070002c024380500a07400700080014090500e00424700080014090504c0380a7001ed200050241403801700005024140380a840007000052ac0e0281d2103670000e0281d2107116400700005024140384d30800700005024141bc0a000477000800141403801074717
  | 7, 2, 1 => 0x80014090500e029d6700080014090500e5381d700005024140380a84c00700080014090500e028af700005024140380a84800700005338090500e0288a700005024140380a002117000050246b0380a61c007000050080e028111c4007000090500e0281d21c007000051c0090500e2180070000502414038012380070000502414038261b0007000090500e028c5164007000ce0240e02884164007000050b0090500a530007
  | 7, 2, 2 => 0x50500e02871854007000051c0090380a21000700005024140381206400700005024140380a7382a7000094e01a0380a07406700080024140381207415700005024140281d054107000051c0090940e028007000050b08c0500a07400700000014091300e078006000b70140905001074007000051f87b0385307400700005024140381916400700005024140380161400700005024140380a8500070009d024140380a134157
  | 7, 2, 3 => 0x52582c02414278007000050241403a18074007000090500e029dd164007000050b0090506c218007000090501a0380a000477000090e0140381d218007014090080e02826074008000050500e075061c4007000090e01403894074007000b72000502414074867000050241485c1d218007000090500e0293a074157000050241403a16074007000050240e5ac1d210007001680ac0e0281d1c400700000014090380a1e4006
  | 7, 2, 4 => 0x5338090500e418007000050240e4cc1d21000700005030090501d218007000050b0090510d07400700005024020380100047700005024140384409000700168338090ac0e02800701409050020380a0002a8000050500e029491c400700005024140380a17400700080014090500e074c2700005024140380a86400700005024140380a6cc007000090380107484164007000050500e028710002a700000014091300e064006
  | 7, 2, 5 => 0x90e00e0281d2100070016801409038013f800700005025210500a058007000b7200050240a0748470b0090502b0281d000158000fc0080e0281d164007014090080e028110001580021c024140381207400700005024140280004047700099030090500a07400700005024140380a6d80070000586c090500e02800700005024144640a07400700005024140380a86800700014068cf0380a074007000090501a0380a044007
  | 7, 2, 6 => 0x21e014091300e028007000050261d0380a0740070009d024140380a2bc157000140380a13471164007000053384a0500e0280070000533814038121c40070000502414039bf07400700000014880500e14c00600005024141bc0a31400700080014090500e02883700080014090500e028777000050240203801044007000051f814039fe14c007000050b08802414028007000050b0090286c210007000051d0090500a000477
  | 7, 2, 7 => 0x50240e02a2421000700005024140381688c00700005888140380a074007000090500e0281d884007000051d0090500a044007000051f80903829074007000091ec0e0281d164007000050240e0282913400700005030090281d210007000050240e0981d000067000052ac140380a13436700005024140381d88000700005024140281100010700005024142040a000477000050b0090521f0280070008001536024140380a7
  | 7, 2, 8 => 0x50241403a28218007014094c8020380a0000680000589c090500e028007014140080e02816000368001680242b0380107400700005024142040a04400700005024145b40a074007000050500e0281d1c4277000090501a0380a07400700226014090500e02800700080014090500e04847700080014090500e029eb70000502414038d5134007000050b00905026074007000095e00e0041d16400700005024140380a894007
  | 7, 2, 9 => 0x5024140ac0e06400700000014091300e0280060022c20005024140380a700005220090500e218007000050240e1b08621000700005024140380152400700005338090500e028277000090506f0286c16400700080014090500e0481170000502414038010002a700005051080281d1c400700005024140394507400700005024140380a8ac00700005024220380a0580070022a024140281d1640070000502414038128a4007
  | 7, 2, 10 => 0x50240e4341d21000700005024140396b134007000050240e0285a0740070000533809051080280070000502414038760580070002c050020281d16400700005024140380a001297000090500e4cd251640070022f0500e0281d8b8007014090500e00424000368000050b0091300a074007000051281403801074007000050241403a2d028007001680140903826074007000090500e0481616400700005024140386c634007
  | 7, 2, 11 => 0x58cc140380a074007000800500e0281d1c459700005220090380a210007000090500e0044d164007000050500e0296907436700005338090500a15400700080014090500e029fd7000050b0090500a0758a700232014090500e02800700080014090500e029fb700005024140380a002317000090500e7f80a164007000050241403924064007000050240e0041d00230700005024140380a50400700005024141300e048007
  | 7, 2, 12 => 0x52ac090500e0640070000522c091300e028007001ed200090500e028597000090500e04820000157000050241403a370740070000502414038127580070009908c14038ae074007000090500e0283005800700005338090500e2ec00700080014090380a0a41d70000502414038122bc007000090500e2b81d164007000050241403933134007000050b0090500a8d800700005024140380a076357000050240e02884002347
  | 7, 2, 13 => 0x50241403812120007000050240e0981d210007000050240e8f01d210007000050263b1300e028007000090501a0380a5d8007000090500e0288e164007000090e0140380a13400700005024140380107427700080338090500e02859700080014090500e3541d7000b720005024140284d700005024140390c074007000090500e074a7000157000050241403a3a028007002390500e0281d8e0007024140381207400054368
  | 7, 2, 14 => 0x5220090c40e028007000090500e0298516400700005024140380a0e4477000090501a0380a07406700005030090500a134007000050500e14c1d904007000050246b0380a0743970000502414039031b000700005024144200107400700240200090500e0481d7000050263f484140280070023e2dc80014090500a7000050263d0500e02800700005025ff0380107400700005025320500e028007000050244c0381d218007
  | 7, 2, 15 => 0x5024140281d0400670011c014090500e0281d7000050241403a4607400700005024140380a04439700080014090500e5ac1d7000050241403a36218007000050b0090500a3f40070008001470024140380a7000090500e0481d00245700005024140041d154007000050500e6bc861c4007000050241403a44002437000b7024140281d164007000059081403958074007000050241403875524007000090500e4cc16164007
  | 7, 3, 0 => 0x50241403a4a07400700005338090500e478007000053582c024140280070000001414038191c400600005024140381220c007000090500e074a7634007000800241403801074597000050244c0380a078007000050b0090501d634007000050b0090748621000700249014090500e24c1d7000050241403934074007000050b11d0500a07400700005024149200a07400700005024140380a91c00700005024140380a6bc007
  | 7, 3, 1 => 0x5024140390d134007014090080e0280001847800005024149380a07400700005024140281d93400700005025380380a018477000050500e0281d5e40070009d024140381207415700005024140380a4f4007000054d8230500e028007000054d8090500e0480070007c0140903801074007000050241403a4c0280070000592c090506307400700080014090500e4cc1d7000050244c0380a0000d700005024140080e064007
  | 7, 3, 2 => 0x1680240e0281d54c00700005024140381d9440070000502414038127ac007000090080e02811164007000050246b0380a00047700005484140281d1c400700080014090500e9400a7000800142c024140286c7000050b0090502f02800700080024380500e0281d7000050b01402871000477000050241403a4f0740070000502414038a700047700005374140380a1c4007014090500e048000d8478000050240e02a36210007
  | 7, 3, 3 => 0x502414038ae61c007000800140c024140281d700000014090500e1c8006000050241403a530740070000502414038cd000477014090080e02811000068000054ec090500e028007000050500e9481d1c4007000054e0cf0380a07406700005025380380a0440670021c024140382607400700005024140380a0013e7000050244c0380a0640070000507c140380a00047700005024140380a074397000050b0ce02414064007
  | 7, 3, 4 => 0x50241403a58074007000050241495c8102800700005024de0380a524007000050244c0380a1e40070000507c140380a04400700005024140381e07400700005024140380a958007000090506f0748616400700005954140380a07400700005050cf0380a000477000050246b0380a044007000053380948414028007000050b014028111c400700254024140380a07415700005024140381129c007000050240e0041d054067
  | 7, 3, 5 => 0x5339280500e028007000050500e02817074007000051f81442053074007000800165b024140380a700005024140381900015700005050cf0380a04400700005024147d06f028007000050b00905103074007000090500e07506164007000053f1320080e028007000050241403826134007000059681433c0a07400700005220140380a14c007000055d02c024140280070000502414038cd044007000050241403812964007
  | 7, 3, 6 => 0x59800e0041d1c4007000050265f0381d418007000091bc0a074841640070000502414038127f4007000053384c0380a1c400700005024149780a074007000050241403a5d0740070000502414038127ec007000052580c02414028007000090500e0294916400700080014090500e1b0867000050241442053058007000050500e21871000477000090500e028590002a7000090525c0281d164007000050880e0281d1c4007
  | 7, 3, 7 => 0x50500e044861c400700005374090500e004007000050240e0482907400700005338090880e02800700080014090500e4341d7000050246b0380a07400700005024140381d988927000052ac14038120743670142c0241402800054478000050500e24c161c4007000050241403a6121800700005024140381d29c0070004a0500e0281d164007000050240e00400018477000140381207471164007000050240e0758d210007
  | 7, 3, 8 => 0xce0241403812164007000050265a0500a074007000050b0090504d21800700005024140281d0409270000502665038010740070000502414038cd07400700009050220380a0741570000502414039e9028007000050252105001074007001ed0142c02414028007000050240e9900a074007000050240e0041d00263700099014091300e028007000050b00905001000477000050500e1d81d1c40070000507c140380a074007
  | 7, 3, 9 => 0x5024140380199c007000050500e028710007d7000050b0090500104400700005338090500e1d800700005338090381921000700005050cf0380a0740070000001409038290580060008001488024140380a700080014090380a1b0847000090501a0380a6140070142c0241402811000158000050380a21071000477000050240e029b72100070000502414039c321800700005024140381d998007000050240e00411000067
  | 7, 3, 10 => 0x50b0090284d21000700080014090500e0981d70000502414038751b0007001680242b0380a3f8007000050b13205002028007000050500e004161c4007000090500e0281d164277000050241403801714007001680141f03801074007000050380a044841c40070016801409038010004770008001409052680380a700005024140396b7ec00700005338090500e4b80070000522c140380a1c4007000140380a0c01d1c4007
  | 7, 3, 11 => 0x99ac140380a07400700005744090500e218007000140393307471164007000050246b03a6a07400700005024140395808000700005338091300e00400700005050020281d154007001ed014090500e218007000050240e40c1d21000700168014090380104400700005024220380107400700009051080281d164007000ce024140380a0c0007000050500e9a41d1c4007000051c0090500e0480070000502414038d1218007
  | 7, 3, 12 => 0x800142c02414074867000050500e028719c4007000b720005024140481d700005024140380a00270700005024140380a9bc007000ce0241403933164007000ab0e0140380a07436700005024149b80a07400700080014091300e0281d7000051f814038531b000700005024144e41d000107000050500e028401b0007000090500a07455164007000050b0090500a0757d7000050b0090500a040477000059b4140381d9b0007
  | 7, 3, 13 => 0x502414038010007d7001680140903801074007000809d405024140281d700005024140384d634007000050500e02a741c4007000059cc090500e028007000050240e13486210007000050241403a72074007000090500e028e4164007000090506f0284d164007001ed014090380a210007000050b009050121b0007000050240e0dc1d000367000090500e04816000157000050240e00484000477000090e01403812074007
  | 7, 3, 14 => 0x90500e9dc1d164007000053f0090500e064007000050241403816308007000053f002038cd07400700005024140380a3f8277000800140967c140281d700005024140390335c00700005024149d80a074007000050240e00411210007000053f0020380a00047700080014090500e02a367024230500e0041d0001580000503009050120740070000522c090500e004007000090500e0c001074007014090500e00416000158
  | 7, 3, 15 => 0x5025480380a074007000053f0020380a044007000050241403a7a074007000090500e028309e40070000502414038931b0927000052582c02414218007000050500e028191c400700005024de0380a1b000700005700090500e0640070000502414039db218007000050240e0041d9e0007000050240e029d8210007000059800e0281d7b0007000800142c0240a07484700005024140380a7a8007000056f8090500e064007
  | 7, 4, 0 => 0x50241403848074007000090500e02a7f164007000050254b0380a074007000090500e0281d9f81570000502414038ae074397000090500e6bc8616400700005025780380100047700005024140380a724007000050240e028849f4007000050241403a7c074007000050247b0380a00047700005024141380e02800700005224090500e0ec007000059ec140380a074007000050241403a6a07400700005025c70380a074007
  | 7, 4, 1 => 0x502414038169b000700009764140380a07415700005024140393a080007000052582c0240a21000700005024140380aa08007000050241403a81074007000050240e0041d2100070000502414038930640070009908c140380a1b00070142c024140281d0540680009d024140380a058157000050247b0380a044007000090502b0380a0742770000502414a000a0740070140c024140281d000108000050b00905075074007
  | 7, 4, 2 => 0x52ac090500e0282a700080014090381d21884700080024141bc0a074597000050241f03801074007000050244c0380a7ac00700000024140381916400600005024140380107800700005024220380a4f0007000050240e0281d540007000050241403903134007000050240e0041d0028470002c030090500a13400700005024140380a1c8007000050500e0281da0c007000000142c024140283e6000050257803801044007
  | 7, 4, 3 => 0x5026860500e028007000050b00905053058007000050241403969074927000050b0090500a002437000050241403837074007000050b0140080a00047700005024140380aa14007000050b07e05053074007000050241403819000067000050b01402840074007000050500e24c400580070000502414039fe06400700080014091300e02800700005220090500e048007000050240e0486c21000700080014090500e0758d7
  | 7, 4, 4 => 0x50247b0380a074007000090500e0c01d000927000050241403a8907400700288014090380107400700005024140387707400700009484140281d164007000050500e40c53074007000f50241403812000477000050241403801a1c00700005024140281d0006070002c024140285900047700005024140382608000700099374230500e02800700005224090080e0280070140908c1403801000478000dd024140380a164007
  | 7, 4, 5 => 0x7c0242b0380a074007000140380a0c040074007000f5024140381204400700005024140380100028700005024140380aa300070002c0241402811164007000050240e0281d4fc0070000502414038ae00047700080014ce02414038197000050246b038ae07400700005024de0380aa2c007000050b0140080a0440070000583c091180a07400700080014140380a1c4477000050241403819004007000090528a0281d164007
  | 7, 4, 6 => 0x5024140381da400070000502414038ae04400700005024148240a074007000050268f03812074007000050500e00413074007000140380a05871164007000050240e5ac6c21000700005025380380a614067000050b0090508f074007000090500e029c5164007000058a8090500a074007000050500e02871a3800700080014090500e02a8d700168014090500e06400700080014140380a044717000ee024140380a074007
  | 7, 4, 7 => 0x507c2b0380a0740070000502414038860024370000502414039af418007000090500a07459002937000050240e0282905800700005024140380a076927000050240e1d41d2100070000502414038cd23800700005024141bc0a1b0007000050500e1001d218007000052ac140380a058367000000140905008004006000050b00905093074927000800142c024140284d700005024140380aa44007000050b0093780a074007
  | 7, 4, 8 => 0x50b009051620740070000533814038011c400700295014090380107400700005024140381d3cc007000ce0244c0380a164007000090ac0e0281d0540670000502414038d5058007000b7014090500a00047700080014090500e40c1d7000090500e2185900047700005026940500a074007000050500e004241c4007000050241403933494007000050504c0380a1c4007000090880e0281d164007000050244c03812074007
  | 7, 4, 9 => 0x50500e5381d1c4007000050380a1001d210007000b7014090500a04400700005024140380aa64007000050500e028af1c4007000090500e1d81d164007000050b009029fb210007000090500e0448616400700005050cf0380a614007000990b0230500a0740070000502414039fe02800700000014090500a040476000090500e24c1616400700298024140381d63400700005024140381da5c0070000502414a580a074007
  | 7, 4, 10 => 0x50b0090481d210007000140381207471000157000055ec090500e02800700080014090500e028247000090380a2105900047700005024140381921000700080014090500e0044770000502414038ae07400700005024140381da68007000050240e14c16210007000050240e028840024370000502414038128d8007000050255c0380a074007000090500e24c30074927000050500e029d61c4007000051f80e14c1d210007
  | 7, 4, 11 => 0x80014090500e0041170029d014090500e0280070008b024140380a16400700005024140381900092700005338092340e0280070002c02414028c5164007000050269c0380a07400700005338090500e538007024140080e0481d00015800005024140396b058007000090529b0380a074157000051c0140380a00036700080014090500e13486700005024de0381d2180070004a0500e0281d000157001e2014090500e064007
  | 7, 4, 12 => 0x14090500e00424000158000050b0090500a5a8007000050500e074c21c400700005024140393305800700005024140380a0542a7000ce02414038120001570000502414a880e028007000090500e1681d164007000090500e00416164007000050241403aa1074007000050241403aa0074007000090501a0380a1b000700005318090500a07400700005024140380aa7c007000090380a044841640070000502414a780a074007
  | 7, 4, 13 => 0x90e0140380a05800700000014090500e0cc006000050241403824308007000b72000502414028167000050240e7ec8621000700005a90020380a074007000050240e24c1d21092700005128140380a07415700005024141300e00400700005024230500e17400700080014090380a1348470000502414a8c0a0740070000502402038011b00070009908c140381d218007000050240e23c1d210007000050241403958058007
  | 7, 4, 14 => 0x50b0090500a6b8007000050500e028831c4007000050b0090500a3f800700005024140380aaa8007000051d0090500a1b000700005338140380a26800700000014090d00e028006000050b0095ac1d21000700005338090500e308007000050241403aa90740070000502414038cdaa000700005025780500e064007000380500e0281d000367002a7016a60500e0281d700005024140286c000107000050b009a9414028007
  | 7, 4, 15 => 0x50241403875134007000f502414038127740070000502414abc0a07400700005024140380a002ae700005030090500a05800700005024140390600047700005024140380175800700005024f01300e0280070000502414038012bc007000050240e5ac1dab40070016807c2b0380a0740070000502414038190002a700005ab0090500e028007001680242b0380a000477000050240e02aab210007000090506f0481d164007
  | 7, 5, 0 => 0x5025210080107400700005024140380a0748a700000030090500a13400600005025520380a0740070000502414038aeac8007000050b0090bc0a07400700005024140940e028007000090500e31486164007000050500e14c1d0014a700005024140381dac400700005024142040a1b00070009908c0e0281d21000700080014960b0090500a70009d0500e0281d1c415700005024de03ab0074007000054d8140380a1c4007
  | 7, 5, 1 => 0x9d338090500e028157000230500e0281d054367000090500e0481d05436700080014090500e0486c700005024140389320c00700196014094e00e0281d7000090500e6781d16400700005128140380a000477000050e0140380a074367000050500e04871000477000050241403811418007000050500e028717ac0070008c08c140380a07400700005024140281d002b370000502402038cd074007001680242b0380a044007
  | 7, 5, 2 => 0x5194140380a074007000090380a31484164007000051f81403840074007000051f814038531340070000502414ad40a074007000050500e02840134007000050240e0041d00027700005024140380aad00070003d0b0090500a074007000050240e02821074007000051d0dd02414028007000b30b0090500a07400701423050020380a000478014090500203812000478000050240e02a10210007000050b0090500a61c007
  | 7, 5, 3 => 0x50244c0380a14c00700005024140c40e02800700005024140390d058007000090680e0281d000067000050240e02a1321000700005024141bc1d218007000050b0090501213400700080015e7024140281d70000502414039ae218007000090500e028191640070000502414038fe2180070000502414adc0a07400700005128140380a044007000050500e048111c400700005ad8140380a074007000050241403840058007
  | 7, 5, 4 => 0x5024140399c07400700005024140380a09c47700005024140380120c00700005024140381d418007000050241403ab9074007000090506f4cc1d164007001ed20005024140387770002c024140680a07400700005ae0090500e0280070009d014091300e0280070002c0300905012074007000050241403a19218007000090500e02859000287000052ac1403903074367001680242b0380a108007000053f0020380a238007
  | 7, 5, 5 => 0x50b00905078074007000050b00900801074007000054d8090500e00400700005024140380a0002a700005024140381650800700005024149700a074007000050241403abc218007000050500e028201c4007000050500e029fd1c400700005024020380a108007000051f8140381d508007000050500e029fb1c40070000507c140380a07427700009052bb0281d16400700005024140281d002ba700005024140393a058007
  | 7, 5, 6 => 0x142c0244c028006014090500e004000d847800005024de0380a13400700005024144200a000477000807c405024140380a7000050240e074c2418007000050246f0281d21000700005025214c81402800700005024140392f058007000000141f03801074006000050240e029ae210007000050240e028fe21000700005af4140380a0740070009d024140380107415700080014090500e1d41d7000050241403987218007
  | 7, 5, 7 => 0x5338ab0500e028367000050241403abe074007000050241402855000477001ed014090500e04800700005024140382605800700000014890080e028006000ce0500e02871164007000050500e3541d1c40070019601409038010740070000502414038017ac0070000502414039d029c00700005128140380a07400700005024140380a044277000050241a0380a074067000050241403893134927000050380a0a41d1c4007
  | 7, 5, 8 => 0x50507a0380a0740070009908c140380a13400700005024140380a002c37000800147e0500e14c1d7000050240e02987210007000056f8090500e0282a700080014140380a1001d700005b08140380a07400700005024140200a004007000053580c0241402800700005b04140385307400700005338090380a0a4007000050241403ac007400700005024144200a044007002bf0241403812074007000050b0090500a504007
  | 7, 5, 9 => 0x50500e0281d584007000050500eb200a074007000090500e0481db1c007000800142c024140481d7000050b0890241402800700005b18090500a07400700005564090500e04800700080024140380a1644770000502414b140a07400700005024140281115400700005b10140380a07400700005024140380a1b039700080014090500e14c16700005338090500e35400700080014090500e02a437000090501a0381d218007
  | 7, 5, 10 => 0x56a414038e20740070000502414038017ec007000050240e029d7210007000050241407486000107000050b0090501621800700080024140380a0445970000502414b2c0a074007000050b02b0080a07400700005024140281db2800700000014091300e218006000052582c024140283e7000050240e0484d210007000050500e5ac1d1c40070000502414b240e02800700005024140380a074277000051c0140380a1c4007
  | 7, 5, 11 => 0x50241403acd0740070142c0242b0281d000068000050240e0a401074007000050500e4cc1d1c4007000052ac140380107436700005024140394121800700080014090500e23c1d700005338090500e5ac00700080014090500e8181d7000140380107471164007000a80b0090500a074007000051d0090501d218007000090680e0281d210007000050241403acc0280070000502414038017f4007000050b0094c814028007
  | 7, 5, 12 => 0xb7200050500a07471700009039331681d16400700168014090380107427700005024140380a74000700005024140382659400700005025380380a1b0067000052582c02414048007000050b0092540a074007000050b0090500a6b0007000090500e00424164007000050f42c02414028007000090504c0380a16400700005024140281db3800700005024142041d2180070008001608024140281d700080014093780e0281d7
  | 7, 5, 13 => 0xb77b480014090500a7000050b0090500a6bc007000051d0090281d21000700005224090500e21800700005338090500e4cc007000050246b0380a1b0007000090500e0481d002d07000051f8140385320c00700005024140381d2ec007000050b0140286c1c4007000050240a07484000107000050b00902816210007000380500e0281d1c400700005024140386c29c007000050b2cf0500a074007000ce0241403801164007
  | 7, 5, 14 => 0x5024141bc0a134007000b720005338090500a7000090880e0281d00015700080264230500e0281d70000502414038cd1b0007000050240e02941210007000052b42c02414028007000050241403812b44007000090500e029d6164007000090500e5381d164007000050240e0041d680007000090500e028af164007000050240e5ac4d2100070016f024140380a07415700005024140380a6040070000507c140380a1b0007
  | 7, 5, 15 => 0x9128140380a07415700005030ce0241402800701409484020281d000068000090500e0281db50007000051c0090500e00400700005024140281db4c00700005050cf0380a1b0007000090500e028306b000700005025320500e21800700005024140380a0cc00700080014090380a7ec84700005024810281d210007000ce024380500e02800700005030140281d1c400700005024140381db4800700005024140380a390007
  | 7, 6, 0 => 0x5024220380a074157000059800e028111c4007001b1014090500e02800700080024140380a31459700005025210500a000477000090500e02ad71640070021e014090500e064007000050b0090500a074397000050240e0041db5800701409050020380a00172800005026d50380a0740070000502414039ac218007000050241403a77074007000090500e1d81d00015700080014090381207484700005224090380a210007
  | 7, 6, 1 => 0x5024140381db7000700000014090500e078006000052ac140387507436700005338091300e07800700005025320380a210007000055dc1f0500e0280070000502414038166340070016f0140903801074007000090500e074c2164007000050500e1b0861c4007000050241403801b6c007000050240e05886210007000090506f02816164007000050241403ada058007000050244c03ad902800700005024140380ab60007
  | 7, 6, 2 => 0x50240e0a41d000927000050240e029ac210007000000300905012074006000050b009050011b0007000090e0140380107400700005024140380a49c007000050b0140287171400700005338090380a1e4007000b720005024140041d700005024140391e074007000050500e4341d1c400700005025210500a0440070008b024140380a000157000050247b0385307400700005024140380a9fc007000050240e0046c000067
  | 7, 6, 3 => 0x5030090500107400700000014090500e06400600005338090500e43400700080014090500e029ae700080014090500e028fe700005338091300e06400700136024140380a16400700005220140380a1c4007000050380a1b0841c4007014140080e028000d847800080014090396b07484700005024140381db78007000090e0140380a074367000090501a0380a134007002dd014090500a074007000090500e02883164007
  | 7, 6, 4 => 0x50b0090501d29c00700005024140381200243700005024140384407492700005024140381d218397000050b009050120800070142c024020281d00006800005024020380113400700005690091300e028007000050b00905019074007000050500e04840074007000050b0094e00a07406700005024220380a000477000050380a1002907400700005024231300e028007000050240e029af21000700080014090506f0281d7
  | 7, 6, 5 => 0x5230140380a07436700005024220380a044007000051d0090500a134007000050257a0380a074007000f5014091300e028007000050500e0981d1c4007000000141403840058006000050b01f0500a07400700009052e00281d16400700005024140284d000107000050b0091ac0a07400700005374090500e028007000090500e048590004770016801409038011b0007000090500e029eb16400700005b7c020380a074007
  | 7, 6, 6 => 0x90500e04811164007000055ec4a0500e028007000050500e2187171400700005024140382609000700005024140390305800700005024020380a2380070000507c0e02801074007000050241403a5207400700080014090500e029877000055dc090500e02800700005640090500e0280070000502414a280a0740070000533c0e0281d000067000050b009050cd07400700005024140387600047700005220090500e24c007
  | 7, 6, 7 => 0x50263b0500e06400700080014090500e0484d7000090500e0283000047700005024de03812074007000050240e24c29074927000050241403ae2074007000050240e94c1d210007000052acde0380a07436700005024140380ab8400700005024140387604400700005024140380a99c0070000522c090500e06400700005338090500e098007000050240e0281d210397000050b01433c0a07400700005024142040a134007
  | 7, 6, 8 => 0x54d8090500e0cc007000090500e02820164007000050380a21071714007000090500e029fd16400700080024140680e0281d7000050b014074861c4007000090ac0e0281d0002770022620005024140380a7000090500e029fb1640070142c024140481d00010800005024140281d00293700005024140393a076e37000090e01403875074007000000142c0080107400600005025380381d218067000051300e0281d1c4007
  | 7, 6, 9 => 0x50080e0281db94007000050266003801074007000054d8090d00e028007000090500e0281db92457024230500e02811000158000ab0500e0281d164367000050b0090041d000067000050b0090500a46c007000090500e028300440070000507c140381d2180070000502414421fe02800700000014090500e178006000050246b0381d21800700005220090500e004007000050240e0046c21000700005024220380a074007
  | 7, 6, 10 => 0x50240e02829b9c007000090500e3541d164007000050240e9741d2100070000502414028bd074007000050240e049fb21000700000200050244c0380a6000053f0020380a1b0007000090500e4cc59000477000050244c0380a218007000050241403ae6074007000050500e02a361c4007000050b0ce024142180070009908c140381207400700080014090080e0041d7000090500e0481d164007000090380a0a41d164007
  | 7, 6, 11 => 0x80014090500e0294170000507c0e0281d21000700005024140380aba400700005024140381907800700005026e80500a07400700005024140392e074007000050242b0380a0742770008001474024140281d7000050b00a074841c4007000050240e074a721000700080014090500a074107000800142c02414028167000050241403876074007000050240e0482021000700005050cf0381d218007000050240e0641d210007
  | 7, 6, 12 => 0x533c0e0281d2100070000522c090500e028007000090500e02830074007000050b0090500a3140070000502578038011b0007000050b0ce0240a210007001680142c02401074007000090500e048c51640070008001409050810281d7000050240e3341d210007000050240e40c37074007000050247b0380a1b00070142c02414028000547d80000502414ba80a074007000050240e028c3074007000090500e4cc11164007
  | 7, 6, 13 => 0x90e0de0380a074007000050241403a69074007000050240e5adfb21000700005338090500e620007000050241403894074007000050244c0380a73800700005258090500a0001070008001489024140380a7000050244c03801074007000090500e5ac1d164007000050241403aed074007000053f1210080a07400700005024140385a074007000090500ebb00a07400700005024140380abac00700070024140380a164007
  | 7, 6, 14 => 0x50241403af107400700005026f003801074007000090500e4e812074157000050240e0281dbbe847000050500e0758d1c4007000050381d218841c400700080014098f4140380a7000141bc0a0747116400700080014094c8140380a700005024140380a134397014090080e0280001828800005025380380a01828700080014090500e05886700005608090500e028007001e1014090500a074007002ee030090500a074007
  | 7, 6, 15 => 0x2c024140286c16400700080014090500e029ac7000050240e02842210007000090500e4cc12074007000050b0090500a774007000b7200090500a07459700005024140381dbc800700005024141bc120740070000502414038018d8007000050b0140080a1b0007014090080e048260740080000502414038126b800700005025381300e0280070000502414038123f80070000502414038e205800700000014090500e120006
  | 7, 7, 0 => 0xc024140281d1640070000533814038191c400700005024140380a07800700080014140380a1b071700080014090380a05884700005025c103801074007002f3024140380a074007000090500e0040707400700005030140080a07400700005338090500e634007000050b0090041d2100070000502414038190012370000502414038c5218007000053380903886210007000f502414038121b0007000ce024141bc0a164007
  | 7, 7, 1 => 0xc02414028120740070029501409bd80e0281d700005025380380a134067000050241403ab0074007000050241403801594007000090500ebd41d164007000056a4020380107400700000128140380a074156000053f02c0080a07400700005024140380a0000d700005024140381261c00700005024140399e074007000090500e4ccc51640070000502414038ae1b000700080014090500e029af700005026f40380a074007
  | 7, 7, 2 => 0x5024140380a064007000050080e0281d002f87000050246b0380a1340070000502414039c9218007000050500e1d41d000367000050b0140284d1c4007002f7024140380a074007000050240e028c521000700005024140384d29c00700005024140387505800700000014090500e1dc00600099014090500e06400700005025c70381d218007001680242b0380a074277014090080e0284d0000680000522c090500e120007
  | 7, 7, 3 => 0x5024140380a1e400700005024141bd3307400700005050cf0380a134007000051f8091300e028007000090501a03812074007000090506f0041d164007000b7014090500a1b0007000050b0095e001074007000090500e1b086164007000050500e40c1d1c40070000502414038cd13400700005024141300e0780070000502414039dd218007000050240e00400018287000050b0091ec0a0740070000507c140380a134007
  | 7, 7, 4 => 0x53f0020381d218007000050250e0500e02800700005338090500e40c0070000508c0203801074007000050500e0281307400700009bec140380a074007000090500e4341d164007000051f81403853058007000050244c0380a000367000000e0140380a074366000050500e028400580070000502414be80e0280070000502414aec0a074007000090501a038d5074007000090500e02859002f9700005024140380a64c007
  | 7, 7, 5 => 0x50240e0041dbf8007000050b0020281d000067000050500e0047100047700005024140380a001237000050240e029dd210007000050241403a2d04800700005bf4090500a07400700080014140380a1c5c5700005024141300e06400700005026fc0380a074007000050240e1681d16400700000014091300e04800600080014090500e9601d7000090500e02925164007000090500e028b2164007000050500e14c16000367
  | 7, 7, 6 => 0x5338140380a1c400700005814090500e0280070016f0242b0380a07400700130014090500e028007000052ac140380a504367000050500e134861c400700005024140381dbfc0070140908c0e0041d000068000051d0090501207400700195024140380a07400700088024140380a164007000090380a1b084164007001ed014140380a1c400700080014090500e0046c700005024140481d000107000050b00905012058007
  | 7, 7, 7 => 0x80014090500e04820700005024140380ac04007000f50b0090501207400700080014090500e0641d7000050b009051fe028007000050b002028010740070142c024140284d000158000050241420412074007000050500e004111c4007000050240e0044d00006700005024140396b75c00700005024140380ac00007000050247b0381d218007000090500e0281d340007000052ac142040a074367000050241403812504007
  | 7, 7, 8 => 0x80014091ac0e0281d700005024140380ac1c00700005024140380ac1800700005024140380a1780070b00c024140281d000158000000140903801074276000800142c0500a07471700080014090500e074a77000090500e0981d164007000050b00905001134007000050240e7340107400700005024140380ac14007001e222c090500e028007000090500e02b04164007000090500e02b0316400700005027020380a074007
  | 7, 7, 9 => 0x50241403a912180070000c024140ac0a07400700080014090500e3341d700005024140380a8a4007000090500e4cc1dc24007001ed200050b0090500a7000050380a134841c4007000050241403819120007014090ac020380a058008000800141f0500e0281d700005224090500e048007000050b009050ae074007000053780e0281d00036700005024140381dc2000700005024140389305892700005024de0380a058007
  | 7, 7, 10 => 0x9908c140380a05800700005024140390d3f8007001680242b0380a1b000700168014090380113400700005024140380a77000700005025320500e0480070000502414039cb004007000800141433c0e0281d7000050b0090500a23800700005338090500e66000700005024140380a0030b7000800142c338090500a7000090500e048000544770030a014090380107400700005024144580a074007000000241a0380a074066
  | 7, 7, 11 => 0x5024141300e028007001ed014090500e0040070000502414038126b00070000502414039fe218007014090500e028150d84780002c0241407486164007000050240e028296b0007000050241403b0c074007000090500e04811000157014090500e02824000158000050b0090500a61400700005025210080a044007000052582c0500a1c400700005024140386c418007000050b0140081d218007000091300e0281d164007
  | 7, 7, 12 => 0x50b0090506305800700005024140380ac38007000050241492012074007001ed2000502414038867000800140903801074067000090500e02a361640070000502414038126bc007000050b1a10500a07400700005128140380a1b0007000050500e0486c1c4007000050240e0481621000700005024140380a78c00700080014140381d218717000050241403b0d074007000050240e4cc5a0740070000502414038c2000477
  | 7, 7, 13 => 0x142c0242f028006000050240e7f80a210007000050248d0380a07400700005024140388e2180070002c0240a074841640070000502414038e2090007000800142c024140041d700005024140380a0759a700080014ce024140388670000502414c3c0a074007000054102c02414028007000050b0090509e074007000050b00905139074007000050241403811308007000230500e0281d000397000050b0020281d210007
  | 7, 7, 14 => 0xb7014090501d218007001ed200050240e028847000050500e754161c4007000000f42c02414028006000050240e2b81d21000700005024140398521800700080014090500e06400700005024140380a120007000800140e0281d2107170000502414038197ac007000050240e0044d21000700000014090500e0ec00600005c40140380a0740070009d024140380a05447700005024140380a66c007000f50240e0481d210007
  | 7, 7, 15 => 0x51b8140380a074007000050240e0288e21000700080014090500e028c5700080014ce0240e028847000805a0050240e0041d700005024140380ab5c007014960b0090500a000158000050241403ae1418007000050240e5ac16210007000053f0020380a1340070009d024140380a04415700005024140380a1b02770000508c140380a074397000050241403812074397000050b0090080a04400700005024140380ac44007
  | 7, 8, 0 => 0x156014ab0500e0281d700005024220399c074007000050240e02985210007000050241403b18074007000050500e40c4007400700005024144200a1b000700005024140380ac5c00700005027160500e02800700005c547402414028007000050240e0281dc50007000050241403b1307400700005024140381d308007000052582c02414004007000050500e1d41d1c400700005027120380107400700005024141bc0a058007
  | 7, 8, 1 => 0x50b0090501d418007000050b0091180107400700005024140380a1dc00700005024140380ac6c007000050257803801134007001680b0090ac0a07400700005024140286c154007000050241403b1a07400700005338090500e1d4007000090500e0758d16400700005024140380a077197000b7014090281d210007000090381d21884164007000050500e0487171400700005024140380a001ef7000050247b0380a134007
  | 7, 8, 2 => 0x50b0090500a524007000050253803812074067000050500e14c161c4007000050b0090500a0002a7000050271d0500e028007000050240e0041d418007000050500e028710024370007c08c140380a0740070007c024140381207400700005c70090500a07410700005128220380a074007000090500e0481d63400700005024140382029c007000050500e04817074007000050244c0380a1c4007000090500eb6812074007
  | 7, 8, 3 => 0x502538038d507406700005024140380a0e52a7000050b009c880a074007000052fc090500a07400700000024220380a07415600080024140380a1b059700005ab0090380a21000700005c84020380a074007000050241403876c80007000140380a1c459000477000050240e0281dc7c00700005024020381121800700080014090500e029dd700005024140381dc78007014090080e0481d000068000050269b0380a074067
  | 7, 8, 4 => 0x50244c0380a1640070000502414039ea308007000090500e029bd164007000051f8ce0500e14c0070000502414c8d0802800700005338140380a1000070000508c6b0380a07400700005024140380a7ac007000050246b03812074007000050240e02829000477000ce0241403819164007000800140903801074847000050b04a0500a07400700005026af0281d210007000052ac140380a0d8477000050b0140481d1c4007
  | 7, 8, 5 => 0x50244c0380a048007000052ac140380a044367000050b0ce0241404800700080014fc0080e0281d7000090500e0481d054067000090501a0380a058007000140380a0447116400700005024140385d074007000050b0140080a1340070000502414038d5000477014230080e02801074008014090080e0480107400800005027240380a0740070000512814038760740070000502414b800a0740070000507c1403812074007
  | 7, 8, 6 => 0x50080e0041d000367000097042b0380a07400700005024020380105800700005027260380a0740070000502414038169880070000c024140281d000157000050500e23c1d1c40070022c014090500e028007001680242b0381d218007000f5024140381213400700005050cf03812074007014090500a0481d000108000050240e0281dc940070002c024140284d164007000050240e0282904400700005026020380a074067
  | 7, 8, 7 => 0x50241403949218007000050500e02b2a1c4007000050241402855ca400700080014091ec0e0281d70000502414028160001070000502414038860002a70000502414038ae134007000090500e40c1d16400700080014090500e1dc1d7000050241403b2807400700005024140381dc9c007000050500e24c1d1c492700080014140380a134717000053780e0281d1c400700005050cf038d50740070000502414038d5044007
  | 7, 8, 8 => 0x50500e1000107400700005024140380acb000700005338090500e24c927000050240e0280107427700005024140380a7ec00700005338093780e02800700005024140396b00047700005128140381d2180070140903801074000d806800080014095e00e0041d7000050240e0281168000700005025780380175800700005338090500e23c007000051d0090500a0580070000502414cac0a074007000050b0090500a074277
  | 7, 8, 9 => 0x50240e028840002a700005024140396b044007001ed024140380a164007000090500e0481dcbc007000050272e0380a0740070032d014090500e4bc1d7000090500e00459000477000050240e02829074007000050380a7ec841c400700005025480380a7ac0070142c024140481d000158000050240e07506210007000050240eae41d2100070025408c140380a07400700005024140380100243700005024142040a058007
  | 7, 8, 10 => 0xb72000502414028477000050240e0281dcc8007000051280e0281d2100070000503812074841c4007000050240e1100107406700099338230500e02800700005224091300e02800700000014090500e2ec00600005027310500a07400700080014090500e0481670000502414038d5074007000050b0090500acc0007000050240e02949210007000b7014090500a134007000050241403933000477000090500e13486164007
  | 7, 8, 11 => 0x5025321300e02800700080014090500e7f80a7000800b0090500a07459700005024140380a09c9c700005024140381d21827700005024140393304400700005025210500a1b0007000140380a3147116400700240024140381207400700295200050240e0041d700005024140281d454007000050500e0281dccc007000090e0140380a0004770023e2dc0502414028007000800142c050020281d7000090500e00411164007
  | 7, 8, 12 => 0x5030090500a000477000b72000502414028117000051c0090500e178007000090ac0e0281dbf800700080014090500e0044d7000050247b0380a20c00700005024de0380107400700005cd40903801074007000050247b0380acd0007000050241403812314007000053380903812210007000050241403829058007000050240eb001d210007000803d4090500e0481d700005024f40500e0640070000525c090500a074007
  | 7, 8, 13 => 0x502414028fd000107000090500e0981d000157014090502b0281d000108000990500e0281d57c007000050241403875ce4007003380241403812074007000050242b1300e028007000050500e0281dcdc36700005024140396b07400700080014090500e2b81d70021e22c090500e02800700005024144201d21800700005024140281d00336700005024140380a27c007000090e0140380a044007000090380a13484164007
  | 7, 8, 14 => 0x80014090529e0281d7000000242b0380a07427600005cec090500a074007000960b0090500a16400700005024140380a0ec007000050500e029ae1c40070009908c1403801074007000050500e028fe1c400700080014090500e1dc007000050396b074841c400700080014090500e0288e700005024140381dce8007000050240e0281d21027700005024140748615400700005030090500a044007000052582c05002028007
  | 7, 8, 15 => 0x90e0140380a074007000090500e0486c16400700005338090396b210007000050241485c0a07400700080024140381d2185970009d014090500e064007000050241403812774007000050500e1001d00092700005024140381914c00700080014090500e02985700005025080281d210007000050b009051af21800700005024220380a1b0007000050240e005fb210007000050241403933074007000050506f0281d1c4007
  | 7, 9, 0 => 0x50500e029871c4007001680242b0380a1340070000502414038761b00070033f014090500e0281d700005220090500e064007000050500e0281dcf80070002c58c090500a074007000052ac091300e0280070000507c140390d074007000050240a0748415400700005024140390d000477000050240e0281dcf4007000050241403b3c074007000050241403a5002800700005338090506f028007000050240eb341d210007
  | 7, 9, 1 => 0x343024140380a07400700005024140390d04400700005024140380a890007000050240e0041d32c007000090500e02b42164007000050241403933314007000053f0020381207400700005024140380a077417000000142c024140640060000908c140380a074397000050241403b4007400700005024140380a058397000090e0140380a59800700005024140384d418007000090500e004c5164007000000140903837074006
  | 7, 9, 2 => 0x5024140380a001727000050244c0381e074007000090500e028301b0007000050b0dd0241402800700005128140380a134007000050500e0484d1c4007000090500e02859d200070030a0240e0281dd1c007000b0014090500a074007000050241403801003467000000142c0080a044006000050241403af5074007000050500e0281dd14007000800240e0281d210597000050240e0281dd1000700005024de03875074007
  | 7, 9, 3 => 0x502414038192ec00700005024140396905800700005024141bc01074007014090080e00426074008000050241403927218007000090510b0380a074007000090500e1d41d16400700080014090080e0281170000502414038016b80070000502414038013f8007000050240e0281d1e400700005026600380a044007000140680e0281d1c40070000502414038260004770000596c090500e028007000050247b03812074007
  | 7, 9, 4 => 0x14020380a074000d8068000000144c0380a1c4006000090500e4cc6c16400700005024140390d074007000050244c03819074007000ce024140680e028007000050241403826044007014090080e02816000068000050241403b4b0740070000502414d280a07400700005027490380a07400700005024140380a002f9700005024140390350400700005025380380a058067000050080e0041d1c4007000050500e24c40074927
  | 7, 9, 5 => 0x5024140380a2c800701409050020281d000108000050246b0380a0580070000502414039af6340070034c014090500e0281d7000050240203801090007000050240e6bc86210007000050500a07471000107000050b014028161c4007000052582c0242f028007000050244c0080e02800700005024140381629c007000050b0090500a714007000050241420503074007000050b0090500aca400700005024140380a8a0007
  | 7, 9, 6 => 0x5025320500e1c800700005024140380a002347000090380107459674007000090500e0281d4440070007e0500e14c1d164007000805a0090ac0e0281d7000140380a1001d16400700005024140380161c00700005024b40500e02800700005338090080e0040070000507c140380a05800700005024140380a134277000051d0140281d1c4007000050b0090500ad38007014090500a0740004060800005024140380ad34007
  | 7, 9, 7 => 0x5025210501d21800700005024140380ad3c00700005338090500a00010700005050810281d1c4007000960f42c02414028007000050b01400812074007000050b00905086000477000090500e14c1616400700005908140385307400700080014090500e075067000090500e02859002437000f50241403812080007000050b0090880a07400700005374090500e2180070000502414038cd058007000050500e029411c4007
  | 7, 9, 8 => 0x5024140383005800700080014090500e4bc16700000014090381921000600080014090500e02949700005024149a00e028007000090500e0283a074007000050b009050930580070000502414039fe04800700080014090500e0282a70002c024140481d164007000051d0ce0241402800700005050cf0380a05800700005024144200a134007000050242203876074007000050b0ce0244c028007000f5024140381d29c007
  | 7, 9, 9 => 0x5024140380ad44007000053380905081028007000050241403826074007000050241403a3c07400700005024140284d154007000050b00905076074007000800144a0500e0281d700080014140381207471700005224140380a1c4007000050b009050112180070000502414038261080070142c024140481d00006800005024140380ac1000700005128140380a2bc00700005024140380ac0c00700005024140381d88f507
  | 7, 9, 10 => 0x90500e23c1d164007000054c8140380a1c4007014090080e0041d000158000000240e1681d16400600005025210281d210007000050500e058861c400700005024140380ad5000700005024140388671400700005cd4020380a074007000050b0090288400047700080014090500e02b537001ed2000502414038127000050241403ae121800700005374090380a210007000090501a0380107400700009d480e0281d674007
  | 7, 9, 11 => 0x2c024140283007400700005024020381d30800700005024140281dd540070142c0241402816000158000090500e24c300580070020a024140380a16400700005024140380a2ec007000050240e00416000067000090500e24c1d164927000050244c0380a00015700080024140380a134597000050268f0380a074007000093780e0281d16400700005024140381223800700080014ce0241403812700005024140380a074327
  | 7, 9, 12 => 0x90500e8301d164007000230500e0281dd6400700005024140381261400700005338091300e21800700005025c10380a044007000050500e029ac1c400700005024140041d000107000050b0090500105800700005024140380ad60007000050b0090281121000700000014091300e00400600005024220381d21800700005024140380ad5c007000050b08b0241402800700005024140380ad58007014090500a07400054108
  | 7, 9, 13 => 0x275014090500a074007000050241420401074007000050500e029af1c400700005024140381dd78007000050500e0281dd775c7000050241403801504007000050241403ad906400701409050810281d000158000050380a058841c40070000502414038d561400700005024b81300e028007000050240e02884714007000b70140905012074007000051d0090500107400700240d6c090500e0281d700005024140380ad68007
  | 7, 9, 14 => 0x5024140398d0004770016801409038010580070000533acf0500e028007000050240e21884000477000090506f02859000477024230500e028000547d8000050240e0281d46000700000014090940e0280060008001409051080281d70002c024144cc1d164007000090380a7ec84164007
  | 8, 0, 0 => 0x5024140ac0e02842002000014dd024230500e02800800168024140380a07459002000014090500e0281d00360800005025320500e0281d002000014090500e0281d904008000052ac090500e0280011e0003d405024140380a1b000800005024140380a5601d002000014090500e4cc0a074008000050500e02b5f074710020000171c0b0090500a07400800005024140380a076e4002000024140380a0041d164008000000142c0240a07484001c000140908c140380a1b0008
  | 8, 0, 1 => 0x20005024140380a1b1c00000050500e0287100047700005024140380a1b086002000014090500ed880a074008000090500e0281d21059002000014090500ed840a07400800005024140380a07747002000014090501a0380a07400800005024140380a077090020000140997c140381d218008000050b009052d90281d00200000005024140381d63400700005024140380a6bc1d002000000050240e0748621000700000024141bc0a07459001c00014ab024140380a044008
  | 8, 0, 2 => 0x142c024140284d001c0001409050020380a04400800000014140380a04471001c005a005024140380a3f800800080014090500e0481d0020000142c024230500a07400800005024140380a4341d002000024140380a0745900092800000014ce0241403819001c00014140380a074718e00080009d014090500e0284d00200001409050020380a000478001e2024140380a074590020000147e024140385307400800005024140380a1001d002000014090500e02853134008
  | 8, 0, 3 => 0x5d90090500e0281d002000014090500e07623218008000050240eb640a07484002000cb405024140380a07400800005024140380a0981d0020005a0090502b0380a07400800005024140380a07737002000025780500e0281d16400800363014090500e0281d0020000000502414039030740070021e014ce024140380a002000014090500e0292f074008000f50142c024140281d002000014090500e0281d508008000050241403ad907486002000014090500e0293a074008
  | 8, 0, 4 => 0x14090500e00411001c000142c338090500a074008000f5014090500e07486002000014090500e0281100015800000014090500e13486001c002009d014090500e0281d800099024230500e0281d002000014090500e0281dd9400800099014090500e0281600200027405024140380a2bc00800080014090500e02853076000001ed014090500e02800700000014090500e0040011dc000140908c140381d21800800005025380500e0286c002000014090500e02800054478
  | 8, 0, 5 => 0x5338098ec140380a0020000147e024140380a1b000800005025ff0500e0281d002000014090500e0281d00367800005024140380a07766002000014ce22c090500e02800800005024140380a0775d0020003d4050240e0281d210008000050241403893029ac0020000163b0500e0281d1c400800000014090380a13484001c00014090500e0281d00039800000200050b0090500a075c000140908c0e0281d210008000050b0090500a07486002000014090500e0281d002308
  | 8, 0, 6 => 0x7c014090500e0281d002000014090500e0281d63400800000200050240e0281d211c00014090380a07486210008000050241403ada0281d002000014090500e028c507400800005338090380a0748400200001409052f60380a074008000050b0094e0140281d002000014094e00e0281d00006800000014090500e0486c001c0000080014090500e074867000050b0090500a7381d002000014090500e0286c00036800005338090500e07486002000000052582c02414028007
  | 8, 0, 7 => 0x5024140381214c1d002000014090380a7381d210008000800175b024140380a0760003d405024140380a134008000053f0090500e02811002000014094e0140381d21800800005024140380a0741501a000014ce024140380a06400800000014090500e1d41d001c00014fc02414038cd07400800005024140380a076ef0020000140908c140380a134008000059b4090500e07486002000014fc024140380a0004780000502414039ce07486002000014098ec1403801074008
  | 8, 0, 8 => 0x5024140389302811002000000050b0090501207400700000024140380a1640011dc00014094e00e0281d2100080000502414039030281d00200000005024140385305800700000014090500e0280090dc000142c024140281d00036800080014090500e02816002000000051f8140385307400700000014140380a1001d001c0001642024140381207400800080014090500eb640a0760000142c1f8090500a0740080000502414038930280011e000274050241403812074008
  | 8, 0, 9 => 0x99014ce024140380a002000014090500e02811000068000800140908c140380a07600001409994140380a07400800005700090500e0281d002000014090500e0281d002638002a720005024140380a076000000090500e0281116400700005024140380a0772f002000015be024140380a074008000050241403b690281d00200095005024140380a07400800099014140380a07471002000014090500e0280001847800005da0090500e0281d002000016600500e0281d1c4008
  | 8, 0, 10 => 0x338014090500e0281d0020005a00507c140380a07400800168014090500e0280011e000014090500e02801044008000803d405024140380a0760000142c024140281d00010800005024140381d218000da000014090ac020380a07400800240014090500e0281d0020000000502414038930749270000020005024140380a135c0000005024de0380a074007000051f8090500e07486002000014090500e0284d21800800000014090500e23c1d001c00014090500e02801000478
  | 8, 0, 11 => 0x52ac090500e02949002000014098ec140388f07400800000014090381207484001c0020005026a60500e0281d800099014090500e0041d002000014090380a0748400036800005338090504c0380a002000014090500e0286c1c400800005026cf0500e0281d002000014090500e02800249b2800000014090380a7ec84001c00014090500e7f80a074008000051f8090380a074840020005a005024140380a04400800005024140880e0281d0020000009908c140380a074007
  | 8, 0, 12 => 0x5024140380a0440024a000000050240e5ac1d21000700005024140380a07678002000024140380a074598b800800005024140380a04484002000014090500e028e2074008000098ec140380a07459002000014090500e0280024847800005024140380a0486c00200020005024140380a07486800005025380500e0284d002000014090500e0288400047800080014ce024140380a076000014090500e0286c16400800000024140380a31459001c007b480014090500e0281d8
  | 8, 0, 13 => 0x5024140380a07400a12000200050500e0281d1c4008000050b0090500a074710020000147e024140380a13400800005025780500e02811002000014090500e02875074008002ee0142c024140281d00200020005024140380a7381d800005a90090500e0281d002000014095e0140380a000478000050276a0500e0281d002000014090500e0281d0014a800005024140380a1c5c5002000014090500eb641207400800000014090506f0281d001c0000005024140380a6b8007
  | 8, 0, 14 => 0x5024140380a14c160020003d4050241403812074008000050241433c0e0281d0020000142c024140281d16400800005024140380a0767e0020000147e0500e0285307400800080014ce024140380a00200000005024140381213400700005024140381d21a6c002000014ce024140380a7ac008001ed20005024140380a0020000140907c140380a07400800005024230500e0481d00200087005024140380107400800005024140380a134000da00020005025380500e0281d8
  | 8, 0, 15 => 0x14090500a07400041c00000050b0090500a058007000053f0090500e0288e002000014090500e074861c400800000000050244c0380a001800014090500e0281d0002a800000014090080e0041d001c0001409764140380a074008000050b0090500a0481d002000014090502b0380a1b00080000502414039ca0281d00200027405024140380a058008000050241403b6b0041d002000014140380a14c1d00036800288014090500e0281d002000000090501a0380a074007
  | 8, 1, 0 => 0x50240e0281d21071002000a5405024140380a07400800080014090500e0281d0da000014ce0241403812074008000052ac090500e0286c002000014090500e074861640080000001409050810281d001c00014090500e0281dd640080000502414038930281d24a000200050241403801074008000800147e024140380a07600000005024140380a50400700005b04090500e0281d002000014090500e0288f07400800005024140380adb01d002000000051d0090500a074007
  | 8, 1, 1 => 0x14090380a05884001c00db805024140380a074008000051f8090500e02883002000014090500e049ce074008000050b0090502b0281d0020000142c02414028630740080000502414db40e0281d002000014090ac0e0281d000068000050240e028120748400200000005025320500e028007000050240e0281d2105900200000005024140381621800700000200050241403812075c0000005224090500e02800700005024140381207486002000264090500e0281d164008
  | 8, 1, 2 => 0x5024140380a13471002000014090502b0381d21800800000014090500e0281d0e5c0001409484140080a074008000050b0ab024140281d002000014090500e02b5f074008000053f0090080e0281d002000014090396b0281d21000800005025380500e3541d0020005a0050242b0380a074008000050500e7540a07471002000014090529b0380a07400800005025380500e0481d00200000005024140380a6bc00700005024140080e0286c002000000050500e0286c1c4007
  | 8, 1, 3 => 0x52ac090500e074860020000147e024140381207400800005024140380a0484d002000014090500e0481d002e38000050242b0380a07484002000274050500e0281d1c4008000050500e0285307471002000014090500e0284d16400800000014090500e0046c001c00000050500e0287171400700005024140380a1b000056000014090500e6bc1d218008000050276f0500e0281d002000014090500e0281d00027800099014090500e0298700200001409052020380a074008
  | 8, 1, 4 => 0x5374090500e0281d002000014090500e11001074008000000141f0500e0281d001c000142c024140080a07400800000014091ac0e0281d001c00000050b0140281d1c400700000014090500e074a7001c0027405338090500e0280080000508c140380a074000da000014090500e0481d00036800005024230500e0281600200000005024140381208000700005024020380a0740001a000014ce024140380a14c00800000014090500e0641d001c0000005025380380a074067
  | 8, 1, 5 => 0x370014090500e0281d0020001a805024140380a07400800005026df0500e0281d00200087805024140380a074008000000141433c0e0281d001c0020005024140380a074718000052ac090380a0748400200065805024140380a074008000000142c338090500a001c003d405024140380a05800800000014090500e3341d001c00200090500e0281d16400800005024020380a0041d002000014090500e0281d98800800005024140380a07638002000014090380a07484d1c008
  | 8, 1, 6 => 0x5684090500e0281d00200000080014090500e02816700005024140380a05886002000000050b0090500107400700000014ce0241403886001c00014ce0244c0380a074008000050b0090500a07400056000000050240e0041d00006700080014090500e0281207600001409050020381d21800800249014090500e0281d002000000050500e074861c40070009d014090500e0041d002000014090500edc40a07400800080014090500e0281d166000014090500e14c01074008
  | 8, 1, 7 => 0x50500e0281d1c5ec002000014090500e074860001580000522c090500e0281d002000014090500e0281d68000800000014090500e028c5001c0000005338090380a210007000005a0050240e0041d001c00014fc024140380a1b000800005024140380a000151f6000014090500e0281db9400800168014090500e0281d09e000024140380a0745900245800005024020380a07484002000014090500e02829074008000000140e0281d21071001c00014090502b0380a134008
  | 8, 1, 8 => 0x80014090502b0380a076000014ce0241403ad902800800000014090380107484001c00000090500e0286c1640070016f014090500e0281d002000014090500e0281d003738000050240e0281d21000056000014094e0140380a05800800005024140380a076d600200026405024140380a07439800005024140380a0762e0020000141403ad90281d1c40080000502414038930286c00200001409dc8140380a0740080000502414038530740024a000014ab024140380a134008
  | 8, 1, 9 => 0x99014091ac0e0281d002000015a4338090500e02800800080014ab024140380a0760003d4050500e0281d1c4008000053380908c140380a002000000050247b0380a07400700005024140380a5a41d00200001409050020380a13400800000014140380a13471001c00014090500e028011b0008000050244a0500e0281d002000014230500e0281d1c400800005024140381207471002000014090500e0748663400800000014fc0080e0281d001c00014090500e0286c000068
  | 8, 1, 10 => 0x5024140380a07400be20003d405338090500e02800800005027750500e0281d0020000147e024140380a05800800005024140380a07400d4200001409053740380a074008000050241403ad90041d002000014090500e0281d29c008000056a4090500e0041d00200000005025780380107400700099014090500e0280011e000014090500e0481d16400800005024140380a04820002000014fc0b0090500a07400800005024140380a0641d0020005a005024140380a1b0008
  | 8, 1, 11 => 0x376014090500e0281d0020000140908c1403801074008000000142c050020281d001c05024230500e0281d00015900005024140380a0c01d00200020005024140380a4bc1d800005024140380a0755f0020000142c0241424c0a07400800000014090500e04816001c00274090500e0281d164008000050240e0281dbbc84002000024140380a14c1d16400800005024140380a3341d002000014090500e0281600036800099014090500e02811002000014090500e0041d001f38
  | 8, 1, 12 => 0x5027780500e0281d00200020005024140080e0281d800005024140380a0777700200001409980140380a07400800000200050500e0281d1c5c000142c024140281d000068000050500e0281d218710020000000502414038011340070032d20005024140380a076000000f5024140381207400700005024140380a1b0840020000000502414039fe028007000053f0090500e07486002000014090500e0284d000158000000b0090500a07459001c00014ce0500e0281d1c4008
  | 8, 1, 13 => 0x5025780500e0286c0020005a0050b0090500a07400800009d48140380a07459002000014090500e24c1d2180080000502414038125601d002000014fc0240e0281d2100080000020005338090500e029c000142c024140280107400800005338090500e02886002000001ed20005024140380a7000090500e24c0a0c01d002000014090500e4cc1d164008000050240e028010740001a0003d405024140380107400800005024140380a1b00024a0000000502414038ae074007
  | 8, 1, 14 => 0x5024140380107486002000015380500e0281d1c400800080014090500e0281d056000014ce024140380a73800800005338090500e0041d00200001409038930281d21000800005024141300e0281d002000014090500e0748600006800005024140ac0e0481d0020005a0050240e02801074008000050b0090500a07455002000014140380a07471750008000050500e029ce07471002000000b7014090500a07400700000024140381d21859001c0001779024140380a074008
  | 8, 1, 15 => 0x50240e0280107484002000dec05024140380a07400800005024140380a076ad00200000005024020380a044007001e20142c024140281d00200001409704140380a074008000052ac090500e0481d0020000142c024140281d21000800005de8090500e0281d0020005a005024140381d218008000050241403b620481d002000014ce025380500e028008000050240e0281d2100001a00001409bc0140380a074008000000240e0281d21059001c0000080014090500e0041d7
  | 8, 2, 0 => 0x5025280500e0281d0020000147e0500e0281d1c400800000014090500e07506001c00014090500edac0a074008000005a0090ac0e0281d001c000241403ad90281d164008000053f0090500e0284d00200020005024140380a04400800168014090380a07484002000014090500e40c1d00036800005024140393a0481d002000014090500e005ce074008000050b0090500a0740024a0002000502414bd80e0281d800080014090500e0280011e00087005024140380a074008
  | 8, 2, 1 => 0x5024140381d2180024a00001423050020380a07400800005024140080e0481d0020000147e338090500e028008000000144a0500e0281d001c00000050500e0481d1c400700005025780380a0041d00200078805024140381d2180080000502414038120981d00200000005024140380a0002a700005024140381d21884002000014140380a0747100036800005024140380a058710020000142c025780500a07400800005025380500e0041d002000014090500e02800018288
  | 8, 2, 2 => 0x50240e0281d21000a12000014090500e0284d000068001e2014090380a07484002000014090500e0281205800800005c84090500e0281d002000000090500e0284d164007000ab024380500e0281d002005024230500e0281d00006900000014ce0241403812001c00014090500e0281dbf80080000908c140380a07459002000014090500e0281616400800005024140380a075eb0020000147e02414038930740080000502414038930284d002000014ce024140380a000368
  | 8, 2, 3 => 0x50241403801074000da000014090500e028ae0740080000001409051080281d001c00014090500e029fb074008014090500e0281d000150da4000147e024140380107400800005024140380a0044d0020002640502414038ae07400800080014fc024140380a0760003d4090500e0281207400800000014090500e0281d09dc00014090500e7340a0740080140908c140380a0041d002400014095e0140381d218008000050240e0281d2100024a0003d4090500e0281d164008
  | 8, 2, 4 => 0x200090500e0281d165c0001409df4140380a074008000090500e0281d21859002000014090500e0281d0024580009d024140380a07400056000014090502b03826074008000ce024140380a074590020002000502414038930281d800000014090500a07455001c0090080014090500e0281d80037c014090500e0281d0020005a005024140380a13400800005025ff0500e0481d002000014095e00e0281d21000800005024140381207400056000c2805024140380a074008
  | 8, 2, 5 => 0x5024140380a14c0011e000014ab024140380a058008000094e0140380a0745900200001409c48140380a074008000805a005024140380a0760000000502414039af21800700005024140380a1340024a000024140380a7381d16400800005024140380a1348400200020005024140380a0041d800298014090500e0281d00200027405024140380a07415800005024140ac0e02816002000014140380a074710035c800080014090500e0281d01a000014090537e0380a074008
  | 8, 2, 6 => 0x1409484140281d001c00014090500e02844074008000000142c024140280011dc00014ce024140380a1c400800005024140380a0750600200000005374090500e0280070009d014090500e0281100200001474024230500a07400800005024140380a14c110020000142c024141180a0740080000502414039d50281d002000014095e0140380a1340080000000005024140381900180027405024140380a000478000052ac140380a074000da000014090500e0041d308008
  | 8, 2, 7 => 0x5050020380a074000da000014090500e0281d0037f800005024140080e02816002000014ce024140380a04800800000014140380a05871001c008e4050500e0281d1c400800080014090500e0281d24a000014ce024140380a16400801409050020380a0481d002400000050b0090500a044007000050500e0281207471002000201e2014090500e0281d8001e2014090500e5381d002000014fc024140381207400800080014090500e0281d212000014140380a07471164008
  | 8, 2, 8 => 0x14090500e24c16001c002dc80014090500a07400800000024140381207459001c05024140380a074000d806900080014095e0140380a076000014095e0140380a75800800000014ce0244c0380a001c00014090500e0041d1c400800000014090500e2180011dc00014090500e0281d834008000090500e0281d164000da00000005024220380a07400700005908090500e0281d002000014090500e24c12074008000050240e24c0a0a41d0020001f8090500e0281d164008
  | 8, 2, 9 => 0x5027520500e0281d002000000050240e028112100070000908c140380a07400056000a5480014090500e0281d8000000148b024140380a001c00000090500e0283007400700005024140380a05800056000014090e0140380a0740080000502414038120041d002000000050240e0288400047700005024140380a07780002005024140380a0041d0003690000502414038010745900200000005024140387607400700000014090500e04486001c00014090500e0481d000068
  | 8, 2, 10 => 0x5684090380a07484002000014ab0500e0281d1c4008000050265f0500e0281d002000014090500e029fb21000800005338090502b0380a002000000090500e4cc1d16400700005024140380a0749a0020000164b0b0090500a074008000050b0098ec140281d0020008bc090500e0281d164008000050502b0380a0747100200001409050de0380a074008000094e0140680e0281d00200001735024140380a07400800168014090500e0481d002000000050241403801058007
  | 8, 2, 11 => 0xf5014090500e0280011e0000140908c140380a04400800005d6c090500e0281d00200000005024140380a064007000050240e0281d211a0002000014090502b0380107400800005024140380a074cb002000014090500e0281d7b00080000502414038120740024a0000140908c140380a00047800005338ab024140380a002000014098ec140381d218008001e2014090500e0481d002000014090500e0481d21000800005024140380a6bc8600200026405024140380a1b0008
  | 8, 2, 12 => 0x52ac090500e0281d0da00001409050810281d000368000053f0090500e02816002000014090500e0281d88c008002a7014090500e0281d002000024140380a0747116400800005024140380a504000da000014ab024140380107400800005050020380a07471002000014090500e7f80a14c008000f5014090500e02811002000014090500e0281d001f3800005025780500e0481d002000014090500e5ac1d210008000050263b0380a07484002000015a9024140380a074008
  | 8, 2, 13 => 0x5024140380a04486002000015c2024140380a074008000050500e0281dd7471002000014090500e24c0a058008000090500e02812074590020005a005024140390d0740080000020005024140380a11dc00264050b0090500a07400800005024140380a2180011e000014090500e0748600350800381014090500e0281d002000024140380a0745967400800005690090500e0281d002000014ce024140080e02800800000014ce0500e02871001c00014ce0241403819074008
  | 8, 2, 14 => 0x5024140380ae081d0020007b405024140380a074008000052ac090500e1d41d00200000005024140380109000700005338090500e0280005600000005024141300e02800700005026a60500e0281d002000014090500e0281600006800005024140080e0041d002000000050500e0041d1c400701409050020380a07400056400000090500e028161640070000502414038010981d002000014140380a074710001580000020005024140380a045c00014090500e02876074008
  | 8, 2, 15 => 0x5025380500e02811002000264050240e0281d210008000f5014090500e029dd002000000090500e0481d000157000090500e4cc0a07459002000014090500e0281d54c00800168014090500e02816002000014090506f0281d164008000090500e0281db9059002000014094e0140380a00047800080014090500e0286c00200000005024140394e07400700005024140380a07783002000014090500e0280105800800099014090500e0748600200000005338090500e004007
  | 8, 3, 0 => 0x90500e0281d16709002000014090500e028162100080009d0144a0500e0281d002000014ab024de0380a07400800080014098ec140380a0760000166d024140380a07400800005024140380ae101d00200055805024140380a07400800005024140380a075d4002000014960b0090500a07400800000014090500e074c2001c00024140ac0e0281d16400800005024140380a074150da0000148c024140380a0740080000502414038010740005600001538050cf0380a074008
  | 8, 3, 1 => 0x2bf014090500e0281d002000014095e0140380a05800800000014090500e04811001c00200050b0090500a07400800005024140380a044000da000014fc0500e0281d1c4008000051f8090500e0281100200000005024140381200047700000014090500e029eb001c002ac090500e0281d16400800005024140380a0003611e000014090500e0281600092800000274090500e0281d055c00000054d8090500e028007000050b00c024140281d0020000147e024140380a000478
  | 8, 3, 2 => 0x5338090500e24c0a002000000052ac140380a07436700009050020380a0745900200001409e14140380a074008000000500e0281d1c459001c0000005024140380a7f400700005024140380a076c700200000005024140380a7ec00700005024140380a07400b8e00001414038930281d1c400800099014090500e0284d002000015c0338090500e02800800005024144200a14c1d002000015be338090500e028008000050240e0281d212ad002000014fc338090500e028008
  | 8, 3, 3 => 0x5338090500e02801002000014090500e0281d002d0800080014090380a07484002000014090500e02801090008000050500e0280107471002000014ce024140380a00006800005024141ac0e0281d002000014fc024140380107400800000338090500e02859001c000000502414038d507400701409050020380a0740001a400014094e0140380a07406800080014090500e07486002000014140380a0747100006800000014090380a0a41d001c00014090500e0281d003868
  | 8, 3, 4 => 0x502414038010740001a000000050241403933074007000090500e028120740005600027405024140380a1b000800000024140380107459001c005a005338090500e02800800005024140380a14c6c002000014098ec1403812074008000058bc090500e0281d002000024140380a0745900015800005024140380a5381d002000014090500e24c0107400800000014090500e5ac1d001c00000051c0090500e0280070008026405024140380a0760005a0050500e0281d1c4008
  | 8, 3, 5 => 0x50500e0281d1c40024a000a6005024140381d21800800005024140380a1c40011e00000005030090500a074007000090500e028c5074590020000160f0b0090500a074008001e2014140380a07471002000014090500e0281d308008000050500e0281d21071002000000050b0090500a1b000700000024380500e0281d001c05024140380a0041d000159000002dc80014090500a075c0001409474140380a0740080030a014090380a07484002000014090380a7ec1d210008
  | 8, 3, 6 => 0x5027870500e0281d002000015780500e0281d1c4008000050241403812074a7002000014090500e24c1d00092800000014090500e1b086001c0020005024140380a13400800005024140380a0766c002000014090500e0285900047800005338090500e0280024a000014090500e028111c40080000502414038013881d00200078805338090500e02800800005024140380a07400d72000014ce024140380a21000800168014090500e0041d0020000147e0247b0380a074008
  | 8, 3, 7 => 0x9d014090500e1d81d0020007880502414038010740080000001488024140380a001c00000050240e0286c21000700005024140380107484002000014090500e02812044008000090502b0380a07400056000274050b0090500a07400800005338095e0140380a0020000142c0241402853074008000050500e24c0a1001d00200000005024140390d07400700005024140380a0445900200027405024220380a07400800005024140380a0480011e000014094e0140380a614008
  | 8, 3, 8 => 0x5024140380a3541d002000014094c8140080e0280080009d014090500e07486002000014095e0140380107400800005024140385307486002000014090507b0380a07400800099014230500e0281d00200026405024140381207400800000014090500e0981d001c003f0090500e0281d16400800005024140380a0759d002000014fc050020380a0740080000502414038010740024a00001788024140380a07400800005024140381d21906002000014ce024140380a0002a8
  | 8, 3, 9 => 0x14090502b0380a04400800000014090500e02a36001c00014090500e0281d0038a800005024140396b0281d002000024140380a074590000680009d014090380a07484002000014090500e02941074008000050240e0285307484002000014090502b0380a000478000000142c0241407486001c00e2405024140380a07400800005024140380a31459002000000050244c0380a074007000090500e24c0a074590020008e405024140380a074008
  | 9, 0, 0 => 0x14090500e0281d00092878805024140380a074008014090500e0281d2100085a005024140380a074008014090500e02801074008014090500e0281d000068000090500e0281d164007014090500e24c0a074008014fc024140380a074008000050241403801074007014090500e0281d00015800005338090500e02800701409050020380a074008000050500e0281d1c4007014ab024140380a074008014090502b0380a074008
  | 9, 0, 1 => 0x3d405024140380a07400800005024140380a1340070140908c140380a074008014090500eb640a074008000050240e0281d21000700005024140381d218007000050b0090500a07400727405024140380a074008014090500e0285307400800005024140380a1b000720005024140380a07400826405024140380a074008014098ec140380a07400800005024140380a04400700005024140380a000477014095e0140380a074008
  | 9, 0, 2 => 0x5024140380a058007014090500e02812074008014090500e0281d164008014090500e0281d1c4008000050241403812074007014090500e0281d0003680147e024140380a074008014094e0140380a074008014090500e029ce07400800080014090500e0281d7014090500e0281d218008014ce024140380a074008
  | 10, 0, 0 => 0x5024140380a074007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 94
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff80000000000003ce0001fe000000fff8000000000003fffe00000000ffffffff80000003ffffff1e000000000000000000000003ffffffde0000000000000007f8000003fff80000001e1c000000f3879e7fffffffffffe00000000000
  | 0, 1 => 0xffff800000003fc0032c00000000ff00ff07f87e07e3ff007000000199a0000000000000000000000001ffffff8f0001c00000000003fc000001fffc1f0f0f0f0e60079e79f3cf00001fffe0000fffff0007ff80003fc03ff1fe1f81fefff0
  | 0, 2 => 0x7fff8000003cf000000001c0c0c0c0c40061861a30c3fffe00000000000000000007f8000003ffe1fe001ff0fff00007fff8000000000001e79c1f0000000000079e79f00007000000199a0cc000cb065900003fffffc1e00000000000
  | 0, 3 => 0x3ffffc001ffe00000000c0c0000006183cf07399999999aacccb2cb56590e0000003fc01fe001fe0fff0000000066680000030c1fffffff000000007f8007fc00000381e1e1818800f3cc3479e0e733fffc0001ffffe000fff
  | 0, 4 => 0xffff80007ffc000000000001c000000000000000079c00007000000199a0ff0000007ff800000003030000001860c300000000000003ffffc000001fe000000fff87f8007fc0003fc000001fff000000f38000007000000000001861868000
  | 0, 5 => 0x1c0000007fe83fc003fc1ffe3800000000007ffffffbc0000001ffffff8ffffffff7fff80003fffffc1fffffff8ffffff00000000003fc003fe000039ccffffccd5000000000003fc000001fff000000f3879e0e0000003334000000000000
  | 0, 6 => 0xe00000007870000003ce1e780000ffff0000000000000003fc0000000000ff0000007ff8e00000000001fe001960fff00e078780000003cf30d1e79ffff00000000000000000000000000018180ff000c307ffffffc0000000001e79e7c000
  | 0, 7 => 0x60600000030c1e7839ccffffffd7800000000000739800000000fffffff7800007000000000001e79e6c000000078786060003cf30c1e79ffff000000000079e0000003fffffffe0000000000000007fffc00000001ffffe000000
  | 0, 8 => 0x1ce66666666a80000000000000000000ff007f8007e03ffc0001fe01fe0ff0fc0ff7fe07fffffffffffe00001e70f3c00007f807fe3fc3f03fdffe03800000000006600065800007001ffffffaf0000000000000003fffc000001e78000f3c
  | 0, 9 => 0xe0f800000000003cf3cf80003800000000007f8006580000739800000000cccb2cb50000e00000033341fe001960fffffff800066680000000000000000ffff00007ffff80000007000000199a0ff000cb0659007000000000001e79868000
  | 0, 10 => 0x7860000003cc1e783800000000d07f8000183ffffffe000001f0000000380000e733fffffc1e00000000000000078780000003cf0001e7838000000ffd07f8007e03ffc0381e1e1e18c00f3cf0679e0e7300000000000000000000
  | 0, 11 => 0xe078786062003cf30d186001c0f0f0c0c40079e0003cf003818181818800f3cc34618000000003ffe000001860fff00007f807febfc3f03fdffe5c0000000fff80000079c3ffc0001ffffffff000000007ff80703c3c3c01801e79e6cf3c
  | 0, 12 => 0x78787863003cf3cd9e7839cc000000007fffffe3c000000000000000fffff0000000070000000001ffffffef000000078787803003cf3c19e79c000000000000000079c000380000001ffc000000f3879e000000000000000000000000
  | 0, 13 => 0x7ffffffffc3f03f1fffe0000f0f000007ffff8003ffc00000000000000f3cc30000718ccccccccaa6669a69534dff00000000003fc003fe1ffe0000fffffffffffffffffffc0381ffffff8f000000000000e00000033341fe001960000
  | 0, 14 => 0xe060606062003cf3cf9e79c1f0f0f0f0e60079e79f000383e1e1e1e1cc00f3c00079e00003fc03fc1fffffff8ffc0e0078787f870c0030fce7e7801c0c0c0c0c40061861a3cf3fffe0001ffff00000fff8000e733ffff3355ffffe000fff
  | 0, 15 => 0x1f07f87878733fc30c307e79c1f0fffff0e67fffff9f3ffc739800000000000000000007fffc00000001fffffffffffe000000078703fc003ce1ffe0000000000007f8000003fff8ffffffe665f00fff34f800707c3c3c3c01801e79e7cf3c
  | 1, 0 => 0x7fffffffc00003fffffe3e0f0f0f0f19ff861860c30c7000000199a0ff000ff87ff807fffffc001e01ffe00f00000e0666660623332cb0d196400000000ffc07f8007f83ffc0001fffffe0ff0fc0fc7fe00000000000001fffffffffff
  | 1, 1 => 0xe0e0606078720030c3cf1e783800ccccccd06665965832cbfc00000199a0ff000ff87ffffffffffc0001ffffe000fff1ce6000000003fffff2d4001ffffffffccd50000000000007001ffff99a0fffffcb07ff80703ffff0311fffff868fff
  | 1, 2 => 0x7fffff83fffffff1e00039ccffffffd7fffffffbfffffc000001fe00ff000ff87fff07c00000000001e78000000ffffffffffffc03cf3cf9e79c1f0f0f0f0e600000000000003818181818800f3cf366180e0000003ffe1fe001960fff
  | 1, 3 => 0x1c00000066683300032c196401c0f0f0f0c60079e79b3cf3ffffffffffffffffffff8000e7300003334000000000000000000006060000000001e780000ffff00006665900032cbfffffffe0000fffffffffff807c3c3c3031801e79e7cf3c
  | 1, 4 => 0x1f07ffffffffffc30c307ffe01c0f0f0f0e60079e61a3cf003800000000000f3cf3e0000f80000033f61fe0019e0fff000000006060000003ce1e79fe3f3f3f3f3bff861860c30ffc01fffe000fff000ff8000000000000000000001860000
  | 1, 5 => 0x1ce66666666ab332cb2d4001c1f0f0f000000079e79f3cf07001ffffffaffffffff7fff80703ffff335401e79868ffffffffffffffffffffc001ffffe000000fff8000006183cf00381e1e1818800f3cf3e79e7f80000000001ffffffff000
  | 1, 6 => 0x7f807f83fffffffffffe0000ff00ffc7f87e07e3ff007ffffffe000ffffff0c78000070303030311ff861868fffe0f8000000003fffffffe00038000000fff8660006583ffc03818181818800f3c0000007fffc000003e1fffffffffff
  | 1, 7 => 0x7fffff83fffffff1ff8001c0ffffffff8079e61a3ffc0001fffffe0f00f3cf0679e707c00003030001e79e7cf3cff1f87879f9dffc30cf2e18638000000fff87f8007fc3ffc0001fe01ff8ff0fc0ff7ffe7fffffffffffffe001960fff
  | 1, 8 => 0x1ce67fe67febc000000000000000f0f0f0067fffffe3fcf07399ffffffffcccb2cb57ff8e730000000019996596a000ff0000007ffc000000001e783fffffff0f1ffffff863c30c0001ffe1ff8ff0ffcff7ffe707c03c3fc399fe187e7c0c3
  | 1, 9 => 0x7fff80003fc000001ffe39ccffffccd57ffffe5abfff8001e1e1e1c000f3cf3879e000000000000000000000f3cffffffffffffc03fffffe0000000ff00ffc78000000000000001fffe000000000fff800007000000000001861868000
  | 1, 10 => 0xe0666660620030c30d186039ccccccccd57ffffffbf2cb83e1e1e1e1cc00000f3879e7fffffffcfcfe01ffe79f000ff0000001f9c3fc000f2018600000000ff007fffffe3fffc7f9e00000000ffcf3cf580000003fffffffffe186183fff
  | 1, 11 => 0xe07fffe0620030c30d1861fe000000fff87f8000003ffc7399999999aafffffcb5659007fffffc001ffe001ff0fff00e060606062003cf3cf98600000ff00ff07ffffffe3fffc03ffffff818f00fffc37f9e7f803fffffffe00000000000
  | 1, 12 => 0xff1f9f9f9f9dffcf3cf2e18601ccffffc0c5007ffe1abcf3ffffffffffff00000fff80000703fffffffe01861868fff00007fffe0603fffff0c1ffe000000000000000000003cf003e1e1e1818c00f3cc3679e7f8fc3c3c3ce7fe1861930c3
  | 1, 13 => 0xe3ffffff9997c03fffffe001ffff000000007ffffe5a8003fffffffe7e7ffffff3cf861f18cffffffffe00000010fff1c007fffe6683300032c196401c0f0c0f0c60079e79f3cf3fc7fffffffffff0c33cbfff80003fffc0001fe000000000
  | 1, 14 => 0xe000000000003cf3cf9e7839c0f0f0ccd47ff9e65a3fffffffe1e1e1ccfffffffff9e7ff03c3c3fff1ffe79ff8fff1c0607878608bfc30c20418639cc000000007fe5965abffc0001ffffffffffffffff8007e7c3c3c3f3d9ffe79f7cfff
  | 1, 15 => 0xfffff87860623ffffffffe7839cc0000ccd06665965ab2c87399ffffffafcccb2cb56597f803ffffffe1fffffff0fffff1f9f9f9f9dffc30cf2e79e00000000ccd00000061832c87398000199a0fffffcb57ff800000003030001e79e7cf3c
  | 2, 0 => 0xffffffff8000000003fffffe3e0000000f187f800060030c03818181818800c30c3461800703ffffff1fffffffeffffe0f87ffff873003cf3cf9e79c7fffffff3ef807fffbffcf003818181818800f3cc3479e0e733fffc0341ffffe060fff
  | 2, 1 => 0xe319800000143ffffffffffe39cc000000007ffff800000383e00001e1c000f3cf3e79e707c3fffc000001e79e7c000ffff800000003fc00000000001c0c0c0c0c40061879e3cf00001fffe0000fffffc307ff80003ffc3fc1fe1ff9f8fffc
  | 2, 2 => 0xe0606078620030c3cd1e78000000000000787e07e3c003ffffffffffff000000387ff80003fc03ff1ff9f81fefff2e0f8787878730000030c1e7800000000c0c00000061830c00001ffffffff00fff007fff8f83fc3c03c6601e78183f3c
  | 2, 3 => 0x7f807fe3ffff03fdffffc1c0f0f0f0e40079e79e3cf00001e1e00000fff3c0007ff80003fffc001ffffffffffff1ce66666666ab332cb21596438000000ccd0000006183cf00001fffffe0ff0ffcfc7ffe007fffffc001fffffe18f0c3
  | 2, 4 => 0x1f00000067ec3fc0033c19e638000000ccd0660006583ef80381999999aa00c30c346597fffffffffffe01e79868f3c00e07878606200000000000001c0ffffc0c40079e61a3cf00001fe01fe0ffffc0fc7fffff8fc3c3ffffffe1867970c3
  | 2, 5 => 0x3cf3cf9e79c7f3f0f0f3ee8079e7bf7cf00381e1e1e1cc00f3cf3e79e00703c303c31801e61e6cf3c000000007ffffffffc00000039cccccc00000000000000007001ffff99a0000000000000000333300001ffffe000cb2
  | 2, 6 => 0x3fc0030c1ffe39ccffff00007ffffe5abffc7ffffffe1e3ffffff0c7861f0003ffffc38000001e70f3ce0f87fffffffc03cf3cf9ffe39ccccccccd57fe5965abffc0381e1e1818800c30c3479e0070303030311fffffffffff
  | 2, 7 => 0xffffff8003c03ffc01fffe01c0ffffc0c4000000000003fc7e00007e77000003cb8000e00000033341980019600001c00000000003fffff2c0001ffffffffffff8079e79f000383e1ffffffcf00f3cf3e79e7fffffffffffffe001ff0fff
  | 2, 8 => 0x30c1e7801c0f0f0c0c4000006183cf383e00000000000000f38000007030303031001e79868f3ce00000007ffc000003ce1e79ffff0f0fffffff861fffc30c7399ffff99aacccb2cb5659007000000000001861868f3c
  | 2, 9 => 0xe00000007870000003ce1fffc1f0c0c0c0c40079e79f30c003800001818000f3cc3479e0e733333330159996596acb2ff0000007ffc3fc0032c1fffc1f0fffff0e60000000000007399999999aacccb20006597f8cc0003ffebfe001ff5fff
  | 2, 10 => 0xffff807f801c03c0fc02001fffff0000fffffffffffffffffc7e00000000ff0c33cb800707c3c3c3c399fe1861830c300ffffffffffc03ffc01fffffe000000fff87f800000000000000001818000f3cc3061800733fffc001401ffe00a000
  | 2, 11 => 0xffffffffffffc00003fffffffe3f0f0f3f3bff861fffc30c00000001ffffffffffffffffe0000003f3c1fe001f70fffff0000007ffc003ffc01e000000000000000787e07fbc0000381fffe0000fffffc347ff800000000000001e78000000
  | 2, 12 => 0xe0f80787878cc03cf3cf818639cc0000000066659000000000000000000000000c300000f83c3c3c3c6601e79e7cf3cffff800000003ffffff1e001c000f0f0f0e60079e79f3cf3fffe0001ffff00000ffffff8e003fffc0001fffff960fff
  | 2, 13 => 0xffff80007ffc3fffffffe001fe00fffffff8007ffffc00000001fffffe0fff000fc07ff8e73000000001f9fe5fef000e0fffffff873c03fffcffe783800ccccccd56665965ab2cbffffffffffff00f3c00079e7fffc0003ffe1fffffffffff
  | 2, 14 => 0x1ce66666666abfffff2d5ffe39cc000000006600065800038fffffffffff00fff34f8000e733fffffc1fffffffeffff00e078607863003cf3cd9e6039ccccccccd50000000000007fe1e1e01e3cfff3c0c6061800000003030000001860c30
  | 2, 15 => 0xe0f878787873003cf3c19e79ffff0000ccd07ffffffffffffffffffffe0f000000000007f8000003ffe1fe001f80fff1ce67fffe66abfffff2d5965fe00000000007f8007fc0003fffe0001ffffff0c3fff861fffc3c3c3fff9ffe79ffcfff
  | 3, 0 => 0x1ce6666600003332cb2d596401c0c0c0c0c4000000003cf07399999999aacc000cb065900003ff03ff1fe1fe1fefff000e078786062003cf30d000039ccffffccd57ffffe5a80038ffe0000665f0000034f8007fffc0000000000000000fff
  | 3, 1 => 0xe000000000003cf0000000380000000c107f800040030c7c1e00000000ff0c30c1800007fc0003ffe001ffe00ffff00ff80000003ffc00001ffffc1f0ffffffe7800000000003fffe0000000000f3cc34000707c3c3c3031001e79e7cf3c
  | 3, 2 => 0xffff80007ffffffffc001ffe01ffffff0007fffffffffffffffe00000000ffffffff8007fffc3c3cfcfffe18679f0c300ffffffe063c03fff0df8600000ffccffc7fe7f97fbffcb8ffffffe005f00fff00f8000e00000033341fffff960cb2
  | 3, 3 => 0x7f807f83ffff03ffffffc000ffffffff8000079c3ffc00000001fff0000000007fff00000003c38000001e700001cffffff8003f33fff2de001fffff0f0fffe0000000000007399ffffffafffffffc7ffff07c3c3c3c39801e79868f3c
  | 3, 4 => 0x1ce6787860623fffff2d5e79c6000000332800000000000003818181818800000c306187e7f3fffff3ddffffff7efffe0f878787873003cf3ce1e783800000000006600065832c803fffffe000ffffff007fff80003fffc000001ffe000000
  | 3, 5 => 0x1fe7e7e7e7eefff3cf3d79e7c03030303022001861850c307c1e1e1e1e33fffff0c78618e7333333335401861868c300000666660603332cb0c1965ffff00ff00f80001f81c00038001ffffe1c0ffffff387fff07c3c3c3c39801e78000000
  | 3, 6 => 0x1cff80000000333fff2de00039ccccccfffd6665965abffc7c1e1e1e0000ff0c30c1861f18cffffc0001ffffe695fff1c007ffffffff300032c1ffe01c0c0c0c0c40000000000007000000199a0fffffffffffffffc00000001ffffffff000
  | 3, 7 => 0xe0f87ffff873003cf3cf9ffffffffffffffffffffe5abffc0381e1e1e1cc00c30c3479e718cc0c0cccaa66082695041e0f878787873003cf3cf9ffe39cc000000006665965a800383e1e1e1e1cc0000000079e0e733030333540186196ac30
  | 3, 8 => 0xff0780007ffc3fc30ffe7ffe01c0c0c0c0c47ffffe1a30c07398000199aa00000cb50000e733f3f333559996596acb21fe7e7e7e7eeffc30c306187fe00000000007ffffffc0003fffe0001fff0ff000ff87fffff33fffffff5fffffffafff
  | 3, 9 => 0x1f078787878cffc30c307fffffffffffffffe665965ab2cbffe1e1e1fffc00f3cf3e79e7fffffffffffe000000000001ce66666666ab332cb2d5f7c0000fcfc0000667df0003ef87f9f999999aaffcf3cf5e59700000003c381fe000000fff
  | 3, 10 => 0xe6666660628032cb0d586039c0c0c0ccd46661865a32cbffffe1e1ffff00f3cffff9e707c00003c39800001e7c00000ffffff8003c03fffffe0003fcfcfcfcfddfffffffffffc7f9fffff9fbbfffffcf5fff8ff3fffffffffff9e79ebfff
  | 3, 11 => 0x1f078787878cffc30fffe1860000ffff0007fffff8003ffc739981818188cccb2cb56180e7ffffff335f9996596acb21ce667e7e66abff3cf2d59e60000fff0ff07800000000003fffffffffffffffff0000000e7f3f3f3335d99f7d96ecb2
  | 3, 12 => 0x7f807f83fffffff1ffffffff000000007ffffffc00007c000001fff0ff0000c07fff1803fffccca1ffffe690fff1cffffffe66bc03ffc01e001ffffccccccd57ffffffff2c80001fffffe0ffffffffffff8e733ffff3355ff96596afff
  | 3, 13 => 0x1fe7e7e7e7eec0000000000039ccccccccd50000000000007399999999aafffffffffffff8000003ffe000001ff0000e31980001995400000d2a0003fffffffcfdffffffe7bf3cc7399ffff99aaccfbecb57df7f8000003ffe1fe001e70fff
  | 3, 14 => 0x1ce67ffffffffffffffffffe39ccfcfcccd57ffdf65abffc7001e1e199a0ccf3ccb07df0e733fffffffff9fe5feffffe0000000787000000000000039ccccccccd56604104082087399999999aaffffffffe5900003fffffffe00000000f3c
  | 3, 15 => 0xfff800007ffc3ffcf3ff9ffe39ccfcfcccd5667df65abefb8c0000006650330003481a6f00000000000001e79e700001cffffffe66bf33fff2df96401c00000c0c00061861a30c3fffe0001fff000000fff800700c0ccccc0886669a61434d
  | 4, 0 => 0xffffffffffc03ffc01e001c1f0000000000079e79f3cf0739800000000ffffffff800007033330000199965868cb2e0f879f9f9f7403cf3cf9efbffffffffffffff8000003fff83800000000000c30f3c0000e000000333419996596acb2
  | 4, 1 => 0xff007fffffffffffffffffffc1f0f0f0f0e60000079c000000000000000000fff007800707c3c3c3fff801e79e7cfff0000000000003fff03f1e00039ccfffffffffffffe5abffc0001fe01fe0ff0fc0fc7ffe0000000000001ffffffff000
  | 4, 2 => 0x7f87ff83ffff0ff1ff87c1f0000000000079e79f00007399999999aa00000cb5000718ccccccccaa6600069034d1cffe666666ab33fff2df965c63300003328199a69a54d347399fffe0000000000000000e733ffff335599fff96acb2
  | 4, 3 => 0x1ce67e7e7e6bb33efbeddf7dffffffffccd57ffffffffffffc000001ffffff000ff87ffffffc0003c381fffffffff3c1ce67e7e666abfffff2d5f7dc6330000332a999a69a54d347c1e1e1f9fb3ff0c3cf1e79f07c3c3c3c39801e79ffff3c
  | 4, 4 => 0xe0000000003fffff0d000039ccffffccd57fffffffffff8c000000000033000348000007c3c3c3031801e7986cc30ffffffffffffffc30c3061860000cccc00007ffff8003ffc0001ffffffff000000007ff8f83ffffc3c7ffe1861830c3
  | 4, 5 => 0x7ffffffffffffc001ffe0000ffff0000000000003ffc7399999999aaccfbecb56590e73000000001fffffffffff1ce66666666ab33fff2df9640000ffffffffffffffe3ffff8060000000000030c30a0000ff3f3f3f3f779996596acb2
  | 4, 6 => 0xe0f87ffff873c03cf3cf9e79c63300000000199a69a54003ffff9999fffa000000000000e7ffffff335e0000000000000007fff80003ffffc00196439ffffffccd7ffffffffffff8c6600000000000000000007ffc3c3c3fff800000000000
  | 4, 7 => 0x1ce67fe67febffffcbfdfffe39ccffccffd7fffffffffffc7399999999aaffcb2ffd7fff07ffffffc39e01e79e7cf3cffe666667ffebff2cbff5ffe39ccf0f00000667df65abcf3fffe0001ffffffffffff8007fffc0000000000001fff000
  | 4, 8 => 0xe31999999995400d34d2a001c1f0f0f0f0e60061879e3cf00001ffffffff0000000000071fcfcfcfcfba01e79e7cf3ce31999999995400000000001c1f0ffff00007fffff9f3ffc7c1e00001e33000000c18007fffc00000001fffffffffff
  | 4, 9 => 0xe0f800007870000003ce1e780000fffcff07fe7ff7e3fffbfffe01fe01f00000003801f8e0000003334198001960fbee0f87ffffff3ffffffffffffc1f0f0f0f0e60079e79f30c07c1e1e1e1e33fffffffffff80003fc03fc1fe1ff9f8ffc0
  | 4, 10 => 0x1ce67fffffebff3fcbfdffe439cccfcfcfdde665965ab3cc0001fffe0000fffff00079e7fffffffc0001ffffffff000e0fff8787873003fffcffe79c1f00000f0e60079e79f00007c001e1e1e30ff0c30c00618e7333333335599f7df7efbe
  | 4, 11 => 0xff078787fffcffc30ffe7ffe0000ffffff07fe7f97e3ffcb83fe0000000000ffff3f80000003ffc3ff9fe1f81f8fffc1ce66666666abfffff2d5ffe0000ffffff07fffe07e3fffc7380000199a0ccc30cb4659700000003c38001e79e7cf3c
  | 4, 12 => 0xe00000001810000000c206183e0f0f0fffffff861860c30f83e1e1e1e1ccfff3cf3e7ffff8000003ffe198001f70fbe0000000000000000000000000000000000007f861860c30c739818181822cccb2cb50417fffc0003fffffe001ffffff
  | 4, 13 => 0xe31999999995400c30c28618000000000000787fe7e3c0007c1ffffe1e33fffff0c1fff800003c3c0001fe1860000c3ffff800000003ffcf3ff8001c000000000000000079c3cf383e00001e1cc00000f3e79e0e00000033341fe001ff0fff
  | 4, 14 => 0xe00078787873000003ce1e780000ff0fff1ff87e07e3ff0c0001fe01fe0ffffffffffe00e730000333559996596a000e0187fff98113ffffcc29fffc1f0f0f0f0e00079e79f3cf003800001818800000c340000e7300000000000000000000
  | 4, 15 => 0x1ce67e7e7e7bb332cb2d5f7c000000000000000000003ffc7399999999aa00cb200500070003c3c0000001e79e70f3c00007fff80003ffffc001fffc1f0f0f0f0e6007fff9ffcf073980000000000c30c340007f8000003ffe198001960cb2
  | 5, 0 => 0x1ce6000060603332cb2d586039ccccccccd57ffff800000073ff999999afcccb2cb7e59007fffffc001e00000000000ffff80007fffc00003fe000039ccccccccd5666597fff2cb83ffe1e1e1cf00f3cf3ff9e00003fc03fc1fe1f81f8ffc0
  | 5, 1 => 0xe000000000003fc003ce1ffe39cc000000000000065a8000038181818188cccb2cb5659718cccccc00006669a69534d1c00000066683300000019640000fffffffff87e07e3ff0380000001818000000f386187ffffc3c3fff9fffffffffff
  | 5, 2 => 0x1f078787878cffc0003001860000ffffff07f87e07e3ff03fc000001fff0fffffffffff80003fc03fc1ffff81f8ffc000007fffffffc00000000001ffffffffffff8000000000007f9e1e1e1e33ffcf3cf58618f83c3c3c3c67fe1860000c3
  | 5, 3 => 0xe31980007fffc00000d2a0000000ff00ff07f87fe7fffff38c6600006655fffffffffffff8000003ffe1fe187ff3fffffffffffffffffc003fe00003e0f00000f19ff861860c30f8c0000006650000003480007fffc3c3c3c67ffffffff0c3
  | 5, 4 => 0x7fff80003ffffffffffe0000000000007ffff8003ffc73999999ffaaffcb2ff57ffff803fffc0001fffffff0fff00007ff87f83fc3f03f1ff8038000000ccd07f80065832cb83e1e1e0000000f3c00079e707c3c3c3c39801e79e7cf3c
  | 5, 5 => 0x7fffff83fc3ffff1ff8039ccfcfcccd500000000000003e1e1e0000c00f3c0060000e7ffffff335ffffff96ffff1ce666660002b332cb2d400039ffffffffffe67ffe5bffff80000001e1c000f3cf3879e000030303030001861860c30
  | 5, 6 => 0x7f807f83ffff0ff1ff860000ffff00007ffff803fffc0001fe01fe0ff0ffffc7fe00e733333333559996596acb2ffff8000007c00000000000001c0c0c000000061861a30c07c1818181e32ff0820c1061f00000003c38000000000f3c
  | 5, 7 => 0xfffff87800003ffffffffe79c000f0f0f0e00079e0003cf00001fffe0000ffcb20007ff8e0303033334598105962cb200007fffff83fc3f03f1fffe0000ff00ff0780000000000383e1ffffe1cc00ffff3e79e718cffffcccabffffe000fff
  | 5, 8 => 0xffff800000003332cb2d40000000ffccff07ffffffe3ffc80001fe01fffff0fc0fc7fe000003fffc0001ffffe000fffe319800019954000000000000000ffff00007ffff860ffff83e1ffffe1ccfffff0007fff07fffffc001e01fffe7f000
  | 5, 9 => 0x666600003ff2c8001fffffff000000f80781f81c00ff83e1e1e0000c00f3cf3e0000e7300000000199f7d96a00000007f807f83fcff37f3ff9bffff000f00f80780181c000c7399ffff99aaff000cb07ff80003fffc000199f7c000fbe
  | 5, 10 => 0x1ce67fffe66ab332cb2d5ffe000f0f0f000180061800c003fc000001fff0ff000ff879e00003fffffffe00000000fffffff800000000000000e00003e0f00000f187f861860c30c7399999999aa00c30c340007ffffc3c3c39800000000000
  | 5, 11 => 0xff007ffffffc3fc003fe1ffe3e0f3f3f3f3bff861860cf3c0001fffffffffffffffffff8f8fcfcfc3c6ffe79e1870c31ce66666666a8000030c1861fffff0f0f0e60079e79f3cf3f3f9f9f9f9eeccfbefbf7df0e733fffc00019996596a000
  | 5, 12 => 0x1c00000066680000030c1861c1f0000000000079e79f3cf003fe0000000f000000078007fffffffffffe00000000fffe0f800000000000000000001c1f0f0f000000079e79f00007f9999999fbaffcb2cf567980003fc03ffffe1f81f8ffff
  | 5, 13 => 0xffffffffffffc03ffc01e001ffffffffff07ffffffffffff8001e1e1e1c000000f3879e7fffc0000000199f7df7e000e01800001811000000c280000000ff00ff07f87e07e3ff038c60606066543330c34a1a680003ffc3fc1fffff9f8ffff
  | 5, 14 => 0xffff800000003fffffcf80000000000000007f8007fc3fff83e1ffffffff00f3cf3e79e7f8000003ffe1fe001ffffffffff800000003fffffffe0003e00000000007f800060000383e18181e1c800f3cf3e79e7ffc3c3c3fff9fe001ff0fff
  | 5, 15 => 0x1f07ffff878cffc30c3061860000ffff000780000000000000019999980affffffc7e597f8000003ffe1fe001ff0fffffff800000003ff2cbff400039ccccccccd57f8000003ffc7399ffffffff000000000007f803ffffffe000000000000
  | 6, 0 => 0x1ce666667ffff332cb2d596439ccccccccd56665965ab2cb8c66666666550000034a9a68e733fffffffe00000000fff1ce67ffffffff332cb2d5965fe0f0000fff9ff8007fcfffc7399ffff99aa00f3cc3479e0e73333333355ff9e79ebcf3
  | 6, 1 => 0x7f807f83fc3f03f1ffffc6333333332a999a69a5400383818181818800c30f3c618707c3c3c3c39801e79e7cf3ce01818181811000000000001ffffffff0007ffffffffc0000001e1e1e1cc0000000079e0ffffffffffffffffe18ffff
  | 6, 2 => 0xe319981818110ccd34d2a61839ccccccccd57fe5965ab2c87399ff99ffaffffffff7ff9007fffffc001e01ffe000000e0f878787fffc03cf3cf9e79fe00f0f0fff87ff9e7fc3ffc739f9f9f99abcccf3cb5e5900003fffc0001ffe78000fff
  | 6, 3 => 0xffffff8003c03cf00180003e0f0c0c0c117f861860c208739800000000ffcb2cb50007ffffffffffffffffff8ffffe31980001995400003ffe001c1f3f3f3f0e6807bef9f7cf3fffffffffff000000000000707c00003c39801e79e7cf3c
  | 6, 4 => 0x1f078787878cffc30c306001fe000000fff87f8007fc3ffc03fffffe000000fff0078007f8000003ffe1fe001ff0cb21ce67ffe7febff3ffbfdfffdc0000000ffe07f8007fc3ffffc01fffffff0fffff0007ff807030303031001861868000
  | 6, 5 => 0x787878cc00000000187fe000000f0e07f8007fc3fff83e1e1e1e1ccfffffffffff8e733333333559996596afff00007f807f83fc3f03ffff8039cc0000ccd56600065ab2c87398000001a000000030000707c00003c38001e79e7c000
  | 6, 6 => 0x3ffe0000000ff00ff07800000000003fc000001fff0fffffff87ff800000003030198001860cb2ffff80007fffc03fffffe00001f0ffff0006007ff80300000001ff99fe0fffff2fc7fff80703333333159996596acb2
  | 6, 7 => 0x3fffffffffffffff0000ffff800007ffc00003fffffe000f00fff007800707c3c3c3c39801e79e7cf3c00007ff87f83fffffff1fff83fff0f0f0f1fff861863c30c03818181818800c300006187ffffc3c3c399ffffffff000
  | 6, 8 => 0xff80000000003ffc01e00000000000c0c0000000000003fffe0001ffff00000f3e0000fffffffc3c7e01ffe18f000ffff800000003fffffffe1863800ccccccd56600065832cbffffffffe1cc00000000000707fffffffffe01fffe7ffff
  | 6, 9 => 0x1ce67e7e666a803cf0001e79c633000000280000000400038c67ffffffff0000034afff8000000000001fffffffffffe0f878787873003cf3cf9e780000ff33ff2ff87e07e3ff37fc000001fff0ff000ff87ff8e7333333335400000000cb2
  | 6, 10 => 0xe31980000000000000d2a001c60033333328199a69a40d340001fffffe0fcccb2c856590e733ffff335f9996596acb21ce6000000003332cb2d5965fe00ffffffffff8007fc3ffc0381e1e1818800c30c346180f83c3c3c3c6600000000000
  | 6, 11 => 0xffffe6667ffff332cbfff9643fff000000007ffff863c003ffffffffffff00000fff8007fffc0003fffe000000000000000000000003fffffffe0003fcfcccccfdde665967af2c800000001ffff00000000000718ccccccccaa6669a00034d
  | 6, 12 => 0xffe666667ffe80000000000000003333332a800000000d340000000000003334d34a9a6fffc3fffffff9fffffffcffffffffe7e7e7bbfffffffff7df9fcccccccd5667df7dfb2cbf3f800000000ccfbefbf0007ffff3333335400000000000
  | 6, 13 => 0x787800003ffffc001e79fffffffffffffffffffffffc000000000000ff0000000007e7f3f3f3f3dd9996596acb2fce666667e7ab332cbef5f7dfffcfcfcffff7ffdf7ffbfffffffffffffffccfbefbf7df707c3c3c3c399fffffe7cf3c
  | 6, 14 => 0x1999998001400d3400a001ffffccccfffd7fffffffffffffffffffffffffcb2ffd7ffff80000033341fe001ff0cb2fcfe7e7e7e7b800000000001ffccccccccd57fe597feb2cbf0000001f9e0cc000fb87df7ffffffffc399fffffffffff
  | 6, 15 => 0x1fe000000f0e07f8007fc3cf3fffffffffffffff3cffe7fffffffffffffe1ffffffffffffffffffffffffffffffff965ffffffffffffffffff9f3fff83e000000000ffffff3e0007ffc000000001ffe79ffc000
  | 7, 0 => 0xffe6000000003ff2cbff4001fe0000000000000000000003ffe1e1e1e1ccfff3cffe79e7ff333333fff59996596acb2e0f8787878730030c30d1861ffffccccccd56665965ab2cbfffffffffffffffffffffff8180c0c0c0c2266082081041
  | 7, 1 => 0xf0f00000000000000003fffffffffffffffffffff9e7fffffffffffffffffff0fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffd5555543ffffffffea29fe805555fff8550005702bafffff5555550fffffffffa8a7ffffffffffff555d75cfaebffffd5555543ffffffffea292400555555787fa8a28c3fff9100a0a1e1c055514f3879e7ffffffffffff555d75cfaeb
  | 0, 1 => 0xffffd5555543ffffffffea289255ff00ff07f87e07e3ff02f900aaabbbf0aa0008a0575eddfeaaaaa81fffffffbf514be402aaaeefc3fd4536e1fffc9f0f0f0f0e62af9e79f3cf24a55fffeaaf0fffff5187ffb6b57fd03ff1fe9fa1fefff0
  | 0, 2 => 0x92957fffaabc3ffffd461ffe49c0c0c0c0c42261861a30c3ffff5555550faaaebae78007fa015557ffe1fea29ff0fff92957fffaabc3ffffd461fffc9f0a0a0a0862af9e79f1450f100888999a0cc410cb06596ddfffffffdff555d758faeb
  | 0, 3 => 0x92957fffaabc3ffffd461fff48805050d0e02aa8a69c3cf0f399999999aacccb2cb56597fa015557ffe1fea29ff0fffa4402aaaeafc1554534e1fffffffaaaaaa87ffffffffd45293c1e1e1a1c855f3cd3c79e5f7bbffff77f5fffffb7afff
  | 0, 4 => 0xffffffffffffeaabaeb9f5d7c8800000a0802aa8a79c1452f900aaabbbf0ff514db87ff922010103030088821860c309295555500003ffffd460a29fe805555fff87fa8a7fc3ffffd00aaabfff0ff514ff87ff927020202021089861868410
  | 0, 5 => 0xff402aaafffc3fd453fe1fffffffaaaaaa87ffffffffd453fffffffffffffffffffffffeddfffffffdffffffffbffffff40000055403fd453fe0a297deeffffddfd55575c52abaffd00aaabfff0ff514ff87ff9e20111133341100011408a2
  | 0, 6 => 0xf6402aaafafc3fd453ce1fff252affff5578555758002baffd00aaabfff0ff514ff87ffdf201555777e1fea29b70fffa4f078786872157cf34f1e79ffffffffffffd5575d73ebaed900aaababf0ff514d387ffffffeaaaaaa1fffffffff514
  | 0, 7 => 0xb6402aaaeafc3fd4534e1fffffffffffffffd5575d73ebafffff5555550fffffffffa8a727c282828218abe79e7c514a4d078786870157cf34e1e79ffffaaaaaa87ffffffffd453ffffffffffffaaaebae7d75ffffeaaaaaa1fffffffff514
  | 0, 8 => 0x3ce66666666aa2228a295145b6005555ff787fa8a7ec3ffdb5abfe01ff0ff4fd0ff7fe87fffffffffffffffffffffff7d6affa27febff3f43fdffe4788000008880662086581043ffffffffffffaaaebae7d75c94abfffd55e1ffffea30fff
  | 0, 9 => 0xffffd5555543ffffffffea297c80000088807fa8a6dc1450f3991111110acccb2cb52085f201555777e1fea29b70fffffffffffffffeaabaeb9f5d7252affff55787ffffa8c3ffef900aaabbbf0ff514db87ffd278282820210abe79a78514
  | 0, 10 => 0xe44028287870155453ce1e796c80555555f87fa8a29c3ffc910000000100000000200007ffffffffffff555d75cfaeb809078782830157cf1461e79fe805555fff87fa8a7fc3fff93e1e1e1e1cc55f3cf3e79e7fffeaaaaaa1f555d75cf000
  | 0, 11 => 0xa4f078786872157cf34f1e7949e0f0f0d0e42af9e69e3cf293c1c1c1818855f3cd3c69a52201555757e0aaa29a70fff6d6affa27febfd3f43fdffe5c8805555f5f82aa8a79c3ffc0000aaaaaaf000000000575f27c3c3c3c398abe79e7cf3c
  | 0, 12 => 0xe4f878787873157cf3cf9e79ffffaaaaaa87ffffffffd4524a55fffeaaf0fffff5187ffffffeaaaaaa1fffffffff514c0b878787833157cf3c79e79ec805555f5f87fa8a79c3ffffd00aaabfff0ff514ff87ffeddfeaaaaa81f555d758f000
  | 0, 13 => 0x492affaaffbffc3f03f1ffd7252affff55787ffffa8c3ffe93414141010055f3cd3828a618ccccccccaa6669a69534dff402aaafffc3fd453fe1ffe0000555555782aa8a28c3fffffffffffffffaaaebae7d75df201555777e1fea29b70fff
  | 0, 14 => 0x24e0606060621574d34f1a69c9f0f0f0f0e62af9e79f3cf393e1e1e1e1cc55f3cf3e79e6ddfffeabfc1fffffffbffd4e447ad2d7870d5575fce7e7949c0d0d0d0e42ae9a69e3cf1b5aa0001550f00000ae78005f7bbffff77f5fffffb7afff
  | 0, 15 => 0x1b07ad2d2d30ea830c307451edfafffff5fe7fffff9f3ffcf3991111110a888a28a50007ffffffffffffffffffffffff6402aaafafc3fd453ce1fff252affff55787ffffa8c3ffd06ff5554440f00aeb247800727c3c3c3c398abe79e7cf3c
  | 1, 0 => 0x2aaaaabc0000000015d6360f0f0f0f19d5061860c30ef900aaabbbf0ff514db87ff805feaaa8001e015d600f00034e46666626a3332cb0d1965fe805555fff87fa8a7fc3fff6efffffffefffafebfc7ff58000000000000aaa28a30514
  | 1, 1 => 0xe4e0686878721574d3cf1e787988ccccccd06665965832cbfd00aaabfff0ff514ff87ffffffffffffffffffffffffffbef755554442bfffff6f4a29ffffffffffffd5575d73ebaefb55ffffbbf0fffffdb87ffdb7abffff57f1fffffa78fff
  | 1, 2 => 0xdbbfffffffbffffffff7fffffffffffffffffffffffffffffd00aaabfff0ff514ff87fff27c282828218abe79e7c514ffffffffffffffffffffffffc9f0f0f0f0e60051451328a393e1c1c1c18c55f3cf3e69a5f201555777e1fea29b70fff
  | 1, 3 => 0xbe402aaaeefc3b90432c1df7c9f0f0f0f0e62af9e79f3cf3fffffffffffffffffffffff9e733333333551114514a8a2a440282868701554534e1e79252affff55787777da083beffffffffffffffffffffffff927c383830318abe79a7cd34
  | 1, 4 => 0x1b07afafafbcea830c3075d749e0f0f0d0e42af9e69e3cf093810101010855d34d3c28a5fa0155577fe1fea29bf0fff2440202060601554534e1a69b63f3f3f3f3bd5165961cb2ffd0000015500ff514ff828a5220000020200aaa29a70514
  | 1, 5 => 0x3ce66666666ab332cb2d5965c9f0f0f0f0e62af9e79f3cf3fffffffffffffffffffffffd2783d7d757f0abe79a78ffffffffffffffffffffffffffffe805555fff87fa8a7fc3ffe93c1e1e1a1c855f3cd3c79e7fffeaaaaaa1fffffffff514
  | 1, 6 => 0x492aff807f83fd7f53f7ffa8dad5ff40ffc7f87e07f3ff806eff5554140faaaeb0c78005b703575757f1ffa69a78fffffffd5555543ffffffffea2878805555ddf8662086583bee93c1c1c1818855f3cd3c69a1220000000200aaa28a70514
  | 1, 7 => 0xdbbfffffffbffffffff7ffff49e0f5f5d5fc2af9e69e3fff6efffffffeffffffffdfffff27c3c3c3c398abe79e7cf3c5b0f8787978dea830cb0e18678805555ddf86ea8a6dc3fffb5abfea1ffcff5fd4fffffe7fffffffffffffffffffffff
  | 1, 8 => 0x7deeffe67febea2b8ab9f5c5b77ffafafa67ffffffeffcf0f399bbbbbbfacccb2cb577dffffeaaaaaa1fdddf7def410ff402aaafffc3fd453fe1ffe377fafaf0f1fd5575863c30fb7ebffe1ffcff5ffcfffffe3b3683c3e96795418744c0c3
  | 1, 9 => 0x92957fffaabc3ffffd461fff7deeffffddfd7ffffedebfff9341e1e1e1c055f3cf3879e49001555555e1fea28a30fff6dffd5555543c02baeb9e000dad5ff40ffc7d0560573eb824a55fffeaaf0aaaeb000575d270202020210aba69a78514
  | 1, 10 => 0x34e46666626a3332cb0d1965ffffeeeeeed7fffffffff6db93e1e1e1e1cc55f3cf3e79e24dfeaaa8a81e015d658f0005b000282978c2a8000b00187b77fffffff7fffffffeffffcff9f1515150beecf3cf5a0800001555555e000000000aeb
  | 1, 11 => 0xb6f57fffeafe3bbbef0d1df7fe805555fff87fa8a7fc3ffefbdddddd99aafffffdbd6db005feaaa8001eabffea3f51424e0606060621574d34f1a69b77fffffff7fffffffeffffe93fff5f5a1cf55fffd3ff9e7ffffffffffff555d75cfaeb
  | 1, 12 => 0x5b1f9797978dea8b2cb0e18749eefafad0e52afffe9ebcf1b5aa0001550f00000ae780012703575757f089861868efbb6d57fffeafc3fffff4e1fff0000505050602aa8a28c3cf293e1e1e1a1cc55f3cd3e79e0d83c3c3c3c67541861830c3
  | 1, 13 => 0x41bfd5551103c02bac91e001ffffaaaaaa87ffffffffd4516eff5f5e5e3faaaeb2c786180001555555e000000000aebbed57fffeefc3bbbef2c1df6c9d0f0c0f0c62af9a79f3cd16c3ebebefef7aa0c32c3d75c94abfffd55e1ffffea30fff
  | 1, 14 => 0x24e0404040421574d34f0a297de0f5f5ddfc7ff9e6de3ffffffff5f5f5cffffffffff9e7ff83d7d7fff1ffe79ff8fff1a070787868caa830c2041877dccddddddfd7fedb6debffc0000aaaaaaf0555145187ffff7c3d7d7f7f9ffe79f7cfff
  | 1, 15 => 0xfffffd7d7d73fffffffffe7879ccccccccd56665965ab2cbffffffffffffeeefbef7f7dffeabffffffe1fffffff0fff5b0f8f8f9f9dea830cb0e59648804444c4d02220861832cafbddffffbbfafffffdbd7ff9220101030300aaa29a70d34
  | 2, 0 => 0x6d6aaaaaffffc00002b9f5d6360005050f1855000060030e93818181818855d34d3c69a7ffffffffffffffffffffffff6fd7ffffaff3fffffcf9fffcbfffafaf2e7aaffffbffcf093818181818855d34d3c69a5b6abfffd57e1ffffea70fff
  | 2, 1 => 0x155451460a297deeaaaa88857ffffede945393e1e1e1e1cc55f3cf3e79e7b7ebffffd7f9fffffe7cfffffffd5555543ffffffffea2849c0c0c0c0c42ae9a69e34d2db55ffffabf0fffffd387ffe4dd7ffc3fd9febff9fbfffc
  | 2, 2 => 0xe4e0686878721574d3cf1e79b77faaaaaa07fd7f5fe3d4009100aaaaabf000000020575beb57fd13ff5ff9fa1fefff2e4f878787873157cf3cf9e7868804444c4d06620861832c80000aaaaaaf000000000575c4c97c3c16986abe78bb3f3c
  | 2, 3 => 0xff6affaaffffffff53ffffffc9e0f0f0f0e42af9e79e3cf24a41ebeaaaf0fff3c5187ff8000000000000aaa28a305143ce66666666ab332cb2d59657c805555ddf87fa8a6dc3fff6efffffffeffffffffdffff805feaaa8001e015d600f000
  | 2, 4 => 0x3f4022a2e7ec3b90433c19e77c805555ddf87fa8a6dc3ffc9381898989a844c30c346597fffffffffffffffffffffffa4f0787868720028a20914516deaffffd5fc7ffffe9e3fff6cabfeabfefffffd4fdffffad87c3c3cbc6f541865870c3
  | 2, 5 => 0x155451460a29cbf1f0f0f2e6aaf9e7bf7cf09381a1a1a1c855d34d3c79e72743c343c398abe69e7cf3c9295555500003ffffd460a2879ccccccccd544451452a28afb55ffffbbf0aaaeb8a0575c94abbbb91141ffffea30db6
  | 2, 6 => 0xb6402aaaeafc3fd4534e1fff7deeffffddfd7ffffedebffc26ff5554140f00aeb0c78007b6abffffd7e1fffffe70fffe4f87afafaff157cf3cf9fff7dccddddddfd7fedb6debffe93c1e1e1a1c855f3cd3c79e1270303030310aba69a78d34
  | 2, 7 => 0xbfd5550003c02bac01e0016deaffffd5fc55575c122bad242a00005407000002c38001e2011113334198821960cb2bed5555544403fffff6e0a29fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 2, 8 => 0xa440282868701554534e1e7949e0f0f0d0e42af9e69e3cf393e14141410c55f3cf3e28a52783c3c34390abe79a78f3ce4402aaafafc155453ce1ffefedf0f0faf9fd5061d73c30efbddffffbbfaeeefbcb577dd270343434390aba69a78f3c
  | 2, 9 => 0xe4402aaafafc155453ce1fffc9f0e0e0e0c62af9e79f34d293c1e1e1a1c855f3cd3c79e1e733333333559996596acb2ff402aaafffc3fd453fe1fffedfafffff5fe55575d132bacf399999999aacccb2cb56597fa455557ffebfea29ff5fff
  | 2, 10 => 0x9295005f801c02c0bc02001edad50000aa87aaa8a7ffd4516c3e14145407aa0c32c3800727c3c3c3c3980145144ca2800bfffffaabfc02bac01f5d7fe805555fff87fa8a7fc3ffe9341c1c1818055f3cd3869a005baaaa80014015d600a000
  | 2, 11 => 0x6d6aaaaaffffc00002b9f5d6b61f0f0f2f1bd5061961c30c0000000000005551451828a7f2015557f7e1fea29f70fffff402aaafffc2a8002b815d6dad5aa00aa87fa7e87fbd442dbd5ffffabf8fffffd3c7ffc048282800000abe78a30514
  | 2, 12 => 0xe4f852d2d2cf157cf3cf8bae79cc888888856665965a904091000001010044410c302080d83c3c3c3c67febaebb35d7ffffd5555543ffffffffea29c9f0f0f0f0e62af9e79f3cf1b5aa0001550f00000ae78005f6abffff77e1fffffb70fff
  | 2, 13 => 0xfffffffffffffffffffffffedbaaaaaaaa8000575d7000036efffffffeffffffffdffffbef76aa22aa1ff9fe5fef510e4fffd7d7873d57fffcffe7879ccccccccd56665965ab2cbfffffffffffffffffffffffffffffffffffffffffffffff
  | 2, 14 => 0xbef77fffeefebfffff6f5ffe79cc888888856665965a904106ff5554440f00aeb2478007fffffffffffffffffffffffe4f878707863157cf3cf9e697dccddddddfd55451452abac6ee14b4a1e3caaa280c6061d220101030300aaa29a70d34
  | 2, 15 => 0xe4f878787873157cf3cf9e79ffffffffffffffffffffffffffffffffffffaaaebae7d75ffa015557ffe1fea29ff0fffbef77fffeefebfffff6f5ffffe805555fff87fa8a7fc3ffdb5aa0001550f00000ae78007ffc3d7d7fff9ffe79ffcfff
  | 3, 0 => 0x3ce66666666ab332cb2d596549c0d0d0d0e42ae9a69e3cf0f399999999aacccb2cb565936f57ff03ff1fe9fe1fefff0a4f078786872157cf34f1e797deeffffddfd7ffffedebffd04aa0000440f000002478007fffeaaaaaa1f555d75cf000
  | 3, 1 => 0xa4f050504042157cf34f0a28340005050d1855000040030c6c1e14141403aa0c30c1800005fffffd55fe015d600faeb922aaaaaaabfffd45147ffffffffffffffffd5575d73ebafffff5555550fffffffffa8a727c3c3c3c398abe79e7cf3c
  | 3, 2 => 0x6d6a80005543d55453ffea28017faaaa0007aafffa8fd453fffffffffffffffffffffffad97c3c3cbc7f5418658f0c324fff5756063d13bef0df860fbddffccffd7fe7f97fbffc802ff5554000f00aeb0078005f6abbbbb3341fffffb70db6
  | 3, 3 => 0x492aff807f83fd7f53f7ffa9c8805555f5f82aa8a79c3ffc0000aaaaaaf000000000575f22014143c380aaa29e70f3c3cffd5554443f33bef2de821ffffffffffffd5575d73ebafffffffffffffffffffffffff27c3c3c3c398abe79e7cf3c
  | 3, 4 => 0xbef77d7d6c72bfffff6f5e7986001111332811000120092493818181818844c30c346187f7fbfffff7fdffffff7efffe4f878787873157cf3cf9e7878804444ccd06620865832ca4afffffeaafffffff51ffff804aaaaa80000015d6000000
  | 3, 5 => 0x3fe7e7e7e7eefbb3cf3d79e7803030303022089861850c306c1e1e1e1e33aa0c30c18619e733333333559996596acb234c4666662683332cb0c196449aa00aa0080000158100003db55ffffebf0ffffff387fff27c3c3c3c398abe79e7cf3c
  | 3, 6 => 0x3cffd5554443f33bef2de82079ccddddddfd6665965abbec6c1e1e1e1e33aa0c30c1861e9ceffffdddebffffeeb5fff3c402aaaeefc3310432c1df649c0c0c0c0c4004104122080f100888999a0dd514db86db7fffeaaaaaa1fffffffff514
  | 3, 7 => 0xe4f87afafaff157cf3cf9ffffffffffffffffffffffffffc9381a1a1a1c844c30c3471c2184c0c0c8c2a44082485041e4f878787873157cf3cf9e797deeaaaa88857777de5a904393e1e1e1e1cc55f3cf3e79e16713030323148986196ac30
  | 3, 8 => 0xff47afaffffcffd75ffe7fff6deaeaeac0c47ffffe9e34d0b1880001110a000008a50005e7b3f3f373d599d7596aeba3fe7e7e7e7eeeaa38e3971c7ffaaaaaaaa807ffffffc1453ffffffffffffffffffffffffffbbfffffff5fffffffafff
  | 3, 9 => 0x1b078787878cea830c306187fffffffffffff777df7bfbefffe1ebebfffcfff3cffe7fffffffffffffff555d75cfaebbce66e6e6e7ab776db6f5f7d2128fcfc54706efdf28c3ef8ff9f9d9d9dabeecf3cf5e597b2015557d7e1fea29e70fff
  | 3, 10 => 0x24e6646460629132cb0d586079c0c4c4ccd46661865a32cbb7ebe1e1f5cf55f3cffff9e32340000282180000144c00000bfd5550003c02bac01e0007fcfcfcfcfddffefbefef7deffdfffffbffbfffffdfdfff9ff3f7f7f7ff7dd9e79ebefb
  | 3, 11 => 0x1b078787878cea830c306187252affff55787ffffa8c3ffcf3999191918acccb2cb56181e7ffbbbb335f99df796fcb23ee767e7e6eebbb3cf2d59e79375fff0ff67d0574563eba3fffffffffffffffffffffff9e7f3b3b3335d99d7596ecb2
  | 3, 12 => 0x492aff807f83fd7f53f7ffa9ffffaaaaaa87ffffffffd4506c00aaaabef0aa0000c0575e9cabfffddde1ffffeeb0fff3cfff777666be22bae29f145ffffeeeeeed7fffffffff6db6efffffffeffffffffdffffdf7bbffff77f5fffffb7afff
  | 3, 13 => 0x3fe7e7e7e7eeeaa38e3971c77deeeeeeccd555575c52a288f399999999aadddb6dbd6db36a000002aa00000015c000041088000110140000090a0007fffefefcfdff777de7bf3cefbddffffbbfafffffdbd7ffffa015557ffe1fea29ff0fff
  | 3, 14 => 0x3ce66eeeeefeb776db6f5fff7decfdfdddfd7ffdf6debffef341e9e9b9e0ddf3cdb87df3ef77ff77fffff9fe5fefffbe4402828787000000288145079ccccccccd544451452a288f399999999aadddb6dbd6db00001555555e000000000aeb
  | 3, 15 => 0xfff87afaffff3ffcf3ff9fff79ecfcfcdcf56efdf6debefb0c0022226650331043481a6f268282828200abe79e705143cfff777666bf33bef2df96449c0c0c0c0c42261861a30c1b5aa0001550f00000ae7800610c8ccccc4a86669a61434d
  | 4, 0 => 0xbfd5550003c02bac01e001c9f0a0a0a0862af9e79f1450f3991111110adddb6dbd28a1a7233333135199965868cb2e4f878f8f8f7157cf3cf9efbffffffffffffffffffffffff93810101410855d34f3c28a1e2011113334198821960cb2
  | 4, 1 => 0xffffffffffffffffffffffffc9f0f0f0f0e62af9e79f3cf000000000000000000000000727c3d7d7d7f8abe79e7cfffdb2ad5005503ffff53f7ea297deeffffddfd7ffffedebfff24abfea1fecff5fd4fdfffe24956a802a81febfa9fbf514
  | 4, 2 => 0x5b2fff87ff8ffebf0ff1ff87edfaaaaaa0867fffff9f1450f399999999aa888a28a5451618ccccccccaa6669a69534d3cfff777666bf33bef2df96586333333332a999a69a54d36fbddffffbbfaaaaeb8a55759e7bbbbbb335599df796acb2
  | 4, 3 => 0xfcfe7e7e7e7bb77efbefdf7dfffffffffffffffffffffffffd00aaabfff0ff514ff87fffffffebebeb9ffffffffff3cbef77f7f6e7abfffff6f5f7c821100002202888821a54410fd1e9e9f9fb3ee4d3cf1e79f27c3c3c3c398abe79e7cf3c
  | 4, 4 => 0xb6f5555540423fffff4f0a297deeffffddfd7ffffedebfff0c000000440033104348082127c38383031889c7186cc30ffffffffffffeaabaeb9f5d7252affff55787ffffa8c3ffc0000aaaaaaf0000000005758d83c3c3c3c67541861830c3
  | 4, 5 => 0x92957fffaabc3ffffd461ffe000055555578000000002baef3d9d9d999aaddfbedbd6db1e73222222215bbb6db7a5143ce66666666ab332cb2d5965b77fffffff7fffffffefffff0060404040041130c30a0821ff3f3f3f3f77dd9e79ebcf3
  | 4, 6 => 0xe4f878787873157cf3cf9e79863322222202999a69a54413ffffffffffffaaaebae7d759e7ffbbbb335f115d714f8a292957fffaabc3ffffd461ffe79ffeeeeccd7eefffedff6db0c6644444405222492428007ffc3d7d7fff9554515ccaeb
  | 4, 7 => 0xffeeffeeffffffffdbfffffefbddffccffd7feffb7ffffd8f399999999aadddb6dbd6db727ffebebc39eabfffe7ff3cffe66eeefffebff6dbff5fff79ecf8f8d8e56efdf6debcf3ffff5555550fffffffffa8a36b540002aa1e000015cf000
  | 4, 8 => 0x41199111110140092490a001c9f0f0f0f0e62af9e79f3cf00000aaaaaaf000000000575f3fcfcfcfcfbaefefbefdf7dc3199999999548892490a493edfafffff5fe7fffff9f3ffc240a00001403000000c18007fffeaaaaaa1fffffffff514
  | 4, 9 => 0xe4f878787873157cf3cf9e79b37dfffcff77fefff7effff8910000aa01f000000020015de201515373c1baa29b70fbeffffffffffffffffffffffffc9f0f0f0f0e62af9e79f3cf06c1e1e1e1e33ff5d75d9aebe4dd7fe83fc1febff9fbffd4
  | 4, 10 => 0xffffffffffffffbfeffdfff679cccdcdcddd6665965ab3ce4a55fffeaaf0fffff5187ffffffffffffffffffffffffffe4fffd7d7873d57fffcffe79c9f0a0a0a0862af9e79f14506c141e1e1e30aa0c30c00619e73333333355bbb6db7adb6
  | 4, 11 => 0xff47afaffffcffd75ffe7fffb77fffffff7fff7fdfebffef93ff5555410f55ffff3fa8a24957fd43fd9fe1f81f8ffe83ce66666666ab776db6f5b6db77fffffff7fffffffeffffcf381898999a8ccc30cb4659722014143c380aaa29e70f3c
  | 4, 12 => 0xc00008081810044410c20618360f0f0f0f19d5061860c30fdbe1ebebebfcfff3cf3e7ffffa015557ffe1fea29ff0fff92002aaaaabc2a80000015d6000000000000000000000000f3991919192acccb2cb52497fb555557fffffea29ffffff
  | 4, 13 => 0xc319999999954ccd34d2a69b9375aaa0aa07faffe7efd4526e5ffffebef3fffff5d9fff890283c3c1461541860000c3ffffd5555543ffffffffea29c8805050f0e02aa8a79c3cf391a0a0a1e1cc55514f3e79e1e20111133341baa29b70db6
  | 4, 14 => 0xe44028287870155453ce1e789255ff05ff1ff87e07e3ff0d24abfe01fe0ff5fd4fdffea1e732222222159996596a410d29d7fffbabd3ffffdc69fffc9f0f0f0f0e62af9e79f3cf0918000010108000008240005f7baaaaa2215555d714a000
  | 4, 15 => 0x3ce66e6e6e7ab332cb2d5d74000000000000000000000000f399999999aa888a28a545172683c3c3c380abe79e70f3c92957fffaabc3ffffd461fffc9f0f0f0f0e62af9e79f3cf0f3991111110acccb2cb52087fa015557ffe1dc821de0efb
  | 5, 0 => 0x3ce664646462b332cb2d58617deeeeeeccd57ffffedeb6d8f3bb999999afcccb2cb7e59005feaaa8001e015d600f0006d6a80005543c00002b9e00079ccccccccd56665965ab2cb93ebe1e1e1cf55f3cf3ff9e6ddfffeabfc1ff5fd7f8ffc0
  | 5, 1 => 0xf6402aaafafc3fd453ce1ffe58c40000888500000452800093818181818844c30c34618618ccccccccaa6669a69534d3c40222266683310432c19649255ff55ff7ff87e07e3ffaf91008081c18055514f3869a7fffffffffffffffffffffff
  | 5, 2 => 0x1b078787878cea830c3061869255ff00ff07f87e07e3ff03fd00aaabfff0ff514ff87ffed957fc03fc1ffffa9fbffd4492affaaffbfe82b02b1f5d7ffffffffffffd5575d73ebacff9f1f1f1f3beecf3cf5a698d83c3c3c3c67541861830c3
  | 5, 3 => 0x41088000110140000090a0009255ff00ff07fafea7efff510422000044055551475aa8a7fa015557ffe1fea29ff0ffffffffffffffffffffffffffe120500000a0180000060c001040000004400000002400007fffebebebe7fffffffff5d7
  | 5, 4 => 0x92957fffaabc3ffffd461ffe0000000000002aa8a28c1453ff99bbbbfffaffdb6ffd7ffffeabffffffe1fffffff0fffc9bafff87fb3fc3fa3f1ffd17c804444ccd07fa8a6dc36db93e1e1e1e1cc55f3cf3e79e727c3c3c3c398abe79e7cf3c
  | 5, 5 => 0x49bfffd57f83fc3faff1ff8179ecfcfcdcf544555452aaa802e14140000c00a280060005f7ffffff77fffffffb7ffff3ce644444442b332cb2d482079ffffffddffe677de5bfbef9341e1e1e1c055f3cf3879e126030303030089861860c30
  | 5, 6 => 0x492aff807f83fc3f03f1ff81252affff55787ffffa8c3ffd24abfe01fe0ff0fc0fc7fe05f733777777f5dd96596aefb24400000004000000008000049c0c0c0c0c42261861a30c06c181a1a1e32aa0820c1061f22014143c380aaa29e70f3c
  | 5, 7 => 0xfffffd7d7d73fffffffffe79c9a0f0f0f0e02af9e79c3cf24a55fffeaaf0fffff5187ff9e2313133334598925962cb2492affaaffbffc3f03f1ffd7b77fffaaff07d5575d63eb0393f5f5f5e1cc55ffff3e79e69ceffffdddebffffeeb5fff
  | 5, 8 => 0xffffd5555543fbbbefbde821b77fffeeff57ffffffefffd924abfe01fe0ff0fc0fc7fe0494abfffd55e1ffffea30fff41088000110140000090a001252affff55787ffffa8c3fffdbf5ffffebfcffffff3e7fff27feaaaa821eabfffe7f514
  | 5, 9 => 0x92846eeeaabc3ff6d9461ffe4880000000800280a01c005393e14141410c55f3cf3e28a5e7b2a2a22215bbf7db7a514492aff807f83fc7f13f3ff886c8a000f009805001810000efbddffffbbfafffffdbd7ffc94abfffd55e1ffffea30fff
  | 5, 10 => 0x3ce66eeeeefeb332cb2d5df6000f0a0a000180061800c003fd00aaabfff0ff514ff87ff80001555555e000000000aeb244000000040000000080000360f0f0f0f19d5061860c30cf399999999aacccb2cb56597ffffebebeb9f555d75cfa28
  | 5, 11 => 0xffd57ffffffc3ffffffe1ffe360f1f1f1f39d5061860cb2d24abfeabfefff5fd4fdffff8d8fcbcbc3c6f545961870c33ce66666666ab332cb2d5965fffffafafae7fffffffffcf3f3f9f9f9f9eeddfbefbf7df5f7bbffff77f5dddf796aefb
  | 5, 12 => 0x3c40222266683310432c1965c9f0f0f0f0e62af9e79f3cf000aa0000000f000000078007ffffffffffff555d75cfaebe4f8505050430028a2898001c9f0f0f0f0e62af9e79f3cf0ff999b9b9fbaeecb2cf5679a4957fd57fdffe1f81f8ffeb
  | 5, 13 => 0xffffffffffffeaabaeb9f5d7ffffffffffffffffffffffff9341e1e1e1c055f3cf3879e7fffeaaaaaa1fffffffff514400800001001000000808001b655ff55ff7ffd7e07e3ffaf0c60626266543330c34a1a6eddd7ffd7fdffffff9fbffff
  | 5, 14 => 0xffffd5555543ffffffffea280000000000002aa8a28c145393e1ebebebfc55f3cf3e7ffffa015557ffe1fea29ff0fffffffd5555543ffffffffea28360000000a0055000060000393e1e1e1e1cc55f3cf3e79e7ffc3d7d7fff9ffe79ffcfff
  | 5, 15 => 0x9b97ffffafbceaabac3075d60000000000000000000000036effdddddcafffffffdfedb7fa015557ffe1fea29ff0fffffffd5555543ffffffffea297dccddddddfd7fedb6debffcf399bbbbbbfa888a28a5575ffeabffffffe1555d75c0aeb
  | 6, 0 => 0x3ce66666666ab332cb2d59657deeeeeeccd57777de5ab2c9042222226655000002429249e733777777f51114514aaeb3ce66eeeeefeb332cb2d5df7fe855555fff9ffa8a7fcfffefbddffffbbfafffffdbd7ff9e733333333559996596acb2
  | 6, 1 => 0x492aff807f83fc3f03f1ff8186333333332a999a69a54d3793818181c18855d34f3c69a7b7c3d7d7d7f9ffe79e7cfffc01818181811000820808411ffffaaaaaa87ffffffffd4500000a0a0a0c0000000005140ddfffffd7dff555d618faeb
  | 6, 2 => 0xc319991919114ccd34d2a6197dccccccccd57fedb6deb6dbffffffddffafffffffffffb005feaaa8001e015d600f000e4f878787873157cf3cf9e79ffa0f5f5fff87ff9e7fc3ffcf39f9d9d99abcccf3cb5e59494abfffd55e1ffffea30fff
  | 6, 3 => 0xbfd5550003c02bac01e000360f0e0e0e11d5061860c20afb991111110affdb6dbd28a7fffffffffffffffffffffff41088000110140000090a001c9f3f2f2f0e6aafbef9f7cf3ffffffffffffaaaebae7d75b234000028218aaa29e7c514
  | 6, 4 => 0x1b078787878cea830c306187fe805555fff87fa8a7fc3ffc02ff5554000f00aeb0078007fa015557ffe1fea29ff0ffffdfefffe7ffbff7ffbfffffdfe805555fff87fa8a7fc3fffff55fffffff0fffffff87ff927030303031089861868c30
  | 6, 5 => 0x282828c000000000187fe805555fff87fa8a7fc3fff93e1e1e1e1cc55f3cf3e79e1e733333333559996596acb2492aff807f83fc3f03f1ff8078c44444ccd56620865ab2c891000000010000000020000727c3c3c3c398abe79e7cf3c
  | 6, 6 => 0x1b655ff55ff7fd5560563ebafff55fffffff0fffffff87ff9a2011113134198821860cb26d6a80005543c00002b9e000017aaaaa00060057580300036ebbffbbfeffffff6fdffff9e733333333559996596acb2
  | 6, 7 => 0x155451460a28dad50000aa8780000573c00002ff5554000f00aeb007800727c3c3c3c398abe79e7cf3cdbbffffd7fb3fffffff7fff8365f0f0f0f1fd5061863c30c93818181818844c30c346187ffffebebeb9ffffffffff3c
  | 6, 8 => 0xbfd5550003c02bac01e00048804040c0c0000004102081b5aa0001550f00000ae780004dfeaaa8281e015d618f000ffffd5555543ffffffffea2878804444ccd06620865832cbffffffffffffaaaebae7d75f27ffffffd7feabfffe7ffff
  | 6, 9 => 0xbcf67e7e6e7ab77efb6f5f7c0000000000000000000000010422aaaaeef500000242d758000000000000aaa28a30514f6fd7d7d78733fffffcf9e789255ff11ff2ff87e07e3ff27ff55fffffff0fffffff87ff9e733333333551114514a8a2
  | 6, 10 => 0x41088000110140000090a001862233333328199a69a40d376efffffffeffeeefbed7f7d9e733333333559996596acb23ce644444442b332cb2d4821fe805555fff87fa8a7fc3ffe93c1e1e1a1c844e38c3471c0d83c3c3c3c67541861830c3
  | 6, 11 => 0x7deee666776bf332cbbdf964377faaaa0a07d5575863c003ffffffffffffaaaebae7d75b6b540002aa1e000015cf000000000000000155451460a287bcdccccced5e665967af2c800000000000000000000000618ccccccccaa6669a69534d
  | 6, 12 => 0xffe66eeefffeaaa28ab955d6000011111128000000000924000000000000111041080827ffebfffffff9fffffffcfffffffff7f7f7bffffffffff7df9fcecececd76efdf7dfb6dbf3f95151510eddfbefbf28a7ffffbbbbbb5f555d75cf8a2
  | 6, 13 => 0x92957d7d28303ffffd461e79fffffffffffffffffffffffe480000000000ff51451828a7e7f3f3f3f3dd99d75d6eebafce66e6e7e7ab776dbef5f7dfffcfdfdffff7ffdf7ffbfffffffffffffffffffffffffffb7ebebebc399fffffe7cf3c
  | 6, 14 => 0x199111000140092400a001fffffffffffffffffffffffffffffffffffffffffffffffffa011113bb41fea29ff0db6fcfe7e7e7e7ba22aaaa9d555ffcccccceed57fedb7feb6dbf100a8a9f9e0dd514fb87df7fffffffffffffffffffffff
  | 6, 15 => 0x9295555500002aabac000001fe805050fae07fa8a7fc3cf3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbf55555410cffffff3e28a7ffc28282aa19ffe79ffc514
  | 7, 0 => 0xffe644445542bff6dbff4a29fe800000aa80550005700003ffe1e1e1f5ccfff3cffe79e7ff337777fff5dd965deaefbe4f8787878731138e38d9c71ffffeeeeeed7f777df7bf2cbfffffffffffffffffffffff8180c0c0c0c2244082081041
  | 7, 1 => 0x10120f0f050600051400028a3fffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 95 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 95 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 907 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 907 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 907 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 907 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 8
  | 6 => 301
  | 7 => 1264
  | 8 => 639
  | 9 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe68d70d5e61b55727b3476174144fd6739761b312de2a9dd1de32abc1723d2a7
  | 6, 0 => 0x3c3f13843aac7aee3a5adc0139ffefc93948ccd737e2bb0737878bda370bd9b735f2943a35ee7400340b749830bc59a8302f06652f75b3682f03729a2dc08aaf2cd822a32c6866752b628c232b55833a2a5478942a4aaae32a02c32e29373c2c28c89768270efaa7262e9ad2261ab0d2260a110524d2b392249a5f7f2465881920fbb69c20eef53e205d20be1fe52b991f8dc9211b44524a1a94582418792c7c1869082d1353bfba12b6efe111d6798911cc76e7117be1b21116da3c0f3586570eee7e5e0d42ef720b59771e0addc3d50a336b66089e00ac0815afd408081b6f0697ad3605ea5fdd04fcc7b00453b61d03f99fc3029db88300c81b920072688c
  | 6, 1 => 0x6dcef25c6d484e216cbe3f386a3cbb5d692c3e1068167f756807925567d056d0661891cf6556010064719ffb63ec987c628b6c5f61a1866560e3d8ae603a7773601e514f5f0cc5f45ec0473e5e4e5a3f5e41f5885ca5c0405c34ead85b8844e55b5480065a4285cd58236f0f565162f856460370553edd2854ac7cc7549fc7f75439c86f54147d7a516df80151386da9513209954fc58ae34e571a5c4d9787324d918bc94ce779a24c1573b74b9ba3ea4abc29ab490631db48401b454807c04e47fa6aee47bee8d846cf5a8e46435e3c4483c76c441c39d0423ca4ec4132c7593ef665503eaedd9f3e9267dd3e71a7183d7680e93cd7cae53cc953333cac987d
  | 6, 2 => 0xa1650ee9a09c37de9fcd0b759f39a85e9f328e169eb02ad39cfafee29b21124d9929ea7298e29668971d0ff596a4f9c0954ddb39951cfd6194953a389464c08e943610e7922f3d6290952a708f7fd28d8f71a4c18cfbef4c8c0236ae8bdb09aa8abc7fad8a4b7a8489ccfdcc8962e89588c28bc687c23f65878afc0f85927dc0855f4ae184ee62b4836b2d9e830c9d94822c32c281d0dfd6815774db80a051e9805a86237fc6f6717f2d6e337efa5e287e673ccf7d78457a7cbf41307c7b2fc47ac603d37ac1f10a7a3c272f7845aabd770917d676d4c306756cf263749c18d87318e02a7244487b71fa85f270ed799f6ffa42536fd9d41e6f6609b36f1c74b1
  | 6, 3 => 0xdc242db4dbecbf4adbcd7b5cdaef20b9daa2069fd968b742d84b7e77d8295da9d779fa30d66bd902d57b893ed52ce0a0d2b01cbad12696d8d0bff5edcf42ce4dce94a5f6ce71ea3acd491dc2cbc1d730cab14746ca889f4dc7761931c773ea9ac622e4edc5bec1e1c521da47c39a09f8c14190a0c11ed75ac0f055c9be6a7facbdca84bdbb179177ba2f0b1db9d26644b908ae6cb6ff7876b6ca3547b5890e8ab4f82930b3694a77b3468e2fb21a17efb047b826ad3a5e9bac5900f2abad13c6aa36fc99a9f7eb0da9f73a74a76f4339a6e6e17da5e60416a4ea2474a405dae5a3e17beca351d6e1a32a8da4a2e5d1f4a2c30008a2ac0518a20a6932a170f135
  | 6, 4 => 0xfeb9fa2ffe1534b5fd58ce12fcadb9cefc533bfafb2d7e1bfa9a7e07f9c7d885f9aef53ff90f573bf75b5777f4e517c9f490ecd5f40cd23cf2f843a0f2f4f0fcf2c731c9f11ec4abeee1df2dede3cc74ecf4ddb2eba2b584ea4cbfedea1a851ae9247c0fe857dffce7e56e0ee756d556e74f12ace7037e23e6f91584e669059de66251a2e4ad28e9e4061119e399db1ce2c7cca1e1adce11e0778ddce003dd2cdff8a220dfcae0e0decfbab1dda1e803dda12460
  | 7, 0 => 0xcebf57e0cd582ae0cbe7aec0cb1ef6c0c902a490c3825710bb3ce1c0b9cd77b0b9916730b5dff560b3b2a3a0b20270b0b1545f70b0c56a20ab1d04f0a503fce0a448bfe0a43a2c80a35e04f0a27a3d70a106d070a0cd57a098bc15f098867910975d7d209380fd40901a06208c240fe08b4f0a3089e00ac07b3f6a5076ca8b50706b2c406eb86ba06ce89bb06a082a0060df97305f4b6be05d205cc05936841051f44d704fa501804f27c6e04d04f7504bc783904b784ae04a619a8045ad59203b6601303b4e846037b8987032b7c5c031ccbe5031c44c002f6ee5302d6b5970286d2bd01065a0200ddacaa00d8554d00ab292d00a4a32e006f4674002483ea
  | 7, 1 => 0x1706d02816d5794f16a43b1a1690cf79166030cc1656649f1626f008161db57d15c9631715b587c91581e15915620f6f1524509814c20e4a146759381443e5c613ffcb9c13cca60e13b644a213a9910b13a5768b137c4e3813525e141336bf781313846d1310a96d12b4c040129c4b0a1269369b12344f2212267b1d1224450012210860120d0f3e11d9037211bef23911baf47f11a581a2114521371100ace410cb24df10c2f50510b8574d1099bed010820ec2106f59aa1055792e1051637010215d4f1004af020ffb2b260f63c4990f51ff090f3775340e926f6b0e6bf76b0e602a860e2613790e18e35e0e150fb00ddfc2d80da7646b0d8c98da0d65691d
  | 7, 2 => 0x249f76b3248359c3245979bf23f4142323daaaca23bd7fd623977c0c233bb589231e03d822ee679722bed46022bcc22e222e29c822290fc9220de889220049b521aab8b821a1d7c621811b9d2179fbd5217042062158a4ee20f3be7620f2b3e120e5525020d7c66920cdd00120917237207271d820404435202c095d1ffdbfd21fbbfa2b1f5c86281f370ef21e9c7e4d1e89ccb61df0210f1dd37b561d5ce7251cbc460c1c8d0fad1bd7173a1bd3ee0c1b8fcbbb1b61b3471b2e88f71ae84c021ad7126d1a8ed1bd1a7d1fc81a65eb41198ad642196059101931313f19011df918c30b6f18780cfb1823ad1117f7ded31784a5ec176ec2ba175f864b171e1a7d
  | 7, 3 => 0x2fab20bf2f75b3682f4f3ae72f3496002f2ce4cc2f0f61bb2efc0c8a2eecde952e8bd2fe2e6d20802e44bd4a2e2e78a52df7d7e62de8c92b2dc08aaf2d993d4d2d6bd8602d57fae02d4a41062d0125432cc7021e2cc663a72c9b14692bd5c8612b6ded562b6bd6b12b6264c42ae9ebb22ae979682a9d141729aa786a29689b0729118cb7291181a3290193c528e7344628e171ee28be297128abb554289062e1283e128928370b72280700db2800a8b127e09d2e27b0a806279ce962279a93582795f4ba2746afd726e631ac26cf67d326bde4b62699e7922690bff926897c5b267858ab2634f4c4260f2fa5259602d125592b36253a3e04251ff9a024a7126b
  | 7, 4 => 0x3c58ab683c56b9103c26095c3bbfd1513b95541f3b5d85393b1ec6503b02007d3afa2f403abf5c353a5f686b3a292a3239c157c739886664396b9b1139240574390fcfdc390fc926390150a338d6b08638236be837e739e637e6f41937970a7e376dbe9a372e54cc37126a6836c2c61036b585e2360e644d35dbc0e435ab76f5357a787a3575812335223f66347febe2347ab70e345b762c3449c641343e2e1c3407c4b833b070ed33a2557d330fd5ca32b0d2f132865e7f327dfa0532226dfb320b3f6d3202a67731d5f72f31d1f65631c4d8643197719830fd7c3030c76a7a30be6335307f41a03056d5993037f1332ffdb8462fdc5f7a2fc5c9d62fc193e9
  | 7, 5 => 0x4c83a5fa4bdc2bbb4bd466e34bbd02394b9ba3ea4b4f885c4b467cb24afd9c0d4ae0b0634ab5ff314aa582d64a7565e54a6df7934a35a3c049ff5948497468f248eba98648d1af4748a08456488aaf3a484b38dc4842a79c481ce81547d0da8747c2e0ae46b854d2468e74ce4598f8e7458999a04552fee7452fd3f8450a304244f1bd3d449cab7f445e0ad8440ff57143ff3cc743d6d2d543d32c4e438d9ffd4365acc642aa23dc428bfec14249f5eb4238d4a8420439e541665d3f414c2a24413e9ec740b084f14062af314043233140383abf40251c1e3f1d89ce3dc4c6ca3dbe379c3da1925e3d96ae563d7fd1de3d0d0d823cf239d73cedc8293caadeff
  | 7, 6 => 0x5a1bef285a1bbdbb5a04736659cbb9135991bd9f593b845658b753e758a55eeb588f44ed5821f3d65810bbf357b36da4577cac46572ffa5056b52cfd56b3e7e056a319c95690d60d567d76b85679e50d56450997563cbfc755b2637e5566d9d955440f995542dcad551f462254d6a6b05442c475543f07e9543b8d5a542f61db53fe502253f4d428533d8a4952e892b352bef0ce52bede4352a1ccf65235187251c3b814513cafa551313968510ba27b510595cf50a7bdf150767cff50705f924fe4f54c4fce385c4f8217a04f1fc1924edfaee24eddeff44e4ace9b4e0ac3704e08ec434df9a1684de488b34dcababa4daf738d4dac8f334d849ff84d1e7477
  | 7, 7 => 0x6884795d6810f87c67fe6ecb679e92206789532e67690736675bbe4b6714e3fa6713386466fc8cd3668ca77765cee4de650b8bc764e9940364df1eeb64c9de656412c20e6401096263e0daa3638ebfe46345a0bd633409036252273e6236c44d62369c9161f528b461f1b53461e7721761c30af8615284dd6140747e60876a4b6039df88603392ad5fd6473d5f80e1005f58cc9f5e85bad15e7a48b85e21f32a5e0842b65de5ef405ddd22a35dd98a345d414e7f5d36fb8c5d2738d75ce896255cdf81185cbea7345c9683485c37febe5c35b7855c19f3645bac8a5f5ba8fc525b680f785b5bdba75b0f29b15af582115aabb59f5a85d80d5a82492a5a1c34f5
  | 7, 8 => 0x757ec63174ef8f1a74d6c80574c24d2f74371f617431651f7420d8ed73fcdb2e73c50db873c3aba0731e70dd72da02b872c5d43972bf3727725c1e6272226be57219f05b720bcf6a7199e6aa716ac3be71023ca7710157bd70e66c6970d4c4cb70ce1c10707fc9aa7047e444703f9d3c6fe18a426fb99b076fa1b7316ed607c66ea2cc196e9649436e144d456df8c5416de78ef06d0f56f16d06753f6cf6ca2c6ceafa406ca2f2a26c543ca86c35f3ef6c15e9156bdbbe3f6bc287d06b9d1a836b7c8a826b606f4e6b56c2126b34f9f16b04a4196af5956d6add70fe6a31dc9469f1ea1a69c0783c6971b3f8694a8ce4692745de68ca457668b221076889e073
  | 7, 9 => 0x8567524b856331c08536f97a85325e86851b1d0784bb0bb78494ef12841b593183fc51d983bdb7d783bda70983ba29e483af9fe38340ba068322bf5c82efcd1082cc105982c7909582bc655a82a48f0e82688dbc81f6aa92817ed13380c26a088096d1e380945194802b49f27fee75a57fec48a47edf79a77ebd748f7e92f75d7e36f1407dfe23147dd0fff87d4424c07cffcfc07caee35a7ca86bcf7c7c1db77c63b9ee7b5f54757b3c6fc47b35cfc17b2cdee67ada59fa7a94adbc7a7d1bd87a642e46796f10ab7964f55f79368b157914b7d478c5d11c78b96292787d85aa787a04a678431196782cf90777dab3ce7759196a774daf8576ed9d26758401bd
  | 7, 10 => 0x8ff1716e8fb3ae968faa386b8f9203018f212ce38eeeccbe8eb422b48e8e00558e7650ab8e6aeefe8e441ff08e2235c08df2c8258de4625f8dde53a18dd215928db185918da4a5348da15e9c8d5a122c8d3346fe8d2a907c8d126c0d8cd57b3f8cd53edd8cc75b0d8cb338408cb2e0eb8c6299ca8c4d99088afb01f28a87e8498a6c67b38a344baf8a21a6ab8a11c34589e6000689e4d42689b5f81089a81592898c180c8949df09893e637788e82bac88b7e00c88aedf44887a3a628850a22587f8a54687ef607b87c23f65875bae168711f58686e65bae86d4761386a76ee986a6bff686916997868b433b8647bd1d861726ec85c6cf2f85966c7e85820d04
  | 7, 11 => 0x9e83c1c69e3579fd9dea2d989de3871c9dc450069da4174a9d7261319d19d8339d1992669cfce74e9cbc98229c8253ef9c6c5b109c5871cf9bb837259b99000f9b78c7539b3ca8279b0e5f319af1e59d9a9a9c9d9a8f70539a61f4169a3a2cdd993a63059922983598f0df7498a1d40c98422d63980f254a97d5e87897b68f5e97577c6697248a2996dee70596908a20966c1a709661c83b95e3c0d695aa988195a6eb7195a253ad9560f37b94b87256939604c3933652cc93328efd9309bfda9303171f92cbdb9a927c3e889274984b926d2fb692581d0291ae24cb9181ceca9117501e910866ae90f27a0090cb445290907c539041c92b901dd4e8901c17b5
  | 7, 12 => 0xad414d38acfb07d1ac65906aac590283ac52b293ac262f19ac1afb15abdbc5feabc06816ab658904ab4f7075ab3cbb5dab22dae1aa85986baa66fef0aa10cf39a9f73a74a9873909a93de178a91b56bda8f78aeaa8e27163a8dc69f8a89574a1a88a8f0ba832cad0a7dcc229a75d8bfca7501816a7474a8ea71f529ca6f27098a6b7216ca6b3d68ea681b100a6319fd8a62b6109a6076445a5e49af2a5b70c88a53f16dda5034202a4cde5cda4921b44a450281ba4001112a3cd5518a2d7f20ba2d128c4a28cf627a1b8e86da11191f4a0ef8ea5a060c9f4a0349eca9fe62cfa9fabd1cf9f9db1289f8d98769f66ffb89f34cacf9f2837459edd66de9e9fc99c
  | 7, 13 => 0xb822591eb8160f6db80f6085b7d46b43b7a087e6b789a7bfb777c4cfb7599c14b754e947b72dd4fdb72bcdb7b7103733b6a478edb678c9cab6149251b5f12616b5a47420b574d8fab567d13fb5678a0cb55e57c8b5582c3eb53d267fb5196c22b5179399b4b13997b4a22ac5b49f0a9db47928f6b3ce7facb3c1bff3b3a760c3b398956eb37d6ce8b3467aafb33107d2b2ff64dbb2df2d80b2de4f3db2b73e45b21132e4b1a32fb5b1a2db02b14d27d4b12d927fb123c7cdb1209a82b0c2fb64b0645f7aaffadb47aff01394afe89d7eafcd29d1afbaf55fafae72acafa095e0af778b0baf473628af12edf9aee8334faee7dbfaaeb34c7dad5428b2ad4d2290
  | 7, 14 => 0xc3b495f9c3418c63c2aac395c295c503c25b691bc1d2ac37c1b77b09c1a882d3c1894602c1816788c16ce0f6c15d3254c1025677c0b8bcd5c0b3ed53c07bc497c0747a1cc05b6139c041c7fec01f28a7c018822bbff94b15bfed5b53bfec3756bfd91259bfd66a53bf9eb5febf74741ebebb03bdbeb18fb5bea80c7dbe64ddbfbe3316a8be28080dbdd7fd38bdbbc94abdb64b1ebd8c3613bd71a336bd492427bd343ab3bd26e0acbd0f724abc8c5f21bc7cbc86bc62989dbbc3745abbacd4a2bb907953bb77a7e4bb45732dbb3418a8bb0da5e8badec4f6ba3051b9ba2c554eba0ae387b99d2edcb98de3f4b9375b9fb8e23f5db89c9b0fb892b45db87e39fe
  | 7, 15 => 0xce7c4248ce6fb730ce43d518cdfef3fbcdb430fbcd846b84cd71b66ccd57d5f0cd3d5fe9cd12eb77ccebd7fdcceb452accd5d24dccab5ddbcc914b9acc478247cc446739cc057ca9cbcd89eecbc0b069cb48f4f9cb176c72cb0a567aca9d12e7ca932b89ca8bab1eca68ec72ca67c5dfca3e3972ca3701a0c992870bc9544dabc945605bc8c84686c873b82fc8673e74c8605c18c8024131c7f61b65c7dde41ec7adb006c7ac598cc79bbfaec793c55ac768761cc7383d11c5f95e5cc5d810bac5ba0898c5809079c57678aac5687563c56630fac54c0438c53d2625c5336dafc525cddfc4b81831c45af3f8c44cc87bc439c78cc412c2bac3f6374ac3ede37c
  | 7, 16 => 0xdc203b73dc1e7956db8828b0db4e918ddb3e4505db2e107ddb126aabda925f1dda222d67da208f12d9bea2ced969bdaed8d973fcd85b6b91d7f8017dd7d96f2fd74fbb92d6f36b0fd633f60ad621e117d6076318d6037abbd600ba5dd5dd21aed5c22955d5a4643dd572e472d5723b89d515bb5fd4fca1f7d4f9c91cd4d75b0cd4c81b18d4c61c2dd4c3fe82d4a27a0dd455c817d40fa247d3dd318fd3d7d611d3c8e790d3628d8ed2f76b3fd2b1456bd256b5f8d19027c3d182e795d16c9a71d168923cd0f9b3c2d0cfb8d0d0af28cfd05c294dd047da2dd02833bad0100f4bcffe75a4cff89383cfb41cb4cf64d7cccf57979ecf1727f4cf1008b0cefcf6b9
  | 7, 17 => 0xe8eb90d0e8e85597e8e23e30e8d9930de8d49d57e8b96856e888e5d8e87cd540e878840de804970ae7f9ecdfe7d186bee76fbce9e75ca57ce735b29ae70272e5e6d0fdd1e6d02b6de669059de64d13a5e603d098e5e99108e5ba54d6e56d3d5be51bd518e4d7559fe441dd62e3d48edae37f76d6e3375186e2ea49c8e2e25028e2646d41e2326e0de2225662e1db0a1ce1d7d1d1e1a96f2de13de105e13c4d92e13c0a65e11eb030e0dd078ce099d8cee08672f7e059d6cae0183b01dff0c459dfcc4edcdfc62042dfc13122dfb0ad65dfa6d682de8292f4de745541de6f68a2de635fcdde27176cdd8dea65dd5f9754dd596074dd42a0f7dd2554b7dc536908
  | 7, 18 => 0xf54faaddf5066fb1f4e91f6ef4d1d519f4d1d0f1f4a8c1edf47418e3f4737d4cf473714bf4216b0bf4182a96f3cf99bdf3c522d2f3c09ea2f3b7e2a4f3977d39f2ef5589f2a68522f295e96df27cd53cf23ccafbf1ff60e9f1ee5b8bf1e5d68df1e57f38f1814993f1707b7cf1558e16f14c2303f0af8180f0a4b23ff0934123f07fc531f0343b8cf01d0f1befa40863ef62260bef55f99cef189e53ef102628eefdf988eecbb1d5ee545ea6ee0f2c2aee08eb95edb5ee6ded027a25ecfb6a2aecf4ddb2ecc82698eca061deec622596ec1a5c24ec18f9fbebda0d36ead7139aea86bbddea4dbb54e9fc7404e9f35729e9d6bf0ce9c8c069e99d712be989b9d4
  | 7, 19 => 0xffefecafffed5e5cffdf9f6affd8ed7aff8e5b83ff6babe3ff54216afefc7330fef5b678feb05e48feae41b9fe2ccde8fd576461fd0886c5fc72c2dbfc10bd4efbdf11d5fbb3eaeffb97cd91fb7b65c8fb7822e1fb29b7f8fb1d43cffa8ce26ffa77f12afa479e7dfa009b7ef9ff19d6f9c1622cf928661ef8c63bfdf8b350f3f8652d4af8534844f7aedcd5f7a652a3f79fce03f7610cd8f71cb87af68ac326f68800fcf6819ca5f6787feaf665e6a9f6122c9ef5ffd47cf5c2e3c4f55246ce
  | 8, 0 => 0x143b447a13a62290137c4e38136e7e03133beb4813172ba712dcf8021207000811a74fbc107bd7e21046f5440ff72b020fc3b1df0f8b0a810f597a970f3808bd0f1efb710f0eb80d0f011b9a0e5a47ce0e5087eb0e1ba54d0dd52f760ce9471e0cd5cba30c8c6ab90c773f860c5d09e50c3965cf0a7b81a90a2c156509d68ccf0958a75708ff991c08f35af208acfdab0816e3da07db97c807c4f17b07783f8506f8520306eb5efe069910f8068a0226068504fc0681adb40636a78e0611f02b060e483705dedabf053879fc048b09aa04782a16040b579703b7b6530383e8be02aad2c5025d084f0225911702211b0c0151f42a0149a9e500e34df100274461
  | 8, 1 => 0x32b0d2f13281b02f327bf0533242a89b313616a92f2a78582ee480802eada9342e4d59812dbc729b2d8692982c1b908a2ae1f8ba2aa02e0c2a709c1529c1469029ad3a9429488055292cd5a028c7ba93286ba29d281f54352795f4ba26e82b01254a64ef24ebbc0224582c842386ef392356b2fa22a83ace22081eaf212b6303210bef7d20d53b2f207f55311fdcceb81f521a9e1ee09f861e6c691a1da0ad9c1d12c60c1ceb37d71cca14431c4f9d401c0acd051b23c1681aea0a4d1ab270b81a69146e1a19358c19cec221196f8b1319532120194af0fa190c0876188bc8eb1884162217beeb9216bebe4f166078f4165c071915ecdf7b15d1728715837862
  | 8, 2 => 0x460f732745c4a49d458bae09455186bb454ab35b451c491b4518904744fac76444bce07c44474d23443d19be43baff444340ea8c4319324343007ac442a9660541f729fd416b83fa41082a1641063c8740bb7374404f1c0b3ff68f7c3f96d4a93ef803273ed6458a3ebff62d3eaffdf93e95daab3d79f0be3d6e44253d5b38783d421e443cd658e83cc69ad73caadeff3c5a87423b256fed3acd677c3ac0c3fa3a9b4ae03a5d6d8d39b5888339a40a08393070e1392c4c5d38fa1ff638e1339038b59803386f3fd63828b64038066d9637933a55375cae6736703f8936703943360eea82360b263135fd664935d682b235758c3a3415ef49330fd5ca32ebe777
  | 8, 3 => 0x632cf89862df2e22628e8b8f6256236e61cbcfb861aab76f611f4c95610b409960e2837260b4fdac5fe8db155faa0f485f41db0e5f0070025efb95e65e76f40d5e0bf0d65d9313835d5a6afc5d17af7e5d16d8ca5ce185ba5c240b335c09abb45c0969285be0a0df5b104e755aec5f875abc8ed05a5db14f5a07587a586cdc5d57a5d1315679e50d55ca6f1f55c416e9554b8737547a381d53a138d55398c6f25320374052f4ce4052c743405288adbf520cb6185146eedb50a4bc874fd860234f47666b4f23b3f54ddd2f934db846f84c976bcf4c197ce34beff0934b8cf7014b68370a4982a83a490f85aa488161e448729a874824f9f1465611ed462e36a1
  | 8, 4 => 0x77f911f877e7dc9d77d5462577808246777bd8b3770394487610422375ae762f7583527675799391755088bc75091c447433b9e773fcdb2e73d8428572ddcc4d724be98d7238ba20723112c271d18b3770c409cc701cc08b700d6a296ff842d26fed42076fe334a96fc605806f18262b6deb298d6ddf9bf86dd143dd6dbc6b376d9071996ce1db266caaddd26bdfc9916ba5f3e66ba28d866b6945db6ab65cf36aad1ab56a49ed7c69dfb634696c7d4d687be4eb6820446d67fd978d679d2e7c670c27f96684927765a07173658d4dec6589e6d0653f837665386bc5650d018564e74fd2649c97a1642c250c63e0daa3638ebfe4637cf86f6379968f63794d07
  | 8, 5 => 0x9501a085946db52f93676f2d920cf37f90bdf752904481bd90063eec8fac9e2b8f36318c8f07ff298e6174548e2a5d028d6196138c564a1f8bd5dd3d8bbd1c568af699a08abc432d8a31c075896abc1d891d8b7388895147873abcfc86ca8c49866762fa863e8dca85096e75848e7339847d64f584515c62843c130382d244e0825ef9ea8245fc6c81c436db811449ba808328c38080963d8040ebe58033a9f3800163fe7fd0a08c7f4caa8d7f3218677ee8f9c37e66cd0b7e5546467e439ce07e22d36f7e1a41d17df89e587dbe67387cd1c3137b560a617b4f81ea7b42f7367b0689127b0410d47ae5581c7a73dcc57a00961c79dacc40796de2c7781bbe88
  | 8, 6 => 0xaec60e88ae13f666adeac070ade48d5aade478c5adb40031ad2b887fac590283ac36fad4ac0707d9ac03c689abb93d63ab658904aae6729ea9dcb0daa9a9ef92a9873909a8a06769a89c5e09a854886da8249728a7d86a90a7d6ccb2a7b6a8d1a7451c10a729c84aa6c36e48a6762c30a58c2264a4c972f6a4bc5e18a493f4f9a408e3d7a390573ea34944c9a2dc573ea2b5914ca23a47c4a1f93924a1d9244aa1b8c0b1a1227608a0580e3a9fdffdca9f665d639f586b5d9eb0b8559e6b37349e57715f9e2ebeaa9d7dd3be9d5b548d9d4346a79c35912b9af4a6149a1f044199b0d3c2980b9786973e1753971576b396d0746a9676bde99631d63d95cf9faa
  | 8, 7 => 0xccaea0ebcb644391cb4cccc0caff024acad798a1cacc134fcaa8a944ca61dc07c9eba3e0c9c2ec3ac8df9adec8d4d1d4c88e04d1c666052ec65c11b6c5abd77cc5abd254c57106b6c50159e2c401c7bcc3fbbc62c3edbbc0c3951c46c33e8f23c31a71ffc319c056c28895cfc2838668c2797b39c24a4dcbc1c961a3c1a17268c18d666cc01f313fbf45b7d7bf258e37bf203be4bf043721be9151c1be28080dbd343ab3bd29a123bcfa3e40bceb6dddbcd86f7ebc493651baf6b536ba7e2584ba304ae5b94a71c2b8d96746b8acea46b893fc46b7f3667ab6e81122b64c94f2b3f98d29b2eae545b2b08fa7b29d1a79b1c03c6db1209a82b0ba412eafe6373a
  | 8, 8 => 0xe4fa4eb6e4f1973be45009ede2b31bb3e2a438f4e1daa23be15a8946e052c65fdfb9ecf3df752a01df3590d5df333469df14aed6ded08536de745541dcdb46dbdccf8335dcae7700dc73032bdb9cc1d4da67937eda3bba91d9ce1a0cd98aad38d980a4dad965f631d92f797bd909a4cbd8a178c2d8a058a1d886ad6cd85ec19bd76b586dd744e4e4d70629ebd6d9413cd5a17579d58cc4afd4faffb6d4a43cbbd46d5c29d382f9b6d33ae6d7d303e22ad2ffd68cd2ef6187d2ef3c3dd2093797d20732cdd20329e7d1c2410ad157a9bfd12c9509d0a58c92d0a04b2cd037d80cd0198869cfa4cb5dcf2bfc21cd2c68a3cd221a8ccd087d4bccf611f9ccc2315b
  | 8, 9 => 0xff27f417ff26a433fe4a5a22fe2ccde8fe120a71fdcbb131fc5f5fe7fc481500fbb7c077fba4bd59fb8c9ad2fb7f6cb6fb7dff07fb692170fb443382fab63cc8f88aecd1f7e6f7f4f7e43a7df7cc7253f6d70d67f6b1a46cf649ea54f6288c93f5b7f4c5f589f083f4ea3e47f4d53b27f4abbd70f3f7ad9df3e99500f3b5d1abf3481209f2d80fa1f2d2750bf2721ab8f110d2ecf0cb414aef56e089ef463ff4edd61869edc22ff3ed560f72ec87022dec4d3744eb9a0147eb96dffceb2abf7be9ece1f0e9c11186e955a311e7ab06f8e7a23e5ee79942e3e7919837e646e807e642a797e60659a2e5ca1755e5b9d19ce5b3348ae59bb07ae5427eca
  | 9, 0 => 0xfbb07c3ff1b3c92fc9544dabb2f317faac905a35a71f529ca4f402a5a31aba409222e77085e9baae7b9511f56992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe82eaf1240227957f715d5932113753dcd11f2fca40ebf39420c51f0e9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2810463109400810d935014400431c836500400850dd100c4400820d935014400850dd200c8400611d442508400480dd200c8400
  | 6, 0 => 0x1e650c1300001c4604163000011d620c1300000d93501430000114631153000011c610c1300001c84551430000012610c1300001c84551430000016620c13000000046015202001c43648030000114621153000000036015202001c4364143000004036055300001c43050d30000000314c82020004036055300001d4304153000011c25494300001c4604c4300001d44248430000094460953000009c15440300001d442484300001c4620c1300000d4620d530000104620c13000011c354d43000000036015202000d4460d5300
  | 6, 1 => 0x11c364143000009c16412300001d5610c130000184028c130000184464c1300000dd200c8300001c4620c1300001c4460c1300001cc424843000000e620c1300001c436480300000004601520200000650c5202001d9350143000009c164d43000011c6050c3000009c164d43000009446095300001d442508300001c836500300001c436500300001d4424843000011c1640a300001d442508300001cc42484300000c4650c530000104620c130000194610c1300000d4460d5300000d4460d53000001e610c130000184460c1300
  | 6, 2 => 0x10c6210d300001c43641430000184654c13000009c164d430000000650c5202001c4304163000004036055300001d44250830000000320c52020010c6510d300001cc42508300001c4604c43000010c6510d300000dc2549430000095620c1300001c836440300001c4620c130000000460152020001e610c1300000d5620c130000016620c130000101620c1300001c83641430000000460c52020010c3511430000084620c130000000000c010200184424c13000000e610c13000009c16412300001146211530000006620c1300
  | 6, 3 => 0x9c16412300001d44248430000000460c5202001c83644030000104620c1300001c460416300000d4620d5300000d4460d53000004046055300001c46050c300001c836414300001c460416300001cc45514300001d44248430000084620c13000000000000000001d4424843000009c16412300000c8650c9300001c4354d43000011c610c1300000d81505530000184028c130000105620c1300001c43051430000000460c52020000e620c130000016620c13000011c3050d3000011d610c1300001046310930000012620c1300
  | 6, 4 => 0x1c830415300001d44250830000108651093000000a650c130000114650c1300000dd100c430000118028c130000119460c13000010c6510d300001c84551430000006650c130000115620c130000184620c130000118018c13000010c6210d3000001e620c1300001c4620c130000188154c1300000003501420000194654c1300001c43648030000012620c13000010c6510d30000000650c52020004046055300001cc4551430000184058c130000000460152020009c164123000001e460c130000094460953000010c6510d300
  | 6, 5 => 0x9c1544030000184620c130000000460c5202000002601520200184028c13000001e620c1300001c4620c13000000e620c13000004046055300001c4604c83000011c30416300000dd200c8300000404605530000094350c830000184038c130000040260553000009c164d43000009c16412300001d442508300001c84551430000000000c81020000e620c1300001d44250430000054360553000000046015202001c4604163000001e610c1300000c8460c930000000360152020019d200c8300001c46050c300000004010c200
  | 6, 6 => 0x36015202001c4604c830000105610c130000012620c1300000002601520200000320c520200184038c13000011c164d4300001c4304163000004046055300001c4304123000010c6510d3000010d620c1300001c836440300000000000000100104650c1300000003208420000104460c13000019d200c8300001c83641430000184254c1300000003601520200184354c1300000dd100c430000084620c1300001d5620c1300001c1610c130000000320c520200101610c13000011c305143000009c16412300000004110c200
  | 6, 7 => 0xdc1544030000118038c13000009446095300000002601520200119620c130000184154c13000004046055300001d43650030000006620c13000011c1640a30000012610c13000009c16412300000dd200c83000011c36480300001cc4248430000000650c5202001cc42484300000dd4010c300001c460416300000d5650c13000011c25494300001c46050c3000009c1544030000194620c1300001c83650030000118620c1300001c4365003000009c1544030000000410d4200000d4460d530000184425083000011c36440300
  | 6, 8 => 0x1cc4250830000000320c5202001cc4248430000195620c130000016620c1300001c43641430000000320802000019d200c830000184038c130000000314c820200101460c13000004036055300001c836500300001d436480300001c436500300000dc25494300000dd100c43000000036015202001c4604c430000084650c130000084460c130000015610c130000184620c1300001c4620c13000001e620c1300000000000000100000650c5202001c4620c130000188424c13000000e620c13000000e650c130000184454c1300
  | 6, 9 => 0x1c460416300001c4604c8300001cc4551430000114620c130000012650c1300001cc45514300000d4610d530000184038c130000006620c13000011c610c1300001d436440300000dd200c83000011463115300
  | 7, 0 => 0x121000000036095200000000000000000000000c51020000004802200000000000e10200000038c120000000610c920000000064062000000000000000000000000000200000631092000000000000002000000000a102000000000e102000006210d2000000006904200000000000000200000154162000000042484200000006010420000000620c120000000610c12000000025494200000000000000200000460c1200000000000000200000000021020000000000000000000640a2000000000884200000000600e200
  | 7, 1 => 0x2102000000090d2000000000000002000000390020000000018c12000000003884200000001001220000000000000020000000000002000002508420000000000c01020000000000002000002001620000000610c1200000006050c2000000003900200000000000a1020000000100102000000180e200000000000000200000604c820000000038842000000000080102000000001210200000000000000000000012102000000000000000000000c8102000000581420000000610c120000000454162000000060115200
  | 7, 2 => 0x2000000080e20000000620c1200000000000a102000000000e102000000390120000000018142000000062115200000000000a10200000455142000000046484200000000000e100000000641220000000028c120000000424842000000061101200000000000e10200000350c8200000004111420000000620c120000000620c1200000000384020000000304842000000036500200000000000000000000611012000000005815200000000280e2000000000002102000006008420000000620c12000000010016200
  | 7, 3 => 0x460552000000002884200000002011420000000154402000000004802200000001550420000000354c12000000026055200000002540e2000000003816200000002601520200000068842000000002814200000000001610200000000000020000045014200000003050120000000038d520000000611152000000000002102000002000620000000000000020000060416200000000688420000000038402000000040084200000001544020000000101052000000041012200000000000000200000411142000000000000000
  | 7, 4 => 0x190d2000000000000002000000000000200000254842000000020104200000000000000200000000000020000021484200000003548420000000620c52000000010084200000004101420000000068c120000000000c11000000016412200000000390020000000455042000000000016102000004048420000000455142000000036500200000000000000000000324c820000000650c9200000000000000200000254c12000000010084200000002000a2000000060084200000004551420000000460c1200
  | 7, 5 => 0x2000003041220000000610952000000000000000000000381620000000000000020000040084200000000290d2000000026055200000004110520000000604c420000000354d42000000061095200000000381220000000610c1200000000000000200000000000020000026002200000000000000200000018c12000000000080102000000640a2000000041015200000002605520000000000000020000000000000000000000000200000354d420000000000c510200000410402000000000000002000000480e200
  | 7, 6 => 0x3905200000001640a2000000004900200000000480620000000000c51020000004884200000003641420000000039042000000000000002000000000000200000038c120000000620c120000000000c510200000000801020000000100102000000008010200000000000020000000000000000001640a2000000000000002000000000210200000000000000000000016102000000000000000000425082000000030416200000000000000200000610d520000000028c120000000000801020000060416200000006110d200
  | 7, 7 => 0x200000650c120000000620d52000000060416200000000000210200000425042000000065109200000000000000200000000000020000003884200000000000000000000620c12000000000002102000000484020000000460c120000000460d520000000001001020000000100102000002001620000000000801020000000080102000000480a2000000005884200000001641220000000460d52000000030505200000000001610200000058142000000004884200000000000a10200000164122000000000000000
  | 7, 8 => 0x650c120000000000000000000046055200000000000e102000000489520000000411142000000026006200000000000000200000018022000000061109200000004250820000000000000020000000016100000006110120000000048d52000000065484200000000000a102000000000000200000154402000000021105200000000484020000000650c520200000610c12000000030484200000000480a2000000065109200000004041220000000360552000000043500200000006008420000000200c820000000620c1200
  | 7, 9 => 0x4240220000000000c810200000651092000000045514200000003650020000000038022000000030416200000006110820000000610c120000000000000000000000100102000000001210000000000000020000004900200000000010010200000000c510200000410c120000000000c8102000000590d200000006110820000000001001020000036440200000000080a2000000006884200000000600e2000000035114200000000000000200000631152000000003904200000004544020000000611092000000000000000
  | 7, 10 => 0x354d42000000000000002000000480e200000000384020000000000801020000026002200000000600e200000000640a20000000460c92000000046002200000000481620000000200c82000000000000002000000000000000000000c8102000000000000200000000000000000000000000000000001610200000000c01020000000100102000002010420000000620c12000000041014200000004600e200000000001210200000068c12000000000000002000000000000200000620c120000000460c52020000000000002
  | 7, 11 => 0x4540e200000004110d2000000000000000000000001210000000610c12000000000002102000001640a20000000620c12000000036414200000004600620000000154c12000000032084200000000180a20000000620c1200000000640620000000000000020000000016102000000001610200000620c12000000046006200000001540e200000000180a20000000064062000000000016102000004141220000000048c120000000610952000000046095200000000000e1000000026055200000000000000000000000d4100
  | 7, 12 => 0x6211520000000000000020000000100102000000381520000000000c0102000004240a20000000164d42000000003840200000000380a20000000610c120000000000c5102000001548420000000460d5200000003648020000000164d420000000000c8102000002000e20000000460d5200000000641220000000250d4200000004240620000000454c120000000610c1200000001641220000000610c120000000410c120000000038062000000000000002000006050c200000000081620000000038142000000004884200
  | 7, 13 => 0x80a20000000460c120000000460552000000000000000000000000e102000000091420000000018142000000020084200000000000000000000028142000000061109200000000000e1020000000002102000000190020000000460952000000061115200000002000620000000604162000000000012100000000000000200000210142000000001802200000001544020000000410122000000045484200000003041520000000000c010200000620c120000000018142000000000000002000000640a2000000000100102
  | 7, 14 => 0x200d520000000018162000000025414200000004250020000000000000020000003900200000002000e2000000025494200000000181620000000164122000000036055200000003541420000000360152020000061108200000000000000200000000c510200000038c12000000000000000000000281420000000000c810200000000000020000002814200000000010010200000210152000000000000000000000000a10200000029002000000010084200000000010010200000000c0102000002000a2000000036440200
  | 7, 15 => 0x42416200000000641220000000000000020000000000000000000381620000000000c0102000001010d20000000610d5200000000000a102000000485520000000620c1200000000000000200000610c120000000610d52000000046002200000000010010200000028162000000015055200000000000000000000000000020000003884200000000000210200000000801020000036095200000002009520000000000000020000065504200000000281620000000610c120000000620c120000000000801020000000904200
  | 7, 16 => 0x620d52000000020012200000006108120000000610c120000000058142000000000000002000002000a20000000000000020000046006200000000180a200000000000e102000000481420000000000000000000000000000000000191420000000100c42000000065002200000000000e1020000000100102000004541220000000038c120000000310c520000000360552000000000080102000004311420000000620c120000000000c01020000006114200000002000620000000310c520000000360552000000000000002
  | 7, 17 => 0x20105200000000640a20000000164d42000000002904200000004350c200000000000000000000000801020000000012100000003048420000000064d42000000041414200000006008420000000620c120000000620c12000000005814200000000000e102000002000e200000004350c2000000004815200000000388420000000000c510200000150552000000004840200000000590020000000620d520000000610c1200000002001620000000610812000000000816200000000381420000000029142000000015055200
  | 7, 18 => 0x12102000000390d200000000290020000000160022000000060416200000001640a20000000000c51020000040114200000004250420000000000000020000000000000000000000a10200000200842000000006884200000001640a200000000390420000000350142000000001900200000000480e20000000000c810000000604162000000000000000000006500220000000210142000000000012102000000641220000000000c81020000041114200000000000210200000029042000000061101200
  | 7, 19 => 0x591420000000654062000000041014200000000000e10200000460952000000032084200000006010520000000600552000000000100102000006009520000000000c81020000036440200000004110020000000000c01020000020104200000004609520000000200162000000000002102000000090420000000064122000000001816200000000000000000000000000000000041014200000000001610000000068c1200000003050d20000000038c12000000000100102000000000000000000455142000000036500200
  | 7, 20 => 0x200000000161000000060104200000000001210200000064d4200000003511420000000048c12000000000000002000006109520000000610d5200000000000000200000018022000000000000000000003048420000000001001020000026055200000000010010200000354d420000000620c1200000000480e20000000411142000000032084200000002600220000000610c1200000000000a1020000043484200000000640a200000000281620000000000c510200000000c510200000000021020000000000002
  | 7, 21 => 0xa10200000001001020000000000002000000000000000000600d520000000604c820000000610c1200000000184020000000455142000000004814200000001640a20000000200c820000000000801020000061109200000003641420000000100c4200000006500220000000000c0102000000000e102000000008010200000620c120000000310c52000000036055200000000000000200000610c1200000000080a20000000410162000000036480200000000000210200000000c510200000000000020000041016200
  | 7, 22 => 0x650c1200000000640a20000000424402000000045414200000004350c20000000000801020000003840200000006510d200000002010420000000460c12000000000080102000002005520000000000c810200000150552000000006406200000000590020000000620d520000000460d5200000000080e20000000610812000000002840200000001541420000000100c4200000004110520000000000121020000016412200000000001610200000200122000000000000000000000000a10200000000151020000004884200
  | 7, 23 => 0x690420000000610c9200000006010420000000250c820000000610c1200000002549420000000631092000000036440200000000080a200000006210d200000004350c200000000490d2000000000016102000000690420000000250c820000000610c1200000002549420000000008842000000061109200000000600e20000000000121020000000000002000000641220000000000000020000001802200000000290420000000201152000000000000002000004111420000000610c1200000006510d20000000000c0102
  | 7, 24 => 0x280e20000000000c810200000604c42000000000002102000002508420000000000161020000041100200000000001610200000314c8202000000180e2000000025402200000000381420000000620c120000000250842000000000100102000000180e200000003540220000000008162000000036095200000000080e200000000000000200000610c9200000006110820000000000c5102000000640620000000631092000000036095200000004010c2000000016002200000006210d200000001640a20000000048c1200
  | 7, 25 => 0x1510200000000c510200000620c1200000000000e1000000000012102000004640a20000000064d4200000000190020000000000000000000000000002000000641220000000028c1200000004248420000000464c12000000000000002000000000a10200000620c1200000000600e200000006010d20000000320842000000042484200000000280e20000000610c1200000000008010200000000151020000010016200000004600220000000018c1200000004609520000000610c12000000000000000000002000e200
  | 7, 26 => 0x180220000000610c12000000000002102000000190120000000620c1200000000081620000000000121020000003814200000000000a10200000324c820000000028842000000000000002000000081220000000604c82000000000000002000000184020000000610c1200000000000000200000000c010200000460062000000000000000000000290020000000424c1200000000180a2000000002884200000000010010200000000000020000041016200000003648020000000038c1200000004240e2000000000000000
  | 7, 27 => 0x20000000905200000000000000000000164d420000000000000020000021484200000000480a20000000000000020000025406200000000640e2000000003814200000000290120000000620c5200000000000e1020000042484200000000000e1020000003900200000001641220000000009042000000006406200000002148420000000018d520000000000000000000003884200000002000e200000000080e2000000002840200000000184020000000620c520000000324c820000000101142000000000000002
  | 7, 28 => 0x65412200000000000000200000200842000000041105200000000000000200000604c42000000000884200000006110d2000000000000002000000600e2000000000000002000001640e200000000381620000000019002000000060416200000000000000200000411052000000021014200000004110c200000002540a200000004104020000000000c010200000000c51020000046055200000006510d20000000000000020000000000002000003540a2000000000100102000000001210200000411142000000002840200
  | 7, 29 => 0x1812200000000001610000000654c120000000610c9200000000000000000000631092000000026002200000000000e102000000480620000000000000020000000000000000006210d2000000030416200000000690420000000000c0102000000000210200000410d4200000006510d2000000002900200000006010420000000250c820000000610c120000000604162000000021014200000002549420000000000161020000000000002000006110d2000000000000000000000008010200000038162000000040084200
  | 7, 30 => 0x2816200000006311520000000650c120000000610c12000000025084200000000000000200000255002000000043414200000006210d2000000000100102000002000e20000000028122000000005884200000000180e20000000355002000000060416200000000090420000000059002000000000016102000000480a20000000018162000000000100102000000588420000000610c120000000000151020000000080102000000000a10200000000000000000001900200000000000000200000000000020000036095200
  | 7, 31 => 0x29052000000042508200000001001620000000460c12000000000000002000000641220000000028c12000000042484200000000281620000000001001020000026006200000000001610200000404162000000061101200000003051420000000610d52000000042508200000004241220000000001001020000000000002000006510d200000000280e200000000480e200000000190520000000200c8200000000000000000000000801020000005840200000002010d200000000391420000000018c12000000000000000
  | 7, 32 => 0x65109200000002640e200000000000000200000000121020000004900200000000000000200000410c12000000002884200000002001220000000048022000000021114200000000010010200000620c12000000063115200000000390420000000610c12000000004814200000002541620000000100c42000000065002200000002008420000000650c120000000310c520000000360552000000000000002000000000000000000650c120000000631152000000003904200000002600620000000000000000000035416200
  | 7, 33 => 0x29042000000000000002000004540220000000000000020000041500200000000481620000000000000020000000000000000000640a20000000000161020000021484200000004350c20000000620c52000000041100200000000000000200000039002000000000855200000006510920000000150552000000000000002000000590020000000324c820000000620d52000000004814200000000000e1020000016002200000006500e2000000061081200000006540a200000006010920000000000000020000000000002
  | 7, 34 => 0xc010200000160022000000060416200000001640a2000000035504200000006110d20000000354d42000000000000002000000000e10200000410402000000003816200000004008420000000364142000000000012102000004101620000000411052000000000000002000000010010200000604c42000000041101200000000008010200000000801020000000000002000000000000000000000000020000000080102000006441620000000064122000000005812200000004104020000000650c520000000620c1200
  | 7, 35 => 0x6540e2000000004914200000004110020000000324c8200000000000000000000611152000000000000002000006050c20000000260552000000000000002000006110d20000000460552000000000000000000000080e200000004601520200000000c810200000650c1200000000000000200000610c12000000020012200000006211520000000048062000000000000000000000000000200000460c1200000006109520000000414162000000025504200000001544020000000058c120000000064062000000000000000
  | 7, 36 => 0x154402000000041012200000000088420000000620c120000000620c1200000006111520000000064d4200000000181420000000000000000000062115200000000001510200000454062000000041012200000001540a2000000003840200000000010010200000620c120000000200c82000000062115200000000010c10000000460d5200000003208420000000610c1200000000000e102000000000e1020000046095200000000008010200000000161000000001855200000000480a2000000005884200000000080e200
  | 7, 37 => 0x2000a200000004311420000000460c1200000004605520000000000c5102000000000000200000018152000000000012102000000000000200000604c820000000000c8102000000000000200000631152000000001840200000000390420000000000801020000002814200000004605520000000620c120000000650c120000000000c0102000000600e200000004540a200000004101620000000364802000000061115200000002000620000000000000000000026006200000000000a1020000042508200000006050c200
  | 7, 38 => 0xc810200000000000000000000000002000000000000000000464062000000035084200000000000210200000000c510200000155002000000006406200000004640e200000000000000000000201092000000065109200000002000e200000001641220000000064062000000002815200000000080e200000006310920000000028402000000042414200000004110520000000049002000000016412200000000000000000000000c8102000000381420000000410c120000000068c12000000010084200000000000a102
  | 7, 39 => 0x280e2000000000012102000000001610200000610c1200000000481620000000000000020000025440200000000000a10200000000000020000045500200000004600220000000000000000000035440200000006510d20000000460c5200000000180e200
  | 8, 0 => 0x8010000000000141000000000000002000000010510000000000c510200000000000000000000000002000000010010000000000141000000000080100000000000e102000000000a10200000000021000000000105100000000010c100000000000000200000000000020000000000000000000000000200000000141000000000084100000000010c100000000000000000000001141000000000002102000000000000200000000000020000000104100000000004110000000000401000000000000002000000000a100
  | 8, 1 => 0x1210000000000151000000000000002000000001510000000000841000000000081100000000000000200000001001020000000054100000000001610000000000061000000000115100000000000000200000000c4100000000008010200000000000020000000000002000000000e10200000000c11000000000104100000000001610000000000061000000000000002000000010010000000000c110000000000801000000000016102000000008510000000000d5100000000000e10000000000141000000000000000
  | 8, 2 => 0xc51000000000016100000000008410000000000d4100000000010010200000000c5100000000000000200000000401000000000080100000000000a100000000000000200000000161020000000000000000000000000000000000000020000000014100000000001210000000000c1100000000000e100000000008010000000000c8100000000000a1000000000006100000000009510000000000c1100000000000e100000000000000200000000951000000000000000000000001610000000000151000000000000002
  | 8, 3 => 0x1610000000000801020000000006100000000008410000000000c11000000000100102000000000210000000000141000000000000002000000000210000000000000020000000000002000000010510000000000401000000000012102000000000e1020000000100100000000008010000000000121000000000104100000000010c10000000000000020000000000002000000001410000000000121020000000000002000000010d10000000000411000000000104100000000000000000000000d41000000000104100
  | 8, 4 => 0xa1000000000084100000000010410000000000000020000000000002000000001210000000000c8100000000009510000000001041000000000000000000000000000200000000c1100000000000210000000001081000000000012100000000000210000000000161000000000000002000000000e100000000001510000000000551000000000000002000000001210000000000c110000000000000020000000016100000000000e10000000000c41000000000000002000000000e10000000000000020000000000002
  | 8, 5 => 0x15100000000001410000000001041000000000000000000000000a1000000000114100000000000000200000000000000000000000002000000004010000000000d4100000000000000200000000c51000000000000002000000000000000000000c110000000000801000000000006100000000000000200000000000020000000109100000000000e1000000000000000000000001410000000000000020000000040100000000010410000000000c81020000000000000000000000000200000001011000000000000000
  | 8, 6 => 0xc11000000000000002000000000000200000000c8100000000000e100000000000a102000000000000200000000c8100000000000e1000000000115100000000001210000000000c41000000000100100000000000e10200000001041000000000115100000000000a1000000000002100000000000000200000000d5100000000000e1000000000041100000000000210000000000d5100000000000610000000000021000000000084100000000010810000000000121020000000080100000000010810000000000c8100
  | 8, 7 => 0x210200000000000020000000000002000000000a10000000000141000000000006100000000000e102000000004010000000000000020000000000002000000000a100000000000210000000000c5102000000001210000000001041000000000006100000000008410000000000000020000000012100000000011410000000000c110000000000c5102000000010010000000000061000000000100100000000008410000000000161000000000114100000000000e100000000000e10000000000801020000000002100
  | 8, 8 => 0x2000000000a1000000000100100000000000210000000000c9100000000000e100000000010c100000000010810000000000c510000000000000020000000080102000000000a1020000000000002000000000000200000000000000000000000000000000000a102000000004110000000000000000000000002102000000000a10000000000000020000000055100000000001610000000000401000000000015102000000008010000000000000000000000000002000000008410000000000000020000000000000
  | 8, 9 => 0xc810000000001041000000000109100000000000e10000000000841000000000101100000000000a1000000000016100000000000000200000000061000000000084100000000009410000000000c11000000000012100000000010010000000000941000000000100100000000005510000000000061000000000012100000000000000200000000000020000000055100000000001210200000000d51000000000000000000000008410000000001001000000000104100000000010510000000000c91000000000000002
  | 8, 10 => 0x54100000000000a100000000008010200000001011000000000080100000000000a10000000000841000000000054100000000000000200000000121020000000114100000000001610200000001011000000000006100000000000a1000000000055100000000001410000000000000020000000000002000000009510000000000161020000000084100000000001610000000000000020000000000002000000001510000000000000000000000000000000000010910000000000c110000000000121000000000016100
  | 8, 11 => 0x20000000055100000000004010000000001001020000000002102000000001610000000000c91000000000100102000000000e1000000000100100000000000000200000001041000000000000002000000000000200000000161000000000000002000000010410000000000021000000000016100000000004010000000000c1100000000010410000000000d41000000000000002000000008510000000000c5100000000000000000000000021000000000000002000000000000200000000851000000000100100
  | 8, 12 => 0x401000000000006100000000010110000000000c9100000000000a10000000000c1100000000010410000000000c51020000000080100000000000a1000000000012100000000000e1000000000000000000000001410000000001041000000000000000000000000000000000000000020000000012100000000000e10000000000061000000000109100000000000a100000000000000000000000841000000000016100000000009410000000000061000000000000002000000000000200000000121000000000000002
  | 8, 13 => 0x2000000000000000000000941000000000081100000000010010000000001081000000000000002000000000e10000000000c11000000000006100000000000a102000000008110000000000000020000000104100000000000e10000000000401000000000000002000000008410000000000851000000000016102000000000210200000000000020000000000002000000010010000000000121000000000080100000000000210000000000401000000000000002000000001410000000000000000000000054100
  | 8, 14 => 0x14100000000000e10000000000c1100000000010d10000000000000020000000000000000000001210000000000000020000000000002000000000a100000000010d100000000000e10000000000c1100000000000000000000000c8100000000000e1000000000040100000000000610000000000000000000000000002000000001410000000000d510000000000161000000000000002000000004010000000000d510000000000c41000000000084100000000000000200000000000020000000016100000000000a100
  | 8, 15 => 0x80100000000000210200000000000020000000000002000000000000200000000951000000000080102000000010010000000001041000000000084100000000000000200000000121000000000040100000000000000200000000841000000000016100000000000000200000000c5102000000000e1020000000000002000000008010000000001041000000000084100000000000210000000000000020000000000000000000000000200000000c110000000001141000000000016102000000000e102
  | 8, 16 => 0x55100000000010510000000000000020000000002100000000000610000000000000020000000000002000000010010200000001041000000000016100000000000000200000000c910000000000c11000000000000002000000001610000000001091000000000000002000000011410000000000c110000000000161000000000000000000000000e1000000000000000000000010010000000000811000000000000000000000000a10200000000000020000000000002000000000610000000000000020000000080102
  | 8, 17 => 0x11510000000000161020000000002100000000001210200000000000020000000006100000000010d100000000001210200000000c0102000000000000200000000c11000000000109100000000004010000000000121000000000000002000000000e10000000000000020000000084100000000010510000000000121000000000012100000000009410000000000000020000000000002000000000a1000000000084100000000001210000000000951000000000000002000000000a10000000001041000000000000000
  | 8, 18 => 0x20000000006100000000010d1000000000002102000000000000200000000000020000000000000000000001210000000000161000000000000002000000011510000000000c410000000000c510200000000801000000000085100000000011510000000000c4100000000001410000000000021000000000081100000000010d10000000000d41000000000000002000000005410000000001011000000000100100000000010c1000000000104100000000000a100000000000a10000000000841000000000040100
  | 8, 19 => 0x411000000000084100000000000000000000000c1100000000000610000000000c51020000000006100000000000e100000000000000200000000121000000000016100000000008010000000000000020000000000002000000000a100000000000a100000000001210000000000c110000000001001020000000006100000000000a102000000008010000000000000020000000016100000000000e100000000000e1000000000000002000000000610000000000000020000000014100
  | 9, 0 => 0x200000000000000000000000000000000000000000000000000020000000000000000000000000000000000000020000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000020000000000002000000000000000000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 115 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 115 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1033 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 1024 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1033 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 z6_496))))) (range_split (range_split (range_split (range_split (range_split z6_512 z6_528) (range_split z6_544 z6_560)) (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624))) (range_split (range_split (range_split z6_640 z6_656) (range_split z6_672 z6_688)) (range_split (range_split z6_704 z6_720) (range_split z6_736 z6_752)))) (range_split (range_split (range_split (range_split z6_768 z6_784) (range_split z6_800 z6_816)) (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880))) (range_split (range_split (range_split z6_896 z6_912) (range_split z6_928 z6_944)) (range_split (range_split z6_960 z6_976) (range_split z6_992 (range_split z6_1008 z6_1024)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2288 : ∀ i, 2288 ≤ i → i < 2304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2304 : ∀ i, 2304 ≤ i → i < 2320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2320 : ∀ i, 2320 ≤ i → i < 2336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2336 : ∀ i, 2336 ≤ i → i < 2352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2352 : ∀ i, 2352 ≤ i → i < 2368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2368 : ∀ i, 2368 ≤ i → i < 2384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2384 : ∀ i, 2384 ≤ i → i < 2400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2400 : ∀ i, 2400 ≤ i → i < 2416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2416 : ∀ i, 2416 ≤ i → i < 2432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2432 : ∀ i, 2432 ≤ i → i < 2448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2448 : ∀ i, 2448 ≤ i → i < 2464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2464 : ∀ i, 2464 ≤ i → i < 2480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2480 : ∀ i, 2480 ≤ i → i < 2496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2496 : ∀ i, 2496 ≤ i → i < 2512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2512 : ∀ i, 2512 ≤ i → i < 2528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2528 : ∀ i, 2528 ≤ i → i < 2539 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 2528 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2539 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 (range_split z7_352 z7_368))) (range_split (range_split z7_384 z7_400) (range_split z7_416 (range_split z7_432 z7_448)))) (range_split (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))) (range_split (range_split z7_544 z7_560) (range_split z7_576 (range_split z7_592 z7_608)))))) (range_split (range_split (range_split (range_split (range_split z7_624 z7_640) (range_split z7_656 (range_split z7_672 z7_688))) (range_split (range_split z7_704 z7_720) (range_split z7_736 (range_split z7_752 z7_768)))) (range_split (range_split (range_split z7_784 z7_800) (range_split z7_816 (range_split z7_832 z7_848))) (range_split (range_split z7_864 z7_880) (range_split z7_896 (range_split z7_912 z7_928))))) (range_split (range_split (range_split (range_split z7_944 z7_960) (range_split z7_976 (range_split z7_992 z7_1008))) (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 (range_split z7_1072 z7_1088)))) (range_split (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 (range_split z7_1152 z7_1168))) (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 (range_split z7_1232 z7_1248))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1264 z7_1280) (range_split z7_1296 (range_split z7_1312 z7_1328))) (range_split (range_split z7_1344 z7_1360) (range_split z7_1376 (range_split z7_1392 z7_1408)))) (range_split (range_split (range_split z7_1424 z7_1440) (range_split z7_1456 (range_split z7_1472 z7_1488))) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 (range_split z7_1552 z7_1568))))) (range_split (range_split (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 (range_split z7_1632 z7_1648))) (range_split (range_split z7_1664 z7_1680) (range_split z7_1696 (range_split z7_1712 z7_1728)))) (range_split (range_split (range_split z7_1744 z7_1760) (range_split z7_1776 (range_split z7_1792 z7_1808))) (range_split (range_split z7_1824 z7_1840) (range_split z7_1856 (range_split z7_1872 z7_1888)))))) (range_split (range_split (range_split (range_split (range_split z7_1904 z7_1920) (range_split z7_1936 (range_split z7_1952 z7_1968))) (range_split (range_split z7_1984 z7_2000) (range_split z7_2016 (range_split z7_2032 z7_2048)))) (range_split (range_split (range_split z7_2064 z7_2080) (range_split z7_2096 (range_split z7_2112 z7_2128))) (range_split (range_split z7_2144 z7_2160) (range_split z7_2176 (range_split z7_2192 z7_2208))))) (range_split (range_split (range_split (range_split z7_2224 z7_2240) (range_split z7_2256 (range_split z7_2272 z7_2288))) (range_split (range_split z7_2304 z7_2320) (range_split z7_2336 (range_split z7_2352 z7_2368)))) (range_split (range_split (range_split z7_2384 z7_2400) (range_split z7_2416 (range_split z7_2432 z7_2448))) (range_split (range_split z7_2464 z7_2480) (range_split z7_2496 (range_split z7_2512 z7_2528))))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 927 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 912 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 927 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)) (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448))))) (range_split (range_split (range_split (range_split z8_464 (range_split z8_480 z8_496)) (range_split (range_split z8_512 z8_528) (range_split z8_544 z8_560))) (range_split (range_split z8_576 (range_split z8_592 z8_608)) (range_split (range_split z8_624 z8_640) (range_split z8_656 z8_672)))) (range_split (range_split (range_split z8_688 (range_split z8_704 z8_720)) (range_split (range_split z8_736 z8_752) (range_split z8_768 z8_784))) (range_split (range_split (range_split z8_800 z8_816) (range_split z8_832 z8_848)) (range_split (range_split z8_864 z8_880) (range_split z8_896 z8_912))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 44 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 44 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340282223755339315192594980012862472192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_102274__k11_aux

theorem PEqualNP.Outside.V_meta_102274__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282223755339315192594980012862472192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282223755339315192594980012862472192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102274__k11_aux.upper, PEqualNP.Outside.V_meta_102274__k11_aux.lower⟩
