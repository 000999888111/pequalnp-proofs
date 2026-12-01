import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105718__k11_aux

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

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xffa00000ffa00000aa000000aa000000ffa00000ffa00000aa000000aa000000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffff000000cc00000000000000ffffffffff000000cc00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffe0c0c0ffe0c0c0aa000000aa000000ffe0c0c0ffe0c0c0aa000000aa000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffff000000ee000000aa000000ffffffffff000000ee000000aa000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffa00000aa000000aa000000ffffffffffa00000aa000000aa000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffc0c0c0cc00000000000000ffffffffffc0c0c0cc00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffe0c0c0ee000000aa000000ffffffffffe0c0c0ee000000aa000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_93
def pairsG : List (Nat × Nat) := [(9, 25), (13, 29), (17, 25), (21, 29), (21, 85), (24, 25), (24, 88), (28, 29), (28, 92), (69, 85), (72, 88), (73, 89), (76, 92), (77, 93), (80, 88), (81, 85), (81, 89), (84, 85), (84, 92)]
def r1sG : List Nat := [9, 13, 17, 21, 21, 24, 24, 28, 28, 69, 72, 73, 76, 77, 80, 81, 81, 84, 84]
def r2sG : List Nat := [25, 29, 25, 29, 85, 25, 88, 29, 92, 85, 88, 89, 92, 93, 88, 85, 89, 85, 92]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [30877934770201, 89181058832728]
def xsM : List Nat := roots_93.map (· &&& dom_93)
def goalM : Nat := goal_93 &&& dom_93
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdcc6ccf1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x333300000000000033330000cc00cc0000000000cc00cc030303030000000003030303088888888000000008888888b33333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 94 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7c1fc07bc78ce68d50fffe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffafbdface69d55ffff50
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_93 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_93 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_93 == dom_93) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_93 goalM u ys) : RunD dom_93 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_93 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_93 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_93 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_93 roots_93 goal_93 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_93 goal_93 := by
    have h0 : isConstB dom_93 goal_93 = false := by decide +kernel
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

end S_93

theorem low_93 : Lower dom_93 roots_93 goal_93 6 := S_93.noCircuit

namespace S_122
def pairsG : List (Nat × Nat) := [(24, 88), (26, 58), (26, 90), (32, 96), (34, 98), (40, 104), (42, 58), (42, 106), (48, 112), (50, 58), (50, 114), (56, 58), (56, 120), (64, 96), (66, 98), (72, 88), (72, 104), (74, 90), (74, 106), (80, 88), (80, 112), (82, 90), (82, 114)]
def r1sG : List Nat := [24, 26, 26, 32, 34, 40, 42, 42, 48, 50, 50, 56, 56, 64, 66, 72, 72, 74, 74, 80, 80, 82, 82]
def r2sG : List Nat := [88, 58, 90, 96, 98, 104, 58, 106, 112, 58, 114, 58, 120, 96, 98, 88, 104, 90, 106, 88, 112, 90, 114]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [81544689113184, 81476238073944]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x272b0508
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x28280000282800002828000028280005000500050005000500050005000500a0a0a0a000000000a0a0a0a0000000140000001400000014000000140000020202020202020202020202020202025050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3b085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0x3c0f838798e7003ff000601f3236b7fe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3d4fa3af9ae7aafff4aa691f3276b7ff5bd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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

namespace S_95
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (9, 25), (11, 27), (13, 29), (14, 78), (15, 31), (15, 79), (17, 25), (19, 27), (21, 29), (21, 85), (22, 86), (23, 31), (23, 87), (24, 25), (24, 88), (26, 27), (26, 90), (28, 29), (28, 92), (30, 31), (30, 94), (66, 70), (67, 71), (68, 70), (69, 71), (69, 85), (72, 88), (73, 89), (74, 78), (74, 90), (75, 79), (75, 91), (76, 78), (76, 92), (77, 79), (77, 93), (80, 88), (81, 85), (81, 89), (82, 86), (82, 90), (83, 87), (83, 91), (84, 85), (84, 86), (84, 92)]
def r1sG : List Nat := [6, 7, 9, 11, 13, 14, 15, 15, 17, 19, 21, 21, 22, 23, 23, 24, 24, 26, 26, 28, 28, 30, 30, 66, 67, 68, 69, 69, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 80, 81, 81, 82, 82, 83, 83, 84, 84, 84]
def r2sG : List Nat := [70, 71, 25, 27, 29, 78, 31, 79, 25, 27, 29, 85, 86, 31, 87, 25, 88, 27, 90, 29, 92, 31, 94, 70, 71, 70, 71, 85, 88, 89, 78, 90, 79, 91, 78, 92, 79, 93, 88, 85, 89, 86, 90, 87, 91, 85, 86, 92]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [30877934770201, 91388704594264, 84761435838805, 28945199944985, 92458268891477]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xcaeef1ac
  | 6, 0 => 0xb6d73b30981c673a83d52acc77d83d70755dd7707043c76837a98d652045feb6
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00aaaaaaaa00000000aaaaaaaa0f0f0f0f000000000f0f0f0fff00000000000000ff000000f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccaaaa000000000000aaaa0000ffffffff0000000000000000
  | 0, 1 => 0xffff000000000000ffff5555555500000000555555550000000000000000ffffffff00ff00ff0000000000ff00fff0f0f0f00000000000000000ffff000000000000ffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x7326d068732c06b87326684326068326a06872609687321068726506
  | 7, 0, 0 => 0x8732606
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff07f80fc19b32d006fde1fc3f187830c0000007f8000e03c0e787cf31e03c1e672eb198000006f00ffffff800000
  | 0, 1 => 0x3fff8000ffe64cd2ff90210000007fffffffc00f807f03e03c0e000000ffc0007fff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x957ff07fa7fc39b32d2aefde1542b007830c956ab07fa75ceabd4ff87cf35e17c7e672eb39a2282aef5cffffffd558a3
  | 0, 1 => 0x15478000a3c64cd2d510210000002aa75c6a800f805803eabd4fd058a3ffeab87fff5c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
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
  | 6, 0 => 0xfe90c564dc0183aa8babdc23321c2a84
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_93 roots_93 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 8 := S_95.noCircuit

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 24, 25)] (by decide +kernel) (by decide +kernel) low_122

namespace S_125
def pairsG : List (Nat × Nat) := [(9, 25), (13, 29), (17, 25), (21, 29), (21, 85), (24, 25), (24, 88), (28, 29), (28, 92), (32, 96), (33, 97), (36, 100), (37, 101), (40, 104), (41, 57), (41, 105), (44, 108), (45, 61), (45, 109), (48, 112), (49, 57), (49, 113), (52, 116), (53, 61), (53, 117), (56, 57), (56, 120), (60, 61), (60, 124), (64, 96), (65, 97), (68, 100), (69, 85), (69, 101), (72, 88), (72, 104), (73, 89), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (84, 85), (84, 92), (84, 116)]
def r1sG : List Nat := [9, 13, 17, 21, 21, 24, 24, 28, 28, 32, 33, 36, 37, 40, 41, 41, 44, 45, 45, 48, 49, 49, 52, 53, 53, 56, 56, 60, 60, 64, 65, 68, 69, 69, 72, 72, 73, 73, 76, 76, 77, 77, 80, 80, 81, 81, 81, 84, 84, 84]
def r2sG : List Nat := [25, 29, 25, 29, 85, 25, 88, 29, 92, 96, 97, 100, 101, 104, 57, 105, 108, 61, 109, 112, 57, 113, 116, 61, 117, 57, 120, 61, 124, 96, 97, 100, 85, 101, 88, 104, 89, 105, 92, 108, 93, 109, 88, 112, 85, 89, 113, 85, 92, 116]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [30877934770201, 84920850014296, 89319034657112, 92587618295893, 84890785243221, 61784519890201]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 4
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf334480ee01d00f775c6496959e59e8a
  | 6, 0 => 0xf476c5d5e15f7ebed61221bdab927ca78b63455073bf584e51458ca54f5118b43d85d3a8328aca9e1cc4b5b9
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c00000c0c00000c0c000033330000333300003333000033330000888088808880888088808880888088833333333000000003333333300000000ccc00000ccc00000ccc00000ccc0000330033003300330033003300330033008888888888888888888888888888888b3333333333333330000000000000000
  | 0, 1 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0303030303030300000000000000000808080808080808080808080808080811111111111111111111111111111111ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc30303030303030303030303030303030888800008888000088880000888800033000000330000003300000033000000
  | 0, 2 => 0x33330000333300003333000033330000000000000000cccccccccccccccc0330033003300330033003300330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x221490291070814861140a4188205
  | 6, 0, 0 => 0x8612920621847081882506406890c2505886506006218417818861040e62190a081886105a062184a601886588206
  | 7, 0, 0 => 0x86128206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe000067000663fc001ff801fc00ccc061b406c00001ffffe00e00007f0007e003fc1e07e1e31cccd06db507fffffe0000000
  | 0, 1 => 0x1f0f198e3999783c38000000000c0c0618406b8cccbe492be0e0ffe7f1fe7ef83c399c7199a1c00006c0007000001e0001e0
  | 0, 2 => 0x3ffe007fe03000007ffffffffc03e1f81e1c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe45046708066bfd551ffa41ff2cccc2e5b42fe4aaafffffe00ed5547f4907fd27fc1e97e1ef3cccd2edb52fffffff56dbf50
  | 0, 1 => 0x1b0f198e3999793c39145191024c0c2618426b0cccb4492b40edffe7f5fe7ff93c399c7199a3c4442ec902fd25541e9241ef
  | 0, 2 => 0x2aae005be00000002a4902bed803e1681e10
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 19 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 19 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 19 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 19 then wireAt i else 0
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
  | 6, 0 => 0xce189fc0c3e03a50abc55a2927f2bb88
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_93 roots_93 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 11 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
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

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 70), (14, 78), (22, 86), (24, 88), (26, 58), (26, 90), (28, 92), (30, 62), (30, 94), (32, 96), (34, 98), (36, 100), (38, 102), (40, 104), (42, 58), (42, 106), (44, 108), (46, 62), (46, 110), (48, 112), (50, 58), (50, 114), (52, 116), (54, 62), (54, 118), (56, 58), (56, 120), (60, 62), (60, 124), (64, 96), (66, 70), (66, 98), (68, 70), (68, 100), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106), (76, 78), (76, 92), (76, 108), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [6, 14, 22, 24, 26, 26, 28, 30, 30, 32, 34, 36, 38, 40, 42, 42, 44, 46, 46, 48, 50, 50, 52, 54, 54, 56, 56, 60, 60, 64, 66, 66, 68, 68, 72, 72, 74, 74, 74, 76, 76, 76, 80, 80, 82, 82, 82, 84, 84, 84]
def r2sG : List Nat := [70, 78, 86, 88, 58, 90, 92, 62, 94, 96, 98, 100, 102, 104, 58, 106, 108, 62, 110, 112, 58, 114, 116, 62, 118, 58, 120, 62, 124, 96, 70, 98, 70, 100, 88, 104, 78, 90, 106, 78, 92, 108, 88, 112, 86, 90, 114, 86, 92, 116]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [83821088884320, 81493485051992, 83761462665286, 66100826366010, 81544756479584, 90392388851808, 81493485045336]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 2
  | 5 => 7
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x632c44f202b13999
  | 5, 0 => 0xf3f499ffe23137638c36eec686840d856f1ec21e57bd6265354249de
  | 6, 0 => 0xef1d8f74d37497c977c76deb60622284557adc514900c2cb239d0cbe
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a11111111111111111111111111111111002aaaaa802aaaaa802aaaaa802aaaaac4404040444040404440404044404040aaaaaaaa00000000aaaaaaaa0000000154000001540000015400000154000002222222220202020222222222020202055555555555555550000000000000000
  | 0, 1 => 0xaaaa0000aaaa0000aaaa0000aaab55540001555400015554000155540002a802a802a802a802a802a802a802a8011111111111111111111111111111111aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a000000001555555540000000155555556aaaaaaaa82828282aaaaaaaa828282800000000000000005555555555555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3240432104
  | 5, 0, 0 => 0x3ed105327c053b2605276a05932605832765376505
  | 6, 0, 0 => 0x3d76f063ed7c06ed76a0693ed6063d2760683ed7660327605
  | 7, 0, 0 => 0x3ed7606
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0e0c671c671c7070c1b6d5b7fffff87fff81c0000018611b7000007ffff80000001e0001f80000006db561fffffe0000000
  | 0, 1 => 0xfff801ff80ffc001ff801fc00ff0781f87eb8f8f3e492a48e0e0c7f1c67ffffffe00001ffe0e0c7fffff1c00001fffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe4e4d671c671cf0f1cbb6d5b7b6b6f85b6f81cb0b14b9651b79292afffffa4125241e9241f8343472edb565ffffff56dbf6f
  | 0, 1 => 0xb6f8016f80ffd241ffa41fc49ff07a5f87eb0f0e34492a48ededd7f5d67fdb5b54000016ff6f6fffffff5c00000a924090
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 3
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd899606b568802a2383975e9
  | 6, 0 => 0xc9dcc0d147cb6308297cd64f14e06d24
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x84100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0xf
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (9, 25), (11, 27), (13, 29), (14, 78), (15, 31), (15, 79), (17, 25), (19, 27), (21, 29), (21, 85), (22, 86), (23, 31), (23, 87), (24, 25), (24, 88), (26, 27), (26, 58), (26, 90), (28, 29), (28, 92), (30, 31), (30, 62), (30, 94), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 102), (39, 103), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 57), (56, 58), (56, 120), (60, 61), (60, 62), (60, 124), (64, 96), (65, 97), (66, 70), (66, 98), (67, 71), (67, 99), (68, 70), (68, 100), (69, 71), (69, 85), (69, 101), (72, 88), (72, 104), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 85), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [6, 7, 9, 11, 13, 14, 15, 15, 17, 19, 21, 21, 22, 23, 23, 24, 24, 26, 26, 26, 28, 28, 30, 30, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 41, 42, 42, 43, 43, 44, 45, 45, 46, 46, 47, 47, 48, 49, 49, 50, 50, 51, 51, 52, 53, 53, 54, 54, 55, 55, 56, 56, 56, 60, 60, 60, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69, 69, 72, 72, 73, 73, 74, 74, 74, 75, 75, 75, 76, 76, 76, 77, 77, 77, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 84]
def r2sG : List Nat := [70, 71, 25, 27, 29, 78, 31, 79, 25, 27, 29, 85, 86, 31, 87, 25, 88, 27, 58, 90, 29, 92, 31, 62, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 57, 105, 58, 106, 59, 107, 108, 61, 109, 62, 110, 63, 111, 112, 57, 113, 58, 114, 59, 115, 116, 61, 117, 62, 118, 63, 119, 57, 58, 120, 61, 62, 124, 96, 97, 70, 98, 71, 99, 70, 100, 71, 85, 101, 88, 104, 89, 105, 78, 90, 106, 79, 91, 107, 78, 92, 108, 79, 93, 109, 88, 112, 85, 89, 113, 86, 90, 114, 87, 91, 115, 85, 86, 92, 116]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [66100960583738, 33222986913817, 82648495708256, 84899628998726, 84899408732245, 66173858563642, 91389238534232, 28807760991513, 33222966206522, 92595707844949, 81561936086626, 28910215317080, 66208335939130, 91389729003545, 28773245870138, 82593145512006, 33188477409594, 33188505804858, 80440949884512, 84865269258311]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 2
  | 6 => 139
  | 7 => 993
  | 8 => 658
  | 9 => 43
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf94873aba16d92d2
  | 6, 0 => 0x71cd9e266f08ebb16d7e0e756c8893e66c35d72b6c33426269f14ff267fad54467f6b97e640da740627d50915d072e37591270ca58318af1546e1c8353a3827d5045a2854fc08e324efd71ad4e72a2e64e51ef034a722e7146dae87946be6825447fc1c1438a473242822def4245565540a926ea4096af833e464385398132643701c3713578ff7f337c427632ae2d3b31c392972d7402e62cddbd622be842d32adaf74629e57cb7298af0a8273a3a6c270f8ba926d8908425c98aab21d81ad31ddc816f1d322f2d1476ceed13cf386b119951f111748bb90fb876110eee07160c04c1040929c702088cc0c5062670520597c4a200c36fed008ca3f400081f56
  | 6, 1 => 0xe704dad0e6e7d979e6139c3ee4d0db5fdd61e2dfdd28239edb233c7bd8a22c28d4e9be3fd3e8567ad391c1cfd38cba40d32ee758d1b20db6d12d4ba0cc01d1bdc9ac4ac8c9439cb4c8b7c1bbc8b6e724c5861f3fc45ecc5ac3835923c36951cbc139ab93c0e1ec39c00a42cbbea661edb99656fdb96108cfb9450f5eb8369657b7cf282cb6b06e5ab34b37dcb2ff9778b1ac02e0aef6d2c9a800c50da70b4a7ea1aa042198eefcfa97ec637e9794a695954495e393b02bc1934c133690f506328fb3ba7e8eed41c28cf978fa8a99e74e88adb62c8454c0cb839452c18350f315806bae8d7f6f2e237e39b0677dfb50197da8fad47c7ded557c1ea29d791602f9
  | 6, 2 => 0xfc6c2ca7f6d57b79f5d78a13f1b23d04f158b078eeb3976cecd3b1d3ead0ebb7e8ea9f95e7d5c417e759b557
  | 7, 0 => 0x10ffcc9c10d0e7411090d4930f4c529b0eeb83030eda3acc0e68cf550e18e35e0e150fb00dfe314d0d3044cc0d16ba5e0c33e2950bfaef7e0bf9b96f0bda75390b37ca880b1def470a899ff40a7fa2dc0a6cb8d80a35e04f0a15f3e709f56c9e09c35263095f58b00947328e0941860208ff05a50891d3ec087567170858b50d0854b334081f7bf40802870e07c502a807b3f6a5073ebfe606eb86ba06e6a5af06702c4b065e686705b0d54a052a474c0502542e04c274a2049def26045ad59203f344bf03d63cb3037b898703652a72034829b802ff5ee202f837d302d6b597022e5fef02287e6b0209e45301d9bbc601c7c30c01c0a2e700e345410026efe0
  | 7, 1 => 0x205b4efb203127332014f6c61f5130e61e81f2f81e4bb9171e483a121e106b711cfa78231ceb37d71caf01861c8014c21c1b4f211be51b771be0860e1bd7173a1bcad3701b675cdf1b2429571b08dca01af83b851aefe2661ae869901a8af6b419f6988819a4fbc219a3b79719011df918e4ea4e185335d217f3691517c4581e179f56e0178610e3176dceee175e0d311706d02816f60d7916f4d725166030cc163044fe15e7beba15e1007b15c96317158ea45c1494f0d2146ac20b1443a933140a07a413db80c413cca60e13b644a213aface31335302c12cdc201128ca4e0125b67c5124f981e1217d21811dd249b11af082f119c0cd8115f38931104bc04
  | 7, 2 => 0x3096061d3029bc5c2f81dc8a2f5f6fd42f4f3ae72f3605002ec3067e2ea2529b2e2d98992e1b004c2dce62892d8fa4172ceadf432cd3970b2cc663a72cb0a78b2c46766c2bf82b272bb254ba2b895bc02b57f9062b40d7532ae907422a5c92ff2a23f4e029acf089290bafe228eb3d4b28e7344628d519c92899f5ac2891e9e2287bff562831dca6278b7ca5275bfc032757c515274327e327240e7a27006b9226c083d6267a268c265d7657259602d124f5ea6824c6e285249ed59224115f1d23daaaca23b65b902378220f2333e8cc231151c222d2918721f97daf2192358f211924c520eef90520e38a6120d7c66920d44a15209fd9b12086e9f0207ba2a3
  | 7, 3 => 0x40c821be406ff8b6406732c940438986402e194f3f66c3a93f5170263f0ca2f23f0028873e9ab4e33e5784fc3e43a00d3df1af803db7b0323d8a41553d6d90453d2edc593cd24bcf3cabcc2d3c9c18253c763adf3bdd40a63b8dcaae3b8014423b56b80b3af7f12a3ae77a163ac2303f3a6769953a5a8dcf39ab11f43971f25439529d45386169bc3826bd73381509df37ffac0337ed4d1736b8760236ae23583675ac153621d650362166ce35d31eca3582d56735541c58352c5bc134b1ebf2349c32e3347ab70e3441319e33dc524a33a0c5fd338ca333334882123315346132d8423c32b82aad32b0d2f1328181fc327dfa0531cb1f3231a40be030c18748
  | 7, 4 => 0x53387eaa5336fdd752e892b35205269551ea0e2251d4154e51bceae6517d032a512a4ed850dcb163507963dd50145d9c4fce385c4f594f494f475a144e6d26c04e3166c64deb8f024d9dd3c94d745a754d5727714d4ed7674cdeec904cb0d6d94c83a5fa4c5cf5284c574a4d4c44d5cc4c0ef5b44b96cca04b1f58a54af7ca634a80849f4a77870c49e1d71549c2e74149b2314148c35a0a4873e2ea485aadf0484b38dc48471d16483e998a4817cd9f47fa2491472c79c2468e74ce45cf858c4598f8e7455f45b644f1bd3d44c5664a44a53e48446036eb445e0ad8441b814543bd80ee434e2aa442b07a5d428bfec1425cbab84253aa3241e6734e40e77b5b
  | 7, 5 => 0x639973c263598c0662edcbef62b8b0a962551a036236c44d6200f11861f799d6615284dd610e0eaf6107235260fb6aa460fa863460ed95f060ad96c6607552795ff81b615fe8db155fc39fa05fbf91bb5f8fe6f15f57bf115f0410315e7a70745e248cf35e21f32a5e2052c05e168d085e087dba5e0501665dfd2e695d9bce225d04cb7e5cc5affb5ca815a85c6f7e7f5c6f06355bf3cfaa5b8b3dc95b1afdf35ae63bb05a659f515a3f1ea55a25d2055a1bef285a047366582e95fb580087c357105f8757070c4f56b3e7e056a8cd61563cbfc7563011c7560b190655e5f96d556ef3b355170b4054ff352254c5c3a154907275541c01f053c58bb153b74a9a
  | 7, 6 => 0x725d131272395a8871d1ec5d7199e6aa715f0c54713c407e70b1481870abd6ca709007b3708f8134708c04e0703d20ac702138a76fe18a426fe02be06fc74e8e6f61bd9c6f0d31046ed078a96ec677196e93a4626d95e93e6cf2dada6ca2f2a26c97ebc66c3955c36baec7116b828e3b6b7f01cc6b7def1f6b4ae2e26b47c2456b12ba756adf05166ac05b686ab70fe66ab5e7476a5d6d8d6a556853698375266931d89668fe19c468f996fa68f8dc3a68c8a28a68a5769d6782860067626fc1675cdf6967429e44673f4c2866fc8cd366d5d53766c92d0466545b96662a61c765f834e665d9a60565a3f96a653b971b64e4a61b648d6d046451957a6403b657
  | 7, 7 => 0x85d9911b852758b684e4168c84648dad83af0ef98395fa1283772c8d836a64388327345183134f6282688dbc82649a20820e257e81ab1ba081746671813e467880b63f528096d1e37f570ff07f0d5c5f7e0913087df65ff57d86201f7d58310d7d475ee27cf66cc87cd6b4a87c9094a27c2253c97bc7bc8f7b92d5907b6994847af61b537a9af9cf7a0d4db779f31e187929a6147911f3f078b16541785f88fd785591a87830c9027818316777808246776d562d7713c9a176f25705768628ac7654765275cef48f75ae762f754a76b374ffc07c7480cfe8747e9d50746eb09573cb9e5873991b2e735aef7773528da17347d38f7318b35072cd55e772cc7d5d
  | 7, 8 => 0x95738f3a9537cc9694e4d86694b35c5a93da54a1938157f1934a56b59334d6a19303171f92cbdb9a92728e5b926503fb92562fbc91eef7d3916844c6912d0121912ca47d9110daea90c20f4b907799548f4c2bd98f4736618f0e14ce8eef412e8ed7b53c8eb24bdd8e7adc4b8e2367cb8e112fb38d4523778d44168d8d32f1478d31ab898d2738998cd964bb8c7cc56f8b7186288b4ec28a8ac96ee18a9f34e18a3a558d8a344baf89e8d54489d827e989c800c8898c180c895177728949df09893e265b88f0527d88dc4f82886a1e11884a06e7880cee8687ef607b87bd0df287bc1b07878029b2875bae168754db4c873df4368698f6258647bd1d860495ee
  | 7, 9 => 0xa7501816a6f4aca9a6dbdaa6a6d67604a699e0a7a6971700a6572f44a5efcd55a5ecd2b1a5bae45ca51b8a5ba4fcbea1a4d55030a4d3afe8a4c9cd0ba474ba55a450281ba443ff5ca3f43a8ba3d3bf86a3b4049ba32921f5a2d4b0bba29e7d11a1d88848a1d49452a1c4a359a0ea9daaa0c294faa05aed1e9f7e5b969f73db939ef5815a9ed39f909ebf4db09e88e1079e18a1319e176ecb9d80c7c49d1992669ca0039b9c5450049bab27c59ba7c0bf9b9549589b7d68289b7673659b1930ec9b0985389a383f6a99e6ba9599a96ef6999572f6993a6305991a769d9886f9ef981f8bc4979656a297332a1497301eae96ec295d96c9855e967128a0957ed42b
  | 7, 10 => 0xb82e4e91b78e6097b780820cb754e947b72c1aa2b6d0dfbbb6b254fab63c00ebb5f18713b5e07078b5a4d64fb57b861fb56e394bb55bb435b5582c3eb4b13997b47b05edb4098ec8b3dd09e5b2df2d80b29efa65b26cf107b2115aa0b1e2dbb3b1d7143db0d83faab09778cab096b845b05ddf64aff3f7a7afddf874afa095e0af7d8e39af6cb658aec80526ae322b3fade2d942adc0bf04adbefb81ad78068baca577b9ac9d4b7eac5bd2c7ac523555ac124d99abb50135aba94887aba17a17ab915a7fab5b74a9ab443c5aab392a54aa858678aa1d5a1caa0b4670a999d69aa9713cbba95088d8a92d13a9a8dbced6a8b65b9da8b2df49a7a34756a79333fc
  | 7, 11 => 0xca078586c9f7080bc9bb3a42c9b8d592c945605bc8df6f7dc8bc9a67c8670d51c83d4718c7d6f5bac7383d11c731dc37c66150c4c5c6048cc59b4121c56630fac5464492c537b917c52ebadcc45e17b7c43be9b6c4198dc8c4177da0c3ede37cc3418c63c33ed08dc2f96f19c2f55353c2dfd697c2c60f4ac28f84f6c285137dc27ba007c1ef4465c1e6d52bc1d7e97bc18604b2c16f202fc15d3254c047c27ec00c683dbfd91259bf8f9a32bf198673bf0c4115be006b84bdc78934bda6d551bd58cf16bd4325d7bd2f0dafbd0af0f5bc53f60abb3418a8bace1b3bbac6341eba8f6825ba7e2584ba0ae387b94cd0e8b9375b9fb89a4bd5b864182bb84bc6d0
  | 7, 12 => 0xda05f54ed9ec8cf9d9c529f5d9384a3cd8f9e9eed8efed87d8d973fcd8c49050d8c02ba6d8a794a9d855a002d79fc674d74b9fccd739dc77d725df11d71d3c72d6d19409d6037abbd600bbaed600ba5dd515bb5fd4e71ac7d4a4a88dd42dbc0fd42cda16d4149cced40d082cd3bef083d39c51fed3984e2ad3628d8ed2f4a8c9d275bea4d202a09cd1fb5ae4d1d3190cd1b12bfdd1a91410d0f9b3c2d0a2f2ecd094f522d07db22ed04e8caecfb91ec9cf03fb04cf007eb0cefcf6b9ceca382dce860bb7ce2d735acdd53e1bcdd1fc9ccd96c8f0cd37f8cbcd314428cd2dcdf1cd12cf75cc478247cc3bc999cbedf5bbcb774feacb214f4fcb176c72cac3a190
  | 7, 13 => 0xe8a85c02e7d186bee7c77049e776c717e65905a8e64b1501e5e99108e5d3c32de5a54dede575d4bfe528c86ce523c675e4d7559fe4d3fea7e4802607e4687303e44e0aebe43dce63e3e840e8e3c85480e3ac5001e358905ce33c102be32084a6e3006fe2e2bad37ce2a5312be2443485e23d0160e2279065e1776341e13de105e13b2f97e10476d7e0f8803fe0dd078ce0db54b5e0c2e06ae0277a65dfcecda7df7e4a35de92ec96de5dd1ffde02e232dd749ccbdd4c2fc8dd455094dd1950dedd18b4c9dcc2863adc9f5b07dc9b0a45dc4734e7dc198727dbdadf04dbbbd8b2dbb49797db8b9fa6db57c61adb233c7bdaa84752da706628da6dc7f8da2dc1ec
  | 7, 14 => 0xf86e9ce7f8534844f84907b6f8029c7af7aedcd5f78595cbf778a92bf75b0221f6be1b59f617cac1f5a78aebf5a78820f4e3d6c4f4c404daf47418e3f38b7a51f3061b36f2f19ae5f293406af270447af264f621f22eb883f22e71c8f1ee5b8bf1a46b17f19ff405f10f8f43f0a83be5f0980234f008d9a9efeb3a30eefaa97beec41471ee616020ee0f2c2aedb5ee6dedb54efbedb1d2a7edaa811fed8889f2ed853575ed828e9eed784389ed4a3ecaecb0f16cec1a5c24ec0c0acfebc656c8eba62559eb7a9e3eeb7388ebeaf3ab7deab25453ea4dbb54e9f35729e9d2a346e9c8c069e9b9d17ce9b23a08e9a35f3de9739715e95de944e8eb90d0e8b96856
  | 7, 15 => 0xffcb5020ffa6754eff8e5b83ff797c13ff5f177aff15095efedb5971fe9a3438fe189a75fdd56a8efdd433f4fd9c6aa0fd8d0b63fd3b8b21fcd6132afc84f220fc6db308fbbb2018fb9fd784fb4c1dc1fb449628fb3a3182fb0291e7fa7ade33fa6d2ca9fa0eb0fff9e394d8f995f7cdf986b781f94aabf4f93cf710f928661ef8b68fc1
  | 8, 0 => 0x1bfa5e071bcad3701b7a5e6c1afe2ed51a8e34071a8a871e1a69146e19cec22119adf713194af0fa191da051190c087619056fde18d249fc18275124182316f117beeb92179e925315ecdf7b15c9f8f414e4c6381499daaf13e03d4013b9b299136e7e0313172ba712859ef0127e0843120d0f3e12034bf411f2fca411aa665d1134d98b10cf47f7100ddd37100673930ff72b020fd78a7a0ebf39420dc84fe20c5d09e50c51f0e90c3965cf0a7c280e0a7b81a90a79ceff0a6e173a0a1fa6d609de22d107a4118e072f7f9a06a7e25c068504fc06313f6303c5ab72034fb32f0335e21d030b9f2e02c61e3b029f3d0302794b7801dbcf0800274461001a2430
  | 8, 1 => 0x326090e2321af59831e4c1ee31caa44b31bcaba6316461b031579351313616a930bd70412ee480802ecb0af82e8161812e5ad0f42e4ff8b42de250752d8fa4172d5db3a82c07c3d52be60a062b7606152b6edaf12b61d0852ae1f8ba2adb030f2ad6a3842a92cbe42a4383fa2a23fcd82a134ad9299e18fb292cd5a028f9aa7628e43b1e28d33cda28c93b4a27700177263c19f42629e4ba2592bbe825050bbd24c6e28524582c8423cab35323c8f7f12386ef3922643afd224ab55921fceae3211ed87820d7c66920d53b2f20d44a1520413c611f5f298b1f598dcd1f233dd11e9031351dc4a91f1d6cc1251d29cf891cf51ab41ceb37d71c8ec7671c439780
  | 8, 2 => 0x4a80849f49f9435049e3d24e4982a83a48812873485d335648262bfc47aeab8247aa86504747e7a84729fcca462e36a1460f7327454ab35b44cc331244a1f9124464ac9d443d19be4340ea8c426ce2424210a9cf41bedf38416b83fa41579f7d4129e34b40bb73743fa2db913f6bf1183f565a033f3c68383ea9d6383e8e344a3e70b6583d6ce5633d421e443c82caf53c1a0eb13bef7fd43b772aa23b20111c3ae77a163acd677c3ac240543ac0c3fa3ab903833958a0f338b5980338066d96379bce513799a41a37839df33758d8c136703f893621d650360b2631352c5bc1351f28e73415ef49340a2dc333fa8a6f3380ffa7335439d732b0d2f132624d2e
  | 8, 3 => 0x615fcb716119ebcc60de9ed75fe8db155f9c88fb5ed814615ec4e5225e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d2be6265d220a4f5cf92bd15c09abb45be9bf4c5b5f44915b104e755abc8ed05ab1743c5aa50f235a659f515a5db14f5a3189ca59ae26245998ce0d58afec95583a9aa157d4acff57897d1857273c3756bc14ea55cccda355b5695755802c59555817c9551bf51d54e22ead549491a2544945c953fc49d053af9a6d536d36bc52f4ce4052d9dbb352c743405287781551e8ca485132e2df4fd860234fb656414f3dc68f4f23b3f54f0792e54ef8d9b44ee79c974d8b8bdc4d4d1ae64c976bcf4c197ce34beff0934b53c2cf
  | 8, 4 => 0x775fe21d77180559770394487665f6b47656ba3b7610422375ae762f75a33844756a51b37506df3b74a65cec7433b9e77432ac4a73f2d57473effae773d6544573c806ee739aba4d737e3fee736600f4723112c2712eded3709007b36fed42076f08a1796efb5b9c6def1a866ddf9bf86ddf391b6db13d6a6ce1db266ccba2d86c6fb5386c3fb0cc6c2af9786c0355d96be59fe46ba28d866aad1ab569a020e969982383698745fb68cac957687693c667c38335679d2e7c66b03c9966a83bea66a00faf66849277661c891c65ac0cb865a9e55465a3f96a65a071736589e6d0657e3cb165386bc56498198863c0dad36256236e623d59bb61c4ca0961aab76f
  | 8, 5 => 0x8f7e85b78ea617348d8d8c8c8cf9d90f8cf5db518cbb457b8bfe1f158bf9ac1f8bf8ef468bd5dd3d8af104c38abc432d8a80765f8a59084f8a31c075891d8b73890870db887fc317878f7c00873abcfc86b0ee8f869920c38679d8ee863e8dca85618e778529b7e684554d618379858d82912c538269d1828245fc6c81a96b4a81825f1680bf2f298096d1e380761e008059a2527e66cd0b7e439ce07e3282a17e29b6107e29734e7dd906fd7dbe67387cc8d37b7cacc4a47be224367be06ce07b71e4607b6994847b4f81ea7b0410d47a915ed17a72d5957a4fcabb7a4a86af79eed83c79eac4a479925e63796de2c7781bbe8877f911f87780824677666fac
  | 8, 6 => 0xa7325707a69ea38aa5efcd55a50c4a0fa4df6420a4c18116a4bc5e18a3d3bf86a3bc95ada34e479da34944c9a2dc573ea2b5914ca2856c09a22ad984a12d1aaea1227608a01ea3699fdffdca9f7083209e7fde839e57715f9ddc40279d5b548d9d4346a79c702a6a9c5450049c35912b9b2729919ac5a49b9a6434249a24df759a1f04419a1ae87b99f3538199eba47299d191d89917c93398a02c339856c76d980b9786973ed5bb973e1753971b78fa96bfd52d969dce769631d63d95f617029575775e946db52f9430861d93ef512a93808039936e5d7d926d21cf9258643392251e76916cbbed913ca0a890f3b9b090bb5efa904481bd9016997d90063eec
  | 8, 7 => 0xc25b793ec2054b3fc1e4520dc1c7c6d9c1162fb5c0b1d38bc0277fcec01f313fbf05185fbea0b357be91cc00be3cff8dbd29a123bceb6dddbc61b383bbec2fc5bb73ec4ebaf6b536bad1e529bac7e909ba7e2584ba6412eaba5dd02cb9a9397fb95728e1b94a71c2b91eec95b917cd8fb91526ddb8a6039ab89cf869b7f3667ab787051bb777c4cfb7304f88b6e81122b6d8d75bb6cc9902b6b87180b54ee1f2b359fd8cb3491b5db2fefee4b2eae545b2716118b1b9b89cb12b8a76afe6373aafb0ccd5aec42586adeac070acfa78fdac857047ac0707d9aba938e9aba80171aba72f48ab8343f3aaab0016aa913bfaa9950cc8a9167427a89c5e09a7a34756
  | 8, 8 => 0xdf632782df333469deea97d0ded08536dec9a6b6dd836026dd2676c2dcdb46dbdc730046db9cc1d4da3bba91d980a4dad953f517d92f797bd909a4cbd8bf007fd8a058a1d76b586dd7575791d744e4e4d56ac50dd56a2110d54d50f2d53e2f9dd513ef94d4e71ac7d4950c5cd4289873d4029aa7d35e22d2d3261dd9d303e22ad2ef3c3dd2e7ae7fd18f0176d170931fd0a58c92d0198869cfe6e6c3cf7e006aceca382dcd75390ecd3d5fe9cc5e2bf6cb9ed109cb61fcc4cb56f0a8cb078035caada87dcaa8a944ca6f605dca247a61c9ebfcccc9544dabc93813c2c749d4ecc5abd254c520b378c4d96a24c4c3a943c3cac511c35c2706c31a71ffc2e1d632
  | 8, 9 => 0xfaea3f8cfa3b72c5f9305a69f80e543ff7705476f65a6128f617cac1f5fca222f5d284e5f5b7f4c5f5a78aebf52ca743f4ea3e47f4e5aef1f4a87c20f49d0e79f43ab31cf2d80fa1f22eb883f16dda4df1551f9cf0fa02bdf0c94cbfef56e089ef463ff4ee9ef714ee48f08aee43f5cfee40ed3bed529dd5ec02065cebba85faeb9a0147eb6e52dfeb5d2db6e9f35729e9b49d18e9b0e5b2e98d012ee955a311e90c618ae7b46f4be7a23e5ee6ede709e646e807e5b3348ae548998ee5439b84e4fa4eb6e4ee52bee4c69a9de48b24f7e3db6be9e39c45fae3006fe2e27ec387e1b418c1e15a8946e0ad28e6e06c94e1e02ff8c6dffc3c88dff6d8e6df7e4a35
  | 8, 10 => 0xffa1947eff8781e4ff42f187fea82cddfe27bbcafe1aa226fe02d276fde618fefcfd74c7fc566e63fc53be82fc481500fbdf11d5fbd7cab9fbb7c077fba678c4fb8c9ad2fb6d6566
  | 9, 0 => 0xf4ea3e47f1b3c92febbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c9544dabc56e85b2be137c31b777c4cfb398956eac905a35aa83b7faa11191f4904481bd8cbb457b85e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e51755fe34d8b8bdc4328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe4227957f712859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0eeeecccceeeecccceeeeccccaaaa0000ffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ff000000ff000000ff000000ff000000ccccccccccccccccccccccccccccccccaaaa0000aaaa0000aaaa0000aaaa0000fffffffffff0f0f00000000000000000
  | 0, 1 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c055555555555555555555555555555555ffaaff00ffaaff00aaaa0000aaaa00000000000000000000ffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffff00000000000000000000f0f0f0f0f0f0f0f00000000000000000
  | 0, 2 => 0xaaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0fff00000fff00000fff00000fff00000f000f000f000f000f000f000f000f000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefffffffff0f0f0f0fffffffff0f0f0f0aaaa8888aaaa8888aaaa8888aaaa8888fff0f0f0fff0f0f0fff0f0f0fff0f0f0
  | 0, 3 => 0xf0f00000f0f00000f0f00000f0f0000033333333333333333333333333333333fff0f0f0fff0f0f0ff000000ff000000ffff0000f0f00000ffff0000f0f00000ccccccccc0c0c0c0ccccccccc0c0c0c0ffffffff00000000ff00ff0000000000ffff0000ffff0000ffff0000ffff0000ccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0
  | 0, 4 => 0xf0f0f000f0f0f000f0f0f000f0f0f0ffff0000ffff00000000000000000000aaaaaa00aaaaaa00aa00aa00aa00aa00fffffffff0f0f0f0ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00ffaaffaaffaaffaaaaaaaaaaaaaaaaaafffffffff0f0f0f0000000000000000000ffffff00ffffff00ffffff00ffffff
  | 0, 5 => 0xaaaa0000aaaa0000aaaaaaaaaaaaaaaaffff0000ffff00000000ffff0000fffff0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0f0f00000f0f00000ffffffffffffcccc0000000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f
  | 0, 6 => 0xf0f0f0f0f0f0f0f0ffffffffffffffff00ff00ff00ff00ffff00ff00ff00ff00aaaaaaaaaaaa8888aaaaaaaaaaaa8888c0c0c0c0c0c0c0c0cccccccccccccccca0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa000000000f0f0f0f000000000f0f0f0fffff0000fff00000ffff0000fff0000000000000ffffffff00000000ffffffff
  | 0, 7 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f00ff00ff00ff00ff00ff00ff00ff00faaaaaaaaaaaaaa00aaaaaaaaaaaaaa00ffffffffff000000ffffffffff000000ccccc0c0ccccc0c0ccccc0c0ccccc0c0f0f0c0c0f0f0c0c00000000000000000
  | 0, 8 => 0xaaaaaa88aaaaaa88aaaaaa88aaaaaa88aaaa0000aaaa0000aa000000aa000000ffffffff00000000cccccccc00000000fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0cccccccccccccccccccccccc00000000ffffffffffffffffff000000ff000000ff000000ff0000000000000000000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
  | 0, 9 => 0xcccccccccccccccccc00cc00cc00cc00aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0ff00f000ff00f000ff00f000ff00f000ffccccccffccccccccccccccccccccccfffffffffff0fff00000000000000000ffffccccf0f0c0c0ffffccccf0f0c0c0ffffffffff000000ffffffff00000000f0f00f0ff0f00f0ff0f00f0ff0f00f0f
  | 0, 10 => 0xf0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0aaaaaa00aaaaaa00aaaa0000aaaa0000fffffffffff0f0f0fffffffffff0f0f0ffffffff00000000ff00000000000000ff00ff00ff00ff0000ff00ff00ff00ffffffffff00000000ffff000000000000f0f0f0f0f0f0f0f0f0000000f0000000fff0f0f0fff0f0f00000000000000000
  | 0, 11 => 0xfffffffff0f0c0c0fffffffff0f0c0c0cccccccccccccccccc000000cc000000f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0fff0c0c0fff0c0c0fff0c0c0fff0c0c0000f0f0f000f0f0f000f0f0f000f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffaa0000ffaa0000aaaa0000aaaa000000ffff0000ffff0000ffff0000ffff00
  | 0, 12 => 0xfffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff0fff0fff0fff00000ffff0000ffffffff0000ffff0000cccccccccccccccccccc0000cccc00000f0f0f0f0f0f0f0f0000000000000000ffaa0000ffaa0000ffaa0000ffaa0000ff00ff00ff00ff00aa00aa00aa00aa00ff0000ffff0000ffff0000ffff0000ff
  | 0, 13 => 0xffaaffaaffaaffaaffaaffaaffaaffaaffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff0000000000000000000000ffff0000ffff0000ffff0000ffff00ff00ff00ff00ff00ff00ff00ff00ffaaaaffffaaaaffffaaaaffffaaaaffffffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000
  | 0, 14 => 0xffff0000ffff0000ff000000ff000000ffffffff00000000ffffffff0000fffffff0fff0fff0fff0fff0fff0fff0fff0ffffffffffffffffaaaaaaaaaaaaaaaaffffffffff00ff00ffffffffff00ff00ff00ff00ff000000ff00ff00ff000000ffffffffffff0000ffffffffffff00000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a
  | 0, 15 => 0x55505550555055505550555055505550ccccccccccccccccccccccccfffffffffff00000fff00000ff000000ff000000ff00ffffff00ffffff00ffffff00ffffaaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffffffffffffffffff0000ffff0000fffffffffffff0f00000000000000000ffff0000ffff0000ffffffffffffffff
  | 1, 0 => 0xf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0000000000f0f0f0fffffffffffffffffffffccccffffccccffffccccffffccccffccffccffccffccffccffccffccffccfffff0f0fffff0f0fffff0f0fffff0f0ffaaffaaffaaffaa0000000000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 1, 1 => 0xff00ff0fff00ff0fff00ff0fff00ff0fe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ffffffff0f0f0f0f0000000000000000ff00ffffff00ffffff00ff00ff00ff00ffff0000ffff0000ffff00000000000000ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaa
  | 1, 2 => 0xff00ff00ff00ff00ff00cc00ff00cc00f0f0f0f0f0f0f0f0fffff0f0fffff0f0fffff0f0fff0f0f0fffff0f0fff0f0f0ff00cc00ff00cc00ff00cc00ff00cc00ff00ff00ff00ff00ff000000ff00000000ff0fff00ff0fff00ff0fff00ff0fffffffff00ffffff00ffffff00ffffff000000ffff0000ffffffffffffffffffff
  | 1, 3 => 0x555544445555444455554444555544440000000000000000f0f0f0f0f0f0f0f0ffffffff0f0f0f0fffffffff0f0f0f0f00000000ffffffff00000000ccccccccf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ccccccccc0c0c0c0cccccccc00000000000000000f0f0f0f0000000000000000
  | 1, 4 => 0xaaa00000aaa00000aaa00000aaa000000f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff0000033333030333330303333303033333030fff0fff0fff0f0f0fff0fff0fff0f0f0cfcfcfcfcfcfcfcfccccccccccccccccfffffffff0f0f0f0ffff0000f0f0000055550000555500005555000055550000
  | 1, 5 => 0x55555555555555555500550055005500fff0ff00fff0ff00fff0ff00fff0ff000000ffff0000ffff0000000000000000ff00ff00f000f000ff00ff00f000f000000000000000000000ff00ff00ff00ffaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaaaaaaaaaaaaaaa00aa00aa00aa0000ff00ff00ffffff00ff00ff00ffffff
  | 1, 6 => 0xff00f000ff00f000ff00f000ff00f0ff00fa00ff00fa00ff00fa00ff00fa00ff00ff00ff00f000ff00ff00ff00f000ccccccccccccccccccccffffccccfffffffffffffff0fff0fffffffffff0fff0005500550055005555555555555555550000ffaa0000ffaa0000ffaa0000ffaaf0000000f0000000f0000000f0000000
  | 1, 7 => 0xaaaaaaaaaaaaaaaaaaffaaffaaffaaffffffffff0000ffffffffffff0000fffff1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1ffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffffffffffff0f0f0f0fffffffff000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
  | 1, 8 => 0xffff0000ffff0000cccc0000cccc00000f0f0f0f0f0f0f0fffffffffffffffffff00aa00ff00aa00ff00aa00ff00aa00ffeeffeeffeeffeeaaaaaaaaaaaaaaaa00003333000033330000333300003333ffff0000ffff0000ffff0000aaaa0000ff0f0f0fff0f0f0fff0f0f0fff0f0f0fcccccfcfcccccfcfcccccfcfcccccfcf
  | 1, 9 => 0xffffffccffffffccffffffccffffffccafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafaffffc0000fffc0000fffc0000fffc0000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffee0000ffee0000ffee0000ffee0000fffffffffffffffffffffffff0f0f0f0aaaa00aaaaaa00aaaaaa00aaaaaa00aa
  | 1, 10 => 0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0ffffffffffaaffaaaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee00000000000000000000ff000000ff000000ff000000ff00000000000f0f0f0f00000000fffffffffffffffff0f0f0f0ffffffffffffffffff00ff00ff00ff00ee00ee00ee00ee00ffff0055ffff0055ffff0055ffff0055
  | 1, 11 => 0xfcfc0000fcfc0000fcfc0000fcfc0000aaaaaaaaaaaaaaaaaaaaffffaaaaffffff00ff00ff00ff00ff00aa00ff00aa00fffff000fffff000fffff000fffff000ffff0000ffff0000ffff0000ff0000000055ffff0055ffff0055ffff0055ffffff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccff
  | 1, 12 => 0xf0f00000f0f00000f0f00000f0fff00fff0ff00fff0ff00fff0ff00fff0aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f0f0f0f0f0f0f000f000f000f00ffffffffffff0000ffffffff0000000000ff00aa00ff00aa00ff00aa00ff00aa0000ffff0000ffff0000ff000000ff00ffffccccffffcccccccccccccccccccc
  | 1, 13 => 0xff00f000ff00f000ff000000ff000000ff00ee00ff00ee00ff00ee00ff00ee00333333333333333333003300330033000000fff00000fff00000fff00000fff0ffffffffffffffffffffffff0000000033333333333333333333000033330000fffffffff0f0f0f0ffffffffa0a0a0a055555555555500005555555555550000
  | 1, 14 => 0xaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaffff0000ffff0000f0f00000f0f0000000ff00ff00ff00ffffffffffffffffff0000000000000000ffff0000ffff0000ffffccccffffcccc0000000000000000ffffffffff00ff000000000000000000
  | 1, 15 => 0xffcc0000ffcc0000ffcc0000ffcc0000ff00fc00ff00fc00ff00fc00ff00fc00000000000000ffff000000000000ffffffff0000ffff0000ffaa0000ffaa0000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ffeeee0000eeee0000eeee0000eeee0000
  | 2, 0 => 0xfffa0000fffa0000fffa0000fffa0000ff000000ff000000ff00ff00ff00ff00f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5cccccccccfcfcfcfcccccccccfcfcfcfffffffffccccccccffffffffccccccccffff0000ffff0000eeee0000eeee0000fffffffff0f0f0f0ff00ff00f000f000ccccc0c0ccccc0c0cccc0000cccc0000
  | 2, 1 => 0xffffffffffffccccffffffffffffccccfffffffff0f0f0f0ccccccccc0c0c0c0ffffff00ffffff00ff00ff00ff00ff00fffffffff0f0f0f0ffffffffc0c0c0c0aaaafafaaaaafafaaaaafafaaaaafafa0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c00000000ffffffff00000000ff00ff00aaaaffffaaaaffffaaaaaaaaaaaaaaaa
  | 2, 2 => 0xff00ff00ff00ff00ff00f000ff00f000f0f0f0f0f0f00000f0f0f0f0f0f00000ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000fcfcccccfcfcccccfcfcccccfcfcccccfffffffff0f0f0f0aaaaaaaaa0a0a0a0000000ff000000ff000000ff000000ffffff000fffff000fffff000fffff000f
  | 2, 3 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e000f000f000f000f000f000f000f000feeeeeeeee0e0e0e0eeeeeeeee0e0e0e0ffffff00ffffff000000000000000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ff
  | 2, 4 => 0xff00ff00ff00ff00ff000000ff0000ffff0000aaaa0000ffff0000aaaa0000ffff0000ffff0000ffcc0000ffcc0000ff00ff00ff00aa00ff00ff00ff00aa00f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0fffffffff000f000aaaaaaaaaaaaffffaaaaaaaaaaaaffffff00ff33ff00ff33ff00ff33ff00ff33
  | 2, 5 => 0x33333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0faaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0ff00ff00ff00ff00ff00ff00aa00aa00ffffff00ffffff00ffff0000ffff0000f0f0f0f0f0f0f0f000f000f000f000f0
  | 2, 6 => 0xffff0000ffff00ffffff00ffffff00ff00cc00ff00cc00ff00cc00ff00ccfffffffff0f00000fffffffff0f00000ff00ff00ff00cc00ff00ff00ff00cc0055555050555550505555505055555050fffffffffffff0f0fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffffffffffff00ffffffffffffff00
  | 2, 7 => 0xffffffff00000000ffffffff33333333ccccffffccccffffccccffffccccfffff0f0f0f0f0f0f0f00000f0f00000f0f03333333330303030333333333030303000000000000000000000ffff0000ffffccc0ccc0ccc0ccc0cc00cc00cc00cc00000fffff000fffff000fffff000fffffffff0000ff000000ffff0000ff000000
  | 2, 8 => 0xffff0000ffff0000aaaa0000aaaa000055555500555555005555550055555500ffccccccffccccccffccccccffccccccffffffffaaaaaaaa0000000000000000cccfcccfcccfcccfcccfcccfcccfcccf00ff55ff00ff55ff00ff55ff00ff55ff00ff33ff00ff33ff00ff33ff00ff33ff33303330333033303330333033303330
  | 2, 9 => 0xfffffffff0f0f0f0fffffffff0f00000f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3aaaaaaaaaaaaaaaaaa000000aa000000ffffffffffffffff0000ffff0000ffffffffffffffffffffccccccccccccccccaaaabbbbaaaabbbbaaaabbbbaaaabbbbffffffffe0e0e0e0ffffffffe0e0e0e055555555555555555555000055550000
  | 2, 10 => 0x5555555555555555ccccccccccccccccffffffffffffffffffffffffeeeeeeeeffffffffeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffcfafafafafafafafafafafafafafafafafcccfcccfcccfcccfcccfcccfcccfcccfcfcfcfcfcfcfcfcccccccccccccccccffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 2, 11 => 0xff00ff00ff00ff00ff00ff0000000000ffffffff00000000ffffffffffffffffffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffaaaaffffaaaaffffaaaaffffaaaa00000000555555550000000055555555ffccffccffccffcc0000000000000000
  | 2, 12 => 0xfffffffffffffffffafafafafafafafaffffaaaaffffaaaa0000000000000000ffffffffffccffccffffffffffccffcc000000000000000000000000fffffffffff0fff0fff0fff0ff00ff00ff00ff000f000f000f000f000f000f000f000f00ffeeffeeffeeffeeffeeffeeffeeffeeaaaaaaaaaaaaaaaaffffffffffffffff
  | 2, 13 => 0xee00ee00ee00ee00ee00ee00ee00ee00fffff0f0fffff0f0ffff0000ffff0000ffffffffffffaaaaffffffffffffaaaa0303030303030303030303030303030300000000000000003333333333333333ccffccffccffccffccffccffccffccffffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefe
  | 2, 14 => 0xff00ff00aa00aa00ff00ff00aa00aa000f0f00000f0f00000f0f00000f0f0000ffffffffff00ff00ffffffff0000000000330033003300330033003300330033fffffcfcfffffcfcfffffcfcfffffcfcffffffffaaaaaaaaffffffffaaaaaaaaff00ff00ff00ff00cc00cc00cc00cc00fffffffffafafafafffffffffafafafa
  | 2, 15 => 0xfffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f0000000550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaaffffffffffffffffffaaffaaffaaffaa
  | 3, 0 => 0xfff0fff0fff0fff00000000000000000ffffffffffffffffffccffccffccffccffffffff00ff00ffffffffff00ff00ffaaffaaffaaffaaffaaffaaffaaffaaffffccffccffccffccccccccccccccccccfffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00ff00005555000055550000555500005555
  | 3, 1 => 0xfffffffffcfcfcfcfffffffffcfcfcfcffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeeff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f011111111111111111111111111111111fff0fff0fff0fff0f0f0f0f0f0f0f0f0fffffff0fffffff0fffffff0fffffff0
  | 3, 2 => 0xffffffffffffffffffffff00ffffff00fffafffafffafffafffafffafffafffafffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fc00fc00fc00fc00fc00fc00fc00fc00fffffffffffffffff000f000f000f000fcfcfcfcfcfcfcfc0000000000000000fffffffffffffffffff0fff0fff0fff0
  | 3, 3 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffcccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x803038180aa040180802005
  | 6, 0, 0 => 0x1032230108842c0002040040110015800040187c300a02b00008030383c3c056000103a03010040ac0002070061b050158001a0181c040102b0000819018602e056000102c150a0280ac000200c1c1305015800120200c041102b0000810018081e05600010060e010340ac000200c0e02060158000b0200c040104300008030102812086
  | 6, 0, 1 => 0x104607010285cc000200c5a020081580004018b0040102b000080303808142b60002c08030700814c000581006070103d8000403808542002b0000803010a852056000100e010f0800ac000200c021e1481580004018081e05043000080301028500560001004011009c0ac000200c040a10899800040181c042502b00048040180802056
  | 6, 0, 2 => 0x10060e010040ac000200c3e3905015800040180814051c30006e0401808020560000c0e010f0c00ac00020646c0701029800040181c043502b00016040c88c683360002c08070100440c00058100602008a58000401808023202b00008311186c14056000400602008c00ac00020080220028218000b0200c0e0217b00008030700822056
  | 6, 0, 3 => 0x101c02050800ac000901006010f01580004038081e2002b00008030103c520560001032230d9000ac000200c7e020081580004018f8040a02b0000803010f4020560002c06070100460c0001808023002821800040187c360a02b0000810018082205600010323c010280ac000200c0e021d8158740401808020504380008161186014056
  | 6, 0, 4 => 0x1240607010040ac00020584639050158000411920040a02b0000803038088e0560002c24040180802c00058100607010458000401004522002b0000803038088c0560001006020881410c000181c0445008158000401910040102b000080303860020560001006020089c0ac0002058061805015800040181c860102b00008420380802416
  | 6, 0, 5 => 0xdc16040180802c000200ca20200815800040c88c0e0602b0000803010040a5060004808030103c0ac000200c0e4f008158000701004403002b0000602008a460056000102c230d8280ac0002064461b27015800042687c720a02b000080303930020560000c1c02050c00ac0002064461b0512d800042500c040a02b00006070103c60056
  | 6, 0, 6 => 0x100607011640ac000201c040a2c0158001202008022002b00008030115c14056000102003010a80ac000201c041110015800040800c021e02b00008030104452056000100607011580ac002a810060200815800040800c300102b000065403808020560004808030d8040ac00020640e020514d800040181c720102b000a4030380802056
  | 6, 0, 7 => 0x10c007010280ac000200c021e02821800040c88c301702b000be0401808140560001032231a0cc0ac00058102003010058000403808022002b00008030397802056000100607010bc0ac000200cba0205015800040c88c040a003000085c0180814056000100607150780ac000200c04012d815800040c88c040a2d300008030386c02056
  | 6, 0, 8 => 0x20640602050018000401808020510b00008651181c040a6000100607320040ac000200c0e14008158000401808020531b00016040181c042a60002c0803038043cc000200c042a028218000303808223002b000086203808c2056
  | 7, 0, 0 => 0x1c40810018081405700010322301028b60570002c0819118087a0a700010322301028e00570002c082303808026c7000640e02050806005700010326f03808c205700010326e01028526d7000480819018080205700090082301028d8057000640602050a46005700010320721828d6057000103223011a80a08700010d20701028d0057000103223338283c0870001032661180814057
  | 7, 0, 1 => 0x64460700878600570004808191180814797001e0080303808140570000c0e02051b0600570002c0819118fc040a7000104603038043c0570001046770102852057001d8322303808140570001032750a8283c05700010c42303808e80570002c08191181c046a7000640e0222828d605700048081c018081405700010326701028d6087001cc080303808020570001032720102852057
  | 7, 0, 2 => 0x103223039f81405700010060701004d60570002c24040c88c141e700010d223038080205700010467d038081405700010460a0f0a4d805700010e40701028d80570001032030393c140570001032230f8e414057000480819118084405700010f802051b00a087000104603038085405700010f42303808f626700010dc0701028d86d7000dc0819118080205700010f4030380814267
  | 7, 0, 3 => 0x2c08161181c040a700010322333808142170001104230f8e4140570002c08190808c040a70001032230d8286405700010322303808e88170002c24040c808146b70002c0819118081480700010040a149acd8057000103203010280a5070002c087c03808146c7000102c23010280a087000640e02009ac60057000103210018081a0570001032751186c1405700010322303808fe057
  | 7, 0, 4 => 0x102003038080205700064a42303808f605700010462c01028d8057000103223218280a087002140819118081405700064a4030380814057000dc16040c80c040a70001020160180814057000480803010280a26700010326e03808446d700010324d038081a057000100e1f01028400570001032032880814057001c40803038283c05700048088401808140570001106030380802057
  | 7, 0, 5 => 0x2c08191181c860a7000103223010280a8d700010380303808140570008c0e02351b060057000644602228280a087000103210268081405700011180701028d8057000644602068a46005700011162303808020570001032070102914057000103223010291205700010462d01028d805700010460701220d80570004808190186c14057000103287010290c057000103203038e414057
  | 7, 0, 6 => 0x103223038084405700011040303808020570004808194980814057000103210018601405700000080303808220560002c3223038088a0a70001032070102924057000103223038081479700011220701028400570006406540380814057000103203038343c0570001122030102852057002400803038081405700010f423038081409700010328f038081405700010468e01028d8057
  | 7, 0, 7 => 0x10460701100d805700010320701034d00570002c08193a854040a70000024040180802056000103210018283c0570001032230393c1a057000112a191180814057000644602008c00a087000104603010040a087000103202051ac0a08700010f423038081a2670001032230f86c140570008c0e02069b060057001884607010286005700154081901808140570001032940102852057
  | 7, 0, 8 => 0x2c082301028526c700048081901028400570002c08191181c680a7000108403038080205700010469b0102934057000104602051b0640570002c3223038080230700011280701028d805700090081911a641405700010322347008e80570002c08230181c04017000103223010280a6370002c081903808146b7000103223010280a9870001032970380814057000112c191180814057
  | 7, 0, 9 => 0x48080301028d805700010322303a881405700064a423038081a0570001032a11180814057001c40803010280a08700064dc0701028606d7000dc16040c88c040d70001032030386c140570001032030380940057000103223038093e057000dc081911a78040a70001032231619014057002740819118283c057000100607010280a26700010324d038283c0570006446070102938057
  | 7, 0, 10 => 0x1046070103cd8057000102c23038094e05700010f80701004d8057000103223010294c0570008cee0701028600570002ce2040181c040a7000114a230380814057000104642038081426700010322303829480570001032a33900814057000480819118043c0570004808191186c1a05700064460a0f0a46005700274081901028d6057000103223038e41a05700010320701044d6057
  | 7, 0, 11 => 0x10460e01028d80570001032030380954057000102c230380802057000103203010340a087000103293160081405700010f423038283c267000dc082301028d80570008c0e0a0f1b060057000104607012a4d805700010327c03808d40570001032101180802057000103293038081405700048081901004d6057000103207010295005700064040a149ac6005700010320301028b6057
  | 7, 0, 12 => 0x115c03038081405700064462d0102860057000100607010280aad700010322301028426d7000103203039781405700010327556008140570002c08190181c040d700010f40701028d626700010327c038081a05700010320705078d00570002c081911808140870001c040a359b06005700064462c010286005700010322303850800570001032a3118081405700010320701029566d7
  | 7, 0, 13 => 0x104607010296205700064dc1a03808146d70002c08190800c040a7000480823011a8d805700011041c1180814057000104677038088c0570001032105800814057000103223038095e05700064468e010286005700010320701028400570001032230390c02057000480831118081405700010327203808540570000c0e1f0102860057000103203010285205700010320727828d6057
  | 7, 0, 14 => 0x103223010297005700048082301034d8057000103207010296e05700048086211808140570008c347703808140570001032b60380814057000104607011ecd80570004808195a808140570001032230386c1a05700010322303ad01405700010060701028d8057002cc08191186c14057000103223038096405700010324d010280a087000dc16040c88c141e70006446070111402057
  | 7, 0, 15 => 0x1032235e80814057000117823038081405700064460701029760570006528070102860057000dc16040c88c680a70001032ba03808140570004808190d828d605700064460701100600570001032071c828d60570002d3a040c88c040a70002c08191181c041170002c08192681c040a700064a40701028d6057002e408191180814057000dc16040c808146b70024406070102860057
  | 7, 1, 0 => 0x64461a168081405700010327c038283c05700010f423010284c087000103223011a852057000103203038084405700010320706878d60570008c040a360c00a087000dc081911808660570001032230e80814057000103223038097e0570002c24040c88c040170002c32230102852307000104602008a4d80570001108030700814057000103203050780a087002f808030380814057
  | 7, 1, 1 => 0x104607011a8d80570002c08191181c9e0a7000104603038081e057001c408030380802057000103203010280a6370001006070102986057000103202051a00a08700011842303808140570001046021e828d80570002c460701028d830700010622303808140570001032c1018081405700048081937008146d700010322303b0014057000103223278280a0870002c08190181c141e7
  | 7, 1, 2 => 0x10460307008140570001032b5038081405700010322303a803c057000dc3223010286005700010322303990f60570001094191180814057000644607012a460057000103203039901405700010463f01028d80570002c08190380814687000103203038501405700010f802050a4d80570004808233b808140570001032c5038283c05700010322303809880570006446070103c60057
  | 7, 1, 3 => 0x480802051acd8057000108403038081426700010460205200d805700011942303808140570032408191180814217000103203010280a2170001032070d828d605700010320701280d605700010320701320d60570001032231c8280a0870001006070131c14057000102c23010285205700064a423010280a08700048082305078d805700064460e01028600570031808190180814057
  | 7, 1, 4 => 0x10329303808f605700010322303aa83c05700010322321828520570001032100180802057000103223068780a08700010322301338520570004808030f8081405700208461f0102860057000103223038099a0570002c24040c88c360a700010dc7703808146d70002c08191181c720a7000119823038081405700010202301028d80570001006cb03808020570002c32521181c040a7
  | 7, 1, 5 => 0x3480819118081405700010324d0380802057000103207688081405700010324d038e41405700010460721828d805700011a02303808140570002c0819018081408700010327c010280a087000103207012a8d605700010326e03808146d7000644607011ec600570002c08191181c1a1e7000103202069ac0a0870006446022282852057000100e0205080d0057000119e030380814057
  | 7, 1, 6 => 0x1046030100452057000103202050a4d605700048081911808800570008c0e0222828d805700010322301029a605700010466701028d80870002c08193e01c040a70001046770380814057000480891018081405700010326e16808146d70002c0803038080205700010d20701004d6057000103223010340a6370002c0819038081a6b700064461a0380952057000100607010280a097
  | 7, 1, 7 => 0x1032230d8280a087000103223012800a087000103203038082e057001c408930380814057002cc08195600814057000104677168081405700010322303808e8d57000100607010340a2670001032c5010280a087000644602008a460057000103223039901a057000110803038081a0570004808194a008140570001046070100440057000103223038501a05700010460701005a8057
  | 7, 1, 8 => 0x10f42303808022670002c08191181c04a07000102c2303850140570006446021e82860057000102003010280a2670008c0e02009b0600570001032030380854057000103223010340a217001e8a42303808142670001108100180814057000100e02051acd80570002c08196281c040a700010ea1501028d80570001108030384c14057000103203038043c05700010322303809ac057
  | 7, 1, 9 => 0x10322303b601405700010320701004d0057000103293038081a0570006434030380814057000103223013380a63700010f80701029a8057001c4080301028520570002c08193308c040a7000644607011a8600570002c240411808146c70001032230393c020570001032026b828d605700010328c038081405700010060707008140570002c08191181c360a70001032230380910057
  | 7, 1, 10 => 0x10320701088d605700010460701029c205700010060770008140570001006df038081405700010322303809bc05700048081911809520570001032dd038081405700010320a0f1ac0a08700010321d018081405700011b8030380814057000480819118081e057000103223038883c05700011b623038081405700010460701029b4057001c4080701028400570001032d90380814057
  | 7, 1, 11 => 0x103203010345205700064a4230380802057000dc16040c88c040170006446020520060057001e016040181c040a700010322303809ca057001f00e02051b0600570002c08191181c04aa70001122030380814057000103223050780a6370002c0819038283c6b700010322301029c80570038c080303808140570002c0819118081a08700010467d010280a08700010320701029c4057
  | 7, 1, 12 => 0x1032750a85014057003a4081911808140570002c08191180814297003180819118283c05700010322303809d00570005846070102860057000100607050780a267000103202051ac0a63700000081001808020560004808191186c02057000100607011a8d80570001032070103440057000103223038e40205700010461f01029ce057000642023010286005700011cc0701028d8057
  | 7, 1, 13 => 0x48081911808f60570001046770380952057000103203010040a08700010322303829da05700318081901028d605700010460701029d8057000103223050780a217003ac0803038080205700010324d0380954057000103210010284005700010060701034d8057000104602051b00a08700010320732028d60570001032070a028d605700010322303829d405700010326e03809526d7
  | 7, 1, 14 => 0x100607010280af17000dc0819118081405700010326e0380814f0700064461a038081a05700064466701028600870002c08190181c0401700010327c038080205700010324d0102852057000103293038283c05700010200301028d80570009008190180814057000103202051ac0a217000103210118082e0570001032ef03808140570001032ee03808140570002c082303808146c7
  | 7, 1, 15 => 0x10320705078400570002c08191181c0422700010320305078520570008c0607010046005700010322303808b205700064ea150102860057000000803038085405600274082301028d805700010460701044d8057000109a0701028d80570002c0819118283c087001e008f21181c040a7000103202050804e0570001020230f80814057000000803038043c056000103223010880a087
  | 7, 2, 0 => 0x110803010280a0870001032230a0280a08700011f22303808140570001006077c0081405700010322303809ee0570001032237b0081405700010f423010285226700010322303809ea0570001006077a0081405700048082301004d80570008c040a149b06005700010ee03038081405700048081911808144b7003cc08193701c040a70002c081901028d60870001032230386c02057
  | 7, 2, 1 => 0x103223038a83c0570002c08840181c040a70002c08191181c280a7000480819118089c057000103202050a4d00570001006077d80814057000112203038081e05700010060705078d8057000100602050144c0870002c0819118081463700048081911808d40570002c08960c88c040a7000100607010044005700010322327828520570001032237d00814057000103223320280a087
  | 7, 2, 2 => 0x100e02051a0d8057000103207010a8d60570002c08191181c043370001032031680814057000103223800280a08700010460727828d805700010320700878d60570031816040c88c040a7000103223038e55405700011fe23038080205700010320316008140570002c080303808142670001032fe038081405700010060701029fa05700011f82303808140570002c08191181cc80a7
  | 7, 2, 3 => 0x64340701028d60570004808161180814057000110803038082205700010322382808140570001032231c8285205700048081911c10140570040c080303808020570001046078100814057000103293010280a08700064a4230102852057000103203470081405700010322380808140570002c08191180814217000103294070081405700048087c01028d8057000900819118081a057
  | 7, 2, 4 => 0x103203038088005700010460735078d80570004808230d828d805700010322303808144b70001046071c828d80570001032230687852057000103272038081a05700148460701028d8057000dc160411808146c700010326e038081a6d7000120e230380814057000000803010040a0860002c08194981c040a700064060701034600570001032234c8280a0870001033060380814057
  | 7, 2, 5 => 0x10460706878d80570017c0819118081405700010c423038283c0570002c0819018081429700010327c0102852057000100e02351acd80570001032030102864057000103202068a4d60570006446070102a1205700010322303808d4057000104677038081a0570006420030102860057000103202050800a087001c40803038085405700010460701420d80570000016040181c04016
  | 7, 2, 6 => 0x1032c501028520570002c080303808146c70001046070142cd805700010f80701028d8057000900819118283c05700010dc030380802057000100e02069acd805700010c40701028d605700064460701044600570001032230102a14057000649a070102860057000103223008780a0870001046030380822057000100602051b00a0870002c0819038081420700010f4230399014267
  | 7, 2, 7 => 0x64461a010280a087000103203038081e0570043c080303808140570002c08191181c042a700010ee07010280a6d70001032230d828520570001032230128052057000103210118081405700010322303c101405700010322301438140570004808230180802057000103210018082e057000121a0303808140570002c08191181c021e7000103202009ac0a0870043008191180814057
  | 7, 2, 8 => 0x1cc08770380814057000103223038500205700010320307008140570002c32230d01c040a70001020030f8081405700010326e038283c6d7000118a0701028d80570001220230380814057000dc08190180814057000640607050786005700010f49303808142670001032030380952057000103223010040a6370002c081903808026b7000102c23038081405700090081901028d6057
  | 7, 2, 9 => 0x1046070131c020571d0103203010280a08800010060701028d0057000104677038283c0570001032230102a24057000112203038081a057000103223038099c057000dc16040c88c04337000100607010040a2670001006070102a22057001e8460701028602670001046070d828d805700010460701280d805700010322303990020570001108030380802057000103272038283c057
  | 7, 2, 10 => 0x10c423010280a08700064a49303808140570002c082303808d46c70002c0819118081a2970001122100180814057000100713038081405700010ee0701028d60570001104030f808140570001032230103464057000103223010040a21700010320303809ea057000103294038081a0570001032232200814057000104602351b00a087000640e02051a06005700010320a0f0a4d6057
  | 7, 2, 11 => 0x1006070f8283c0570001033170380814057000480819018081a057000103223168283c0570001116030380814057000dc16191180814307000103223820286405700010320303808f6057000102c2303808800570001006078b008140570001032070102a2b147000104607012a8d80570001032930380802057000100e0a0f1acd8057000103223160283c057000104602069b00a087
  | 7, 2, 12 => 0x2c48040c88c040a70001032238e8081405700010328e01028d60570001032030100452057000100607010280b1c700010322d01028d60570046c08198d01c040a700010322303808180570002c08191180802087000104602050a4d80570001032230102812087000103319038081405700010322c01028d60570002c0823038081a6c70002c08621181c040a70046032230380814057
  | 7, 2, 13 => 0x48081926808140570001032150102a3c057000103223039003c0570012432230380814057000640e02069ac6005700010f8030380814057000103272010280a087000112203038283c05700011082303be01405700010326e01028da08700048080303808020570027432230102864057000640602050c00a0870001032070100440057000dc0819118081a0570006446070687860057
  | 7, 2, 14 => 0x2c08193901c040a70001032230380a4205700010320303808d4057000103223050786405700010322301088520570001033200380814057000000803038081e056000104677010280a087000dc081911808140870001032230d8280a217000103203010f4140570002c320303808143070001032230102a3e05700010060701004d8057000480819118082205700064f8070102860057
  | 7, 2, 15 => 0x480819018283c05700010460701088d805700064461a038080205700010322303930140570002c081901028526b70048808191180814057000658a0701028600570000008030700814056000103202051ac640570002c08233b81c040a700010460a0f1b00a0870001032031f808140570034816040c88c040a700010320701100d6057000112607010280a2670002c0819118283c297
  | 7, 3, 0 => 0x124a230380814057000100e02050800a26700010332403808140570001032230383c3c0570001032030102900057000100602050a40a2670001108070102840057000103223918081405700048087a1180814267000103223320285205700011080301028520570001032230a0285205700010321c1186c140570002c0823038283c6c700010040a359b00a0870006446070128060057
  | 7, 3, 1 => 0x1032070102a4e05700010460732028d8057000124c0303808140570002c08030387c040a70001032070103cd60570001046070a028d80570002c0819118b4040a7000103223510285205700048081901028d0057000102c030380814057000dc0819118283c05700010322303aa43c057000104602051b00a6370002c080701028d66c70002c0819118b0040a70001032100180814057
  | 7, 3, 2 => 0xdc0819118d014057000112203010280a08700010320e01028d60570001032930102852057000103202051ae5005700010324d0380814057000103223011d014217000dc081901028d6057000644607012a8600570001032420380814417000640e0a0f1ac6005700318082301028d805700240087a1181c040a7000103207012a4d6057000644602068c00a0870002c081911a38040a7
  | 7, 3, 3 => 0x10320333808140870002c08910181c040a70001032230102a58087000103203220081405700010320303860140570004808191180a56057000103294010280a08700010332a03808140570001104230f8283c057000103203010284e05700010f403038080205700010326e0393c146d70002c3223038081a3070001252030380814057000104602051b00a2170001032030390c14057
  | 7, 3, 4 => 0x4c0080303808140570002c08194a01c040a700011041f01028d6057000100667038080205700010f807011a8d80570001032230382a5e057000900819118080205700011260701028d80570001046770393c140570002c08191181c0440700010332e038081405700000080701004400560001032070102a5a05700010324203808146d700064060701114140570000008030100452056
  | 7, 3, 5 => 0x1032ef010280a08700010f80701034d8057000103207011ecd60570002c082301028d80870001032230102842267004d408030380814057000103334038081405700010ea03038080205700010f4230380814267000103202050a440057000480819118343c0570002c081911808143270001032230380a66057004c8081c11808140570001032239880814057000103223039ec3c057
  | 7, 3, 6 => 0x100e0205080d80570001270230380802057000103223008785205700010327203808020570002c24040c80c040a7000100602050a4d80570004808193e00814057000103210118081a05700010320701028d005700010327526808140570001046070102a6e05700010326e03808026d700048081901034d60570001032070102a6c057000640607010046005700010f4231600814267
  | 7, 3, 7 => 0x6446070108860057000644602228f414057000103202008a4d60570002c08191181c040f700010467703808020570004808191182a7805700064460a0f0c00a0870001046070102a762670001032239d0280a0870001046070102a72057000103223510280a637000103223010280a5070001032231693c14057000102c23038081a05700010329403808220570001006070102934057
  | 7, 3, 8 => 0x104607010a8d805700048081911809400570001032230390c1a0570001032100a80814057001243203038081405700064461a0102852057000dc16040c88c040a70002c3223038283c30700064040a358c00a0870001006079f00814057000102016118081405700010460700878d805700048081962808140570002c08191181c04a97000104602051b27a0570001032231f90c14057
  | 7, 3, 9 => 0x644607011141a0570040c481911808140570001032231f8283c0570001032021e828d6057000644602050c00a6370002c320701028d63070001032070102a820570001032230382a800570001032930399014057000100e02009acd8057004fc322303808140570001032230380a1005700010322303808142b700064a4231600814057000103223039a83c0570002c081911838040a7
  | 7, 3, 10 => 0x15408191180814057000104602350a4d8057000103203039301405700318322301028600570002c08821187c040a7000103203010280a087000103210118601405700010323f01028d60570000c0e02050c00a26700010322303d0c14057000110416118081405700210060701028600570001032070102a840570008c340701028d8057000103207011a8d6057000e808030380802057
  | 7, 3, 11 => 0x112203038080205700010320205200d60570002c08191181c042f70002c24040c88c040d7000104602068a4d805700010322303808e944700010c4230102852057000102c23038283c0570002c08191181c047b70002c08190181c040a700010327c0380814057000103210118283c057000480819118095405700048081905078d6057000103223052003c05700010f80705078d8057
  | 7, 3, 12 => 0x524081911808140570001032230380a900570001006070102a8e0570001032940380802057000102c0701028d60570001032230380a8c05700010ea160a80814057000652607010286005700011044d0f80814057000128a030380802057000102023018080205700010321001028d6057000100607010040a417000103275118e41405700010322301029e00870001032230382a78057
  | 7, 3, 13 => 0x100607010040a6d70002c32230102860087000103223a700814057000104602009b00a087001c40803038081a0570002c08198301c040a70000006070100460056002740819018081405700010320303808220570001032030380a9a0570001046070102a98ad70002c081911808022970001032230393d52057000100607a58080205700010322301004640570001032230380a94057
  | 7, 3, 14 => 0x53c08191180814057
  | 8, 0, 0 => 0x206447520380814058020640607010280a26800010320705078d60570221032030380814058000103223010340a0878181032230384c140583881032230380802058020644751010280a088020644607010280b44802066a02303808140580206446070102986058818103223038081a05809010322301028640580208c0e0235028d8058020640e02050a4d60580901032230180814058
  | 8, 0, 1 => 0xab010322303808140580206446070102a760580901032230f808140580ca0c46070102860058758103223010280a088aa8103223038081405802064466703808140580206446cb038080205802066a82303808140580001032230102852057021e8322316008140580206446070131c140580208ea60701028d8058021e8322303808140580002c08191181c040d70c88c0e02051ac60058
  | 8, 0, 2 => 0x208c0e02051b00a088020644607010280a0980581032230380814298020644607010280b5880206446070102864058000103203038080205705bac08191181c040a80206446070102aae0580206446023a0290005802064de230102852058020644603038081405802064dc23038081a05800010460701028d80570233c3223038081405802064ea230380814058020640e1301028d6058
  | 8, 0, 3 => 0x20644607010340a2680001032230380844057025683223038283c058022103223038081a0580901032030380814058020644607010280a81841064460701028600580208d360701028d80580206446070102ab205802064468703808140580206446070102a98058000103223050780a08781810320701028d6058021bc460701028d805809011221911808140580581032230380802058
  | 8, 0, 4 => 0x1d01032230380814058000103223010280a6371b810322303808140580002c081903808146b702064ea230380880058090103223010280a6d802568320701028d605802064471a03808140580221032230384c1405802064060701028d805802064dc07010280a6d80206446070102a3c0580002c08191181c141e7000103202051ac0a087090103223a5808140580901032230a80814058
  | 8, 0, 5 => 0x2064dc0701028d605802064460770008140580206446df03808140580581032230384c040a80237032230380814058020640e023a028d6058003180819118081405702064dc23038283c058000100607010280a267388103223010285205800011080303808140570206446070102a2a058020644613010280a08839810326e03808140580206446073a0283c05802064de2303808e8058
  | 8, 0, 6 => 0x20644607011a8d8058020668a23038081405802066a00303808140580257432230380814058020644607010280a4183c02c08191181c040a8818103223010280a088025703223038081405809010322301028d60580224432230380814058020644607ad80814058718103223038081405838810460701028d8058021f0460701028d80580c88ea6070102860058000103223010280a217
  | 8, 0, 7 => 0x20640e02051ac0a26802064460701034d805802064c4230380814058020644607010280a6d8000000803038080205602210320701028d605802064475f0380814058025683223010280a0880901032831180814058090103223038081a05805c0c08191181c040a8020644607050780a2680206446cb01028520585984808191180814058af010322303808140580001032930380814057
  | 8, 0, 8 => 0x2064460701029ce05802064066703808140580c9bc460701028600580206446070102a580580c88c0e02050c00a088000103207010284005705810322303a78040a8000103203010285205705812b4191181c040a80208d960701028d8058b002c08191181c040a8021e8322303808f60580581032f21181c040a8021e8320303808140580002c081911808140877581032230380802058
  | 8, 0, 9 => 0x5810460701028d8058648480819118081405802064460701028d605802064ea230a808140580206446070102ac405805810322303808e80a8000103223038043c057090110419118081405800010060701028d805702064ea03038081405802066c223038081405802064dc23010280a088020644607010280af1802064460701028c205805810322301028520580206446023a0280a088
  | 8, 0, 10 => 0x20644607010280b668020644602050144c088022103223010280a0880206446077c00814058b2810322303808140580206446077a00814058090103223038283c05802064467703808140580206446070102ac8058598103223038081405838810f423038081405802066c623038081405800010320701004d6057020667023038081405805810326e1181c040a8020644607010280b148
  | 8, 0, 11 => 0x104607011a8d80571d01032030380814058090103223a9808140580001032230103452057020640e02051acd80588d8103223038081405805810322303808142683881046030380814058021e83223038081a05802064460701029fa0580581108191181c040a80206420230380814058020644767038081405809010320701028d6058022443223038081e05802064460705078d8058
  | 8, 0, 12 => 0x2064dc230393c140580208c0f3e01028d8058000103223010040a0876481032230380814058020644603038081a05800010460701034d805702064ea23038081a05800010c4230380814057b4810322303808140580221032230380822058022083223038081405881810322303808020580208c0e02051b1340580206447680380814058020644667038081a0580206406070f80814058
  | 8, 0, 13 => 0x90103223010280a088020644607010280af08021bcc4230380814058021d42c230380814058388103223038085405802064464203808140580002c08191181c04017020668a0303808140580206420230180814058020640607010280a4180009008191180814057020644607011a81405802244320303808140587581032230102852058020640f6a01028d60580c88d96070102860058
  | 8, 0, 14 => 0x1032230507852057000103272038081405702208327511808140580584808191181c040a80208c0e02050a4d805802064464d0380814058020640607010280a6d800010326e03808146d7020644602051b00a088021e83223038283c058120103223010280a088000640607010286005775810460701028d805809010326f1180814058020640607a5808140580206406070a80814058
  | 8, 0, 15 => 0x20644607b780814058025b83223010280a0888781032230380814058000103202050a4d60573981032030380814058020661a230380814058b6810322303808140580001046770380814057020644667038283c05805810322303808146c8021e8320701028d605879810322303808140580206446070102ad805802064dc23038080205805864460701028600580206446070102ad6058
  | 8, 1, 0 => 0x206446070102a22058020644613010285205802064060701028d60580221032230380802058020644607015c414058000100e02051acd8057000103223160081405702064ea0701028d6058021a43223038081405802064474b010f414058b8048081911808140580256832c5038081405802064ce0701028d6058020644603038283c05800010460705078d805702064ea23038283c058
  | 8, 1, 1 => 0x2064471303808140580208c0e1301028d8058020644607a58081a05802065060303808140580220832230f8081405802064469b0380814058025cc322303808140580208c0e02051b1a80580001032234700814057020644602050a40a63802064460701028d00580001006070f80814057022443223038081a0580001032231680814057b901032030380814058020644607010040a268
  | 8, 1, 2 => 0x20644602050a6ec05881810460701028d8058090103223658081405800010329403808140570206446070f8283c05802065162303808140580001122030380814057021e83223010280a0880206420030380814058020644607010340a6d800064460701034600578181032230102852058ba81032230380814058020644607010280ad58020650e0701028d60580206446070102ae8058
  | 8, 1, 3 => 0x20640e0205454d605881810322303d2c14058b8010322303808140580220832030380814058020644607010280b1c8020640e1f01028d60580002c0819118081429702066f023038081405802064460709808e8058020644777038081405800010322301028640570256832230102852058020644667010280a088398103223038081a058388103272038081405805810f4191181c040a8
  | 8, 1, 4 => 0x2064f82303808140580002c082303808146c70581032751181c040a80206446023a02852058ab02c08191181c040a802064460701034d60580004808190180814057022443223038283c05802568460701028d8058bc8103223038081405809010322303808020580c88c0e02050a4600580581032233381c040a8020644603010280a088000104602051b00a08702064ea23010280a088
  | 8, 1, 5 => 0x20644607050780a6d80208c0e023a028d8058000dc081911808140570006446070507860057020650623038081a0580206446070a8283c05802064477c0380814058020648403038081405802244320701028d6058020644607bd80814058058480819118081405802064dc23010285205802064460701004d80580c88c0f4b01114140580581032230181c040a80206446070102af4058
  | 8, 1, 6 => 0x1104230f808140570581032238d01c040a8bf01032230380814058020644602050a40a26802064f80701028d8058025f432230380814058398103223038283c0580221032230102852058020640e02051ac0a6d80206407530380814058000640e02051ac60057021b8460701028d8058020640f4b01028d60580001032230700814057020640e1501028d60580206446c50380814058
  | 8, 1, 7 => 0x206446070102b00058000480819118081a057b90103223038283c05802064460705078d60580208c0e02051b00a2680001032030380814057020664c23038081405802210460701028d80580901032230386c140580581032230387c040a80c88c0e130102860058022083223038081a058020642c23038081405839810320701028d60581b82c08191181c040a8025fc32230380814058
  | 8, 1, 8 => 0x20644607016101405802064474b010280a08800010322301004520570581122191181c040a802064de030380814058020644607c180814058020640607010280a088021e832230380802058020640e02051ac0b148b9010320701028d6058024a4322303808140583d064a4230380814058c10103223038081405805810322303808140580206446070102b02058022443223010280a088
  | 8, 1, 9 => 0x103223010f4140570002c32230380814307020670c23038081405800010460701004d805702064ea2303808020580901032235600814058ad0644607010286005805810322303d2c040a805810322303854040a8af02c08191181c040a802064460205014da088980103223038081405802065060701028d60580206446670380802058000644602050c00a087c281032230380814058
  | 8, 1, 10 => 0x2208320701028d6058059cc08191181c040a809010460701028d80580c88c0e023a02860058020644607010280b8780001032231f80814057020644607a880814058020644602050a4d8058022083223038283c0580208c0e02051b00aad800010322303808d4057398103223010280a08805810322303808146d89a8103223038081405802064460303808020580901032230102852058
  | 8, 1, 11 => 0x5dc808191181c040a805810322303808146b8000103210118081405700048081901028d605702066c623010280a0883881032030380814058000103223010290005700010f80701028d80570206446079f008140580206406075800814058b90103223010280a0880262032230380814058020644602051ac0a088021e84607010280a2680c9b846070102860058000480819118283c057
  | 8, 1, 12 => 0x206446070102b140580206406cb038081405802064478903808140581b82c081911808140580581032831181c040a8020644753038283c058020644607010295605809010322309808140580c88c0e02050c00a2680206446ac038081405842064460701028600580208c0607010280a26802210460303808140585f010460701028d8058020650623010280a088000102c230380814057
  | 8, 1, 13 => 0x104603038080205700010320701028d605702064466701028520580581104191181c040a8020644607a580802058090103223010280a2180001032750a808140570206446070102a8e05802064469303808140580c9b8461a0380814058022083223010280a088021e83223010285205802244322303808020588d82c08191181c040a8000103223338081408702066a60701028d6058
  | 8, 1, 14 => 0x2064460701029a805802064460301028520580002c24040c88c040a7020644607c600814058000104602050a4d805702064ea23010285205802064de23038283c058020644607010040a6d809012b4191180814058020644607050780a0880581032030380814058388103223038081a058021a4320701028d6058021e8460701028d805800064460701004600570262c32230380814058
  | 8, 1, 15 => 0x21e8322303808142683c01032230380814058001c4080303808140570c88c0e02051b060058020644607010280a6380208c060701028d8058090103223011d014058021d4460701028d805809010321c1180814058398103223038080205802208324d038081405802064de0701028d6058020640e02051ac0a0880208cce0701028d8058020640e02051acd00580206446070102840058
  | 8, 2, 0 => 0xb0010322303808140580206720230380814058021e83223039901405802065e4230380814058000103203038081a057000103223010280a087020644607010280a2180208c0e0205530d8058058103223a981c040a802064460701004d6058c784808191180814058c701032230380814058020644613470081405802634322303808140580206446cb038081a05809010326e1180814058
  | 8, 2, 1 => 0x581032230380814088480103223038081405802064ea23038501405802064382303808140580208c0e1f01028d805802064de23010280a088021b84677038081405838810320701028d60580001032100180814057058103223038081a0580002c08191181c040a7090103223010280a268388103223038283c05809011081911808140580206446070102aec0580206506230380802058
  | 8, 2, 2 => 0x20640e02051ad0c05802064474b01028520583d06446070102860058c7810322303808140580206406070102852058022083223038080205802064dc2303808140580027408191180814057022083223038e41405800010324d0380814057020644607010280b918021e83293038081405805810326f1181c040a8758103203038081405802064460701088140580224432230102852058
  | 8, 2, 3 => 0xc88c0607010286005839810322301028520580008c0e02051b0600570c9d446070102860058020644607010280a268020644607c9008140580208c0f4b01028d80580208c0e1501028d8058000103203038283c0570c88cce070102860058020644602050a40a6d802065960701028d60580004808191180802057000644602050a46005702064dc23168081405802244460701028d8058
  | 8, 2, 4 => 0x7581032231f8081405839810460701028d80580206406070102840058020644602050a6c405805810320701028d6058020644793038081405800010320701028d005709010322301028d80580206446720380814058388103223010280a088b901032230384c04058990480819118081405802064dc2303808146d8058103223038283c0580208c0e02051b00a6d800010f4230380814267
  | 8, 2, 5 => 0x2065062301028520580208c0e02051acd80580206446cb010280a088000dc16040c88c040a7020644607010880a6d802065fe230380814058c2810320701028d6058020672c230380814058020640e02c2028d6058758103223038081a05802064479503808140580206406070980814058b901032230102852058020644602050a4d6058020644607010280b948059c408191181c040a8
  | 8, 2, 6 => 0x12010322303808140589901032230380814058000103203010280a08702064dc2303809520580220c460701028d80580220832230380954058000103223038343c0570c88c0e1f01028600580581032236581c040a8020655c2303808140588181032030380814058020644607010280aad80208c06070f808140580221032940380814058b9010460701028d80580004808191186c14057
  | 8, 2, 7 => 0x5f01032230380814058758103223038283c058020644694038081405809010f4191180814058488644607010286005802244460303808140580002c08190181c040a702208322301028520580265c32230380814058058103223010280a08800010327c0380814057b9010322303808e805802064460701028d80587581032230390c1405800010320701034d60570256832030380814058
  | 8, 2, 8 => 0x20644607b5008140580c88c0e02050c00a6d802064dc03038081405875810320701028d605802064460701664140580001032230380940057cc010322303808140580221032230700814058090103223338081405802064460705078520580001032c503808140570c88c0f4b010286005802208460701028d8058025b8322303808140580c88c0e150102860058020640607011d014058
  | 8, 2, 9 => 0x48082301028d80570901032751180814058
  | 9, 0, 0 => 0x206506230380814058b90103223038081405802064460701028d60583981032230380814058020644607010280a6d80006446070102860057020644607a5808140580206446070a8081405802244322303808140580206446070f80814058020644603038081405800010460701028d805702064ea23038081405802064466703808140580001032230102852057021e832230380814058
  | 9, 0, 1 => 0x20644607098081405800010320701028d6057000103223038283c05702064460701028520587581032230380814058000103223038081a057058103223038081405800010320303808140570206446cb0380814058388103223038081405802064de230380814058020644607010280a0880001032230380814057020644753038081405800048081911808140570220832230380814058
  | 9, 0, 2 => 0x2064460701028d805809010322303808140580001032230380802057020644607010280a268022103223038081405802064dc230380814058020644607011d0140580002c08191181c040a70256832230380814058000103223010280a0878181032230380814058
  | 10, 0, 0 => 0x1032230380814057
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 67
  | 7 => 76
  | 8 => 76
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf001f801f038fe03f80f0f83e7987fc03f007807efde3c66001bc03ffffffffff0000000000000000000000000007fffffffffe00000000000000003f000000000ffc00007e003f0078078f1e3c66739cbac38e00000000336600000000de01e003f003e000000000000000000
  | 0, 1 => 0xe39c7180000cd9b366000037ee78000000001c7f01e00607c1f38fc718e398cdfcc99326557ff20421c73fffc00019b3000000006f0000000000003ffffffffffffffff871ce38ce64066cd9b355001bf7bfff800000000000000000000001e003f003e000000000000000000
  | 0, 2 => 0x1c001c000cc03300a000366978000000001fff00000007fff0000007e00000e0000fe0003e001e000000fc00001e0078f181ce70eb0ff9c7f9cf80fdfbf7eeee73ffff800fc00f81fffffffffffc1f3cc38e01c003003366c1822000df95e003f003e07ffc07f01e1fffcf3
  | 0, 3 => 0xf00000000038fe0000000f83e00781ffc0ff87f870e1c3998c63453c007e007c0fc000000003ff0001e0000000007ffff800001f07c00000000000000f1e3c78cce0387180000000001f8001fff800000003fff8000000fffff000003fffe00000000000001e00780181ce70e3
  | 0, 4 => 0xf001f801f000fe03f80f0003e79ffff00000000000000000000000038e71c600000000cd98000001b9e003f003e07fffffffffe0000000001fffe003f0003fff00ffc07e071cffffe64066cd9b355001bf7bc007e007c000000000000000001ffffffffff81ffffffffe007fff
  | 0, 5 => 0xe3800000000cd9b366aa0037ef7fff000000000001fffff80003ffc007e007c0e0000fe0003e001e1e003f003e071fc0000001f07c00fffe07e00f00000000000000000071c0000000066cd9b355001bc003ff81ff83f1c07f01fc3c1f06181fffffffff8e03f87fe7e0f831c
  | 0, 6 => 0xf001f801f03ffffffffffffffffffff0000ffff8001fff807fe03f038e01c003003366cd9aa800df94000000000001e3c78f199ce72eb0001c001c000cd9b366aa0037ef07ff03ff07e000000000003e0c33c000000000fffff000003fff801ffffffffff80000000001ffffff
  | 0, 7 => 0xf001f801f038fe03f80f000000078000000001c7f01fc0787c1f38fc007e007c003c00f0030380e1c61ffff0001ff003fff001ff003f00e39c7180000cd9b366aa0037ee00000000001ffffffffffffe00003f0000000003c78f003039ce5c7e00000000000000000000000000
  | 0, 8 => 0xe39c7180c00cd9b366880037ef071c000000000000000000000000000000000003c78f1e330000001e003f003e071fc07f01e1f07cf30fc007e00f00f1e3c78cc0000007fffffffffff8000000007fe000000000000000000000000000000000038e33800198066cd40006cde
  | 0, 9 => 0xfc007e00f000003c7800e700740000e38ce00066cd9b355001b3780007e00000fc000fe0003ff01e01f800fc01e01e3c78f199ce72ebf001fffff00000000000000000078000000001fffffe3c667c1f38c0000000000ffffffffffc000001e0000ffc1ff1fc000fe1ff07c0c
  | 0, 10 => 0xf00000000000f003c00c0e03871871ce38c000066cc00000001bc03c007e007c0ffffffffffffff9e600000000007e0000000000000000001fffe0000fffc000ff003f8180000000001ffffe000000000003c007e007c0e0000000003e00001e003f003e000000000000000000
  | 0, 11 => 0xf0000000003fffffffffff83e7187e003f007800000000007380003c007e00000e3f80fe0303e0f9e7e0000000007ffc0780181fffce30ffe07fe0fc001fc07f0f0001867800fc00f80380fe03f8783e0c3038e00000000336600000000de01fffffffc0001ffffffe00007ffc
  | 0, 12 => 0xfffffffffff8fe03f80f0f83e79f800fc00f81fff01ffff87fff3fc0007fffffffffff000003fffe001f800fc01e01e3c000001ce72000ffe07fe0fc0000000000000000071c0000001fe6cc000007ffbc000007fff80000000cd98000001b800000003fffe0000001ffff8003
  | 0, 13 => 0xe39ffffccbfcd9bfffaafff7ff7fffffffffff8001fff807fe03f00007fff800000000000000000000003ffffff800007ffffe0000fffffe0001ffc0fffc000ff003f81871cffffffe066cdfffff801bffffff80007fffffff0003fffffe07fffc00000001fff800000007f00
  | 0, 14 => 0xfffe0000003f000000000ffc00000000000001ffffffffff80003ffc007ffffc0fff80ffffc3fff9ffffffffffff819b366cd54006fde0001fffe003ffffffffffffc07e00000000001f8001fff807fe0003fff8000000ffffffffffffffe001ffc0ffc1f8003300cc1400030c
  | 0, 15 => 0xf00038e6303f3200c9950ffc81087e003f0078078f1e3c667ffffffc000000000fc000000003ff00000003fffffffe0007fffffff80ff0e39c719cc80cd98000000037807ffffffffffffffe000007fffc03ffffe007c000000000000000001fffc0000007ffffffffffffffff
  | 1, 0 => 0xfffff801fff8fffff80fff83ff9f8000000f8007f0000078001f00c3ff81ff83fffffffffffffffffffffc0fc01e7fffff8f199ffffeb0fc1fffe0f3ff1e3fffccfff97ffffffc00f81ffffffc0787ffffcc38e7ffff3200000000000000001e003f003e001980660140006cd2
  | 1, 1 => 0x1fffe0fff0003fff0fffc07e0000e000e0007e01f8070701f3cc3ff81ff83f000000000000000000003fffffffe0007ffe01ff80fcfffe0000003ffffc000000000007fff0000ffe07ffffffff801fffc3ff81ff83f1c07f01fc3c0000001c73ffff99019b37fff54006ffe
  | 1, 2 => 0x1fffe003f0003c7800ffc0747800fc00f81ffffffc0787ffffcfc007e007c0ffffffe03c3fff9e600000fc0007e00078f001ff80e80001fffe003f000000000ffc0007fff03ffffe07ffe03fff801fc3ffffffff800ffffffffc03fffff80003fffffffffffffffffffffff
  | 1, 3 => 0xf1c600e0033f3264c1844ffc81080000000001c7f01fc0787c1f3cc3ff81ff83fffffffffffc1f0619ffffffffff80000000001ce72ebf001fffffff8fe03ffffff83e7f8000fc00f8000001fc07800003cc000000000003c78f1e3300000001ffc0ffc1f80000000000000000
  | 1, 4 => 0xcc000000000360007ff03ff07e380fe0000003e0c03fff8000000fff80000003fff801e07ff003e07e1c3870060318d10f001f801f03ffe03ffff0fffe7987ff03ff07e078f1e3c66739cbafc007e007c0fffff000003e0f801e38c0000007e64c800001ff9000
  | 1, 5 => 0xf1c638e6337f0000c9900ffc0107800ffff001fff01fff807fff3f00007ffffff000000000000000000003f000007e0007ffe01f000f0000000000000fffc000ff003f81871ce000e00066cd98050001bf4838e71c673200000cd98000001b9ffffffffff81fff8001fe007fff
  | 1, 6 => 0xfffe0001f000fffc000f0003f818000ff8c001f8001ff3007fe03f00007e00000fc000fffc03ff01e01f800fc01e01e3c7fffffce72fff001fffff03fffffffffffffe7ff8e3000019bf993264caaffe40840007ffff3200000fffea80001fc000000000070000000001f00000
  | 1, 7 => 0xe39c719cc80ffff366ff003fef8000fffffffffffffffff80003ffc01fe01fc1fff81fe07c7e3f9e61c700000007ffff800001ffef00ffffffffffc0000000000ffff800000ffffffff8001fff807fe03fc3ff81ff83fffffffffffc0000001ffc0fc01e0e03f80f0180f8308
  | 1, 8 => 0xfffe00000000f1e000000e7390007ff03ff07fffffffffffffffffc00071c6000fc000cd9803ff01b81ff3ffff9f019b366cd54006fde0001f81ff0c000003873300000a7fff0000001ffffe00000001bc003ff81ff83ffc07f01fc3fff06181f800ffc1f81e3c78ff9fce72ef
  | 1, 9 => 0xfffffffe0f3ffffffffccffffff87ffe3ffe7e066cd9b355001bf7838e71fff3f03366cdfebc00dfbdff800000007fffc000001fffe00ffc1ffe1ff38ffe3ff8fcff3f7d87fc0000001ffefc000007fffc03fffffffffffffffffffffe0f9e61c70000399019b3000154006f02
  | 1, 10 => 0xf0000001f000fe03c00f0e03e71871cffffe64066cd9b355001bf783fe71fe73e000000000000000000003fffc00000007ffe000000fc0ffe07fe0fc0000000000fffffff800fc00f81ffffffffffffffffc0007fff80000000fdf8039c01f9fffc000066fffff8000abffff01
  | 1, 11 => 0xffc000000038ffe000000ff3f00071ce38ce64066cdfffff801bffc0007fff800fc000cd9803ff01b9fffff000007ffffff0001fffff0fffe0000003ffffc00000ffc00078e3ffffffe01933fffff80043fc0007fff8cdfc000fffd57ff01fa1f800fc01e01ffff8f1ffce7feb
  | 1, 12 => 0x7fe0fc0000007f0f0000060000fffff81f8001ffff87fe03fc38e71c67ff03366cd9bfc00dfbe1ffc0ffc1f8e00000fe000f800cfffe0000003ffffffffff0000007fff0000e6407ffe00055001fc080007ffffff00000fffc000001f9fffc0fc01e01e3c78f199ce72eb
  | 1, 13 => 0x1f800003f000000000ffc0000000e3fc001f8001fbf007fe03f3c0ffe07fc3fc0000e1c006300280003ffffe0000007fffe00000fffffffffffffffffffffff000000781ffc0ff87f870e000000c63403c007e007c0ffffffffffc00d9a5e38c0000007e64c9932abff9000
  | 1, 14 => 0xfffc719cfc0cdff366af0037ef7800fc00f81c7ffffc07ffc1ffcc38e71c673203366cd9aa800dfbdfffc00000071fc0000001f07c00fffe0001fffffffffffffffffff80000000001ffffe000007fffc03fff81f803c000000000000000000003fffc0000000000000000000
  | 1, 15 => 0xfc00000003ff1e000000fff9000000fff0001f8001ffc007fe03e00007ffffff000000000000001fffffc0000007f9b3000001ffef00f001f8000038fe03f8000f83e787800fc00f81fff0ffc3f9fc7f7dffff8000000fffff0003fffffe061ff000000001fbf000001ce7f00
  | 2, 0 => 0xfe380000003fff9800000ffff8000000000001f8001fff807fe03f3c007e007c0fff99fe67d7fff9e61ffc0ffc1f81e3c78f199cff3ef0fc007e00f3ffffffffffe73975ffff000000007efc00000739fc03c007e007c0fc000fffc03e001e01f8000000001e3c000001ce7200
  | 2, 1 => 0xfffe07e00f3fffffffffffffff5f800fc00f80078f1e3c66701c38ffffffff800fc000fffc03ff01f9e003f003e07ffffffffffc070e30e39ff19fc80cd9bfe6fa0037ff87ff03ff07e000f003c060380823ffffffffff00000000003ff01f81c73ffffff819b366cd54006fde
  | 2, 2 => 0x1fffe003f0003f8000ffc07878000000001c7f01fc0787c1f003ffffffffff03fff0003fc00fe07fffc0003ff80000000000000000ffc007e00f38ffe3c78ccff3f75f800fc00f80066cd9b355001b34800000007ff000000003fc000007fffc00001ffffff80001fffff00
  | 2, 3 => 0xff807f80f8001f807e0e07018607ff000007e000fe000078000c00000700070003f7efdfbbb80f9e7fffffffc00000000000000000000001fffe003ffffffffffffffff80000000001f8001fff807fe03f00007fff800fc000ffffffff01fe00000000007fffffffffe007f03
  | 2, 4 => 0xfffe0001ffc0fffc00000003f80071c0000001ffffe00000001bc03fff8000000ffc78000003ffe40000038e30007e0007ffe01ff80dcf001f801f038fe03f80f0fffffff800fc00f81fffffffffffc003c038e7ffffff03366cd9aa800dffe0003ffffe1fe0007ffe67ff80fc
  | 2, 5 => 0xf03ff81ff0ff0e1c387330000000000ffff001f8001fff807fe0003fff800000003fff0003fc00fe0000000000000e03f80fe1e0f830c0e39c001c000cd9b366aa0037e90000ffff001f8001fff800000373fffffff800fffff000003fffe01e003f003e001fc00001e0007c03
  | 2, 6 => 0x1ffffffc0fffffffff003fffffff000007807ffe00066001fc0fc000000000fffffffffffe0f80000000fc0007e0007ffe01ff80e8f1c63800303f3264c8050ffc810fffffc00f81fffffffffffffffcfc007e007c0e3f80ffffffe0f9fffffffffc007fffffffffffffffc
  | 2, 7 => 0x3ffffffffff18c68a07e0ffffffe078f1ffffff39cbffc007e007c000000fe03c00001e7e003f003e07e1c3870e66300c100000000000000003fffff00007f800003f000000001e3c0073803a03fffffffff0007ffffffc0007fe00000000007ffff800001ff8000
  | 2, 8 => 0xfffe00000000cd980000000378078e31c73001f993264c807fe40803f001f803cffc78f1e333ffe5d61c738e3399000000000000000000ffe07e00fc0f1ffc78cfe739f5ffff1c73ffe07ffe64cff801fc8fffffe07fff03fff0e1ffc00fe2fe003f03fe07e1c0070e60318c14
  | 2, 9 => 0xf001f801f03fffffffffff83e007800fc0ff87c7f01fc3f9fc1f3dc38e71c673200000000000000001ffffffffff800007ffffe0000ffffffffffffc0f1e3c78cce73975871cff8ffe6066cd9f3dd801bf780007000700fffffffffff80f9e7e38c71cc66fe64c800001ff9000
  | 2, 10 => 0x3f3264c9955ffc81087e003f0079ffffffffffffffffc3fe71fe73efffffffffff9cffffff83fffffe7fffc7ffff9fffefffe39ff19fcb8ff9bfe6faf83fff87e0fff0079c78f1ffc667f9cbefff07ff87fc03c78f1e3339ce5d61c738e33997f9b366cd55ffefde
  | 2, 11 => 0x1fffe003f0003fff0000000000000000001fffffffffffffffffffffffff32ffffffffeabfffffdfffffffffffffffe6cd55ffffdeffffffffffc0fdfbf7eeee73fffffffe38ce65fffff9b3557ffff7bc718e398cd00000000003ff20421f83fffc1e00000000000000000
  | 2, 12 => 0xfffffffffff8ff9bfe6faf83fffffffe38ce64000000000000000003f07fff83cfffffffffffffe5fe000000000000000000001fffffff001fffff03f0003fff00ffc07e000003ff0003800003f8003e00303fe7ffff3efff7effffbbfffffe1c738e33997ffffffffffffffff
  | 2, 13 => 0x1c7f800000003f7e00e7007e7ffffc00f81ffffe000007fffc03ffff1c6732fffffffffffffffbc007c003c018e003800e0601810400000000003f0e1c3873318c68a7fff03f0ffe07fffe3c7ff39ffaffffffffffffffffffffffff01f9fff3fff3ff71fff7ffdfdfe7fff
  | 2, 14 => 0x1c718003f0003fff0000006e07ff0000000380fe0000003e0c000007fff800ffffffffffc000001e07c0003e1801c3800066000d00ffffffe1ff3fffffff8fcfffffd871ce38ce65ffffffffff801bf780007fff80000000f1e0039c01d1fc73fe33f97fffffffffff07fff
  | 2, 15 => 0xffffff19fcbffffffe6fafffffffffffffffffffffffffff801bf7bffffffffffffffff1e333ffffd7fffffffffff1ffc7ff1f9fe7efbfffffffffff8fe0000000f83e0078e3000019a019320002a800400438e7ffff32fffffffffffffdffdffffffffffff9b37fff55ffeffe
  | 3, 0 => 0xf001fffff0000000000000000007ffffffffffff8f1fffe67ffcbfffff80007ffffffffffffc00fe07ffff8e33ff81fffe6cdfe007fdf0fc1fffe0f00f1e3c78cce739758000fc00001fffffffffffc003c3fff80007ff0000000000000fe06000071cc66800001932aa000021
  | 3, 1 => 0xffc1ffe1ff3ffffffffffff3f7dfffffffffffffffffffffffffc03ffff1fe73effffffdfbbbfffffe0003fffc00700007f0001f000f0fffffffffffffffff80f0fffff9f8031c03183f8102040888c60003c007ffffc0e3f80fe03c3e0f9e7ffffffffe07ffffffffe1ffffff
  | 3, 2 => 0xfffffffffffffffffff00fffffe7f1cfffffe5fffcdffffd7ffffffffffe007c0e3f80fe03c3e0f9e7fffff003e0000000000000000000001ffe000380003ff800ff007c7ffffffffffc0001fc0007c003c3ff07ff87fc00000000000000001fffffffffffffc07fffe1fffcff
  | 3, 3 => 0x3ffff1c673203366cd9aa800dfbdfffffffffffffffffffffce72eb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf249f921f538fe03f80f0f83e799ffc67f46f8dfefdebd6677bffffffffffffff92ad5ab57fe52b147124a492a55ffffffffffe8400004492924a003f54a952a00ffd3ae17e027f02f8978f1e3c66739cbac78e208220027366448800a5deb9ffffffffffc956ad5abff2958a3
  | 0, 1 => 0x1e39c7188009cd9b366002977ee79246c906a9c7f01e80607c1f3cf8718e398cdd8c993265575a2042bd77fffd005b9b377ee017beffc00000000001b54a952a006b53ae0f1ce38ce644e6cd9b35514bbf7bfffedb7eab92ad5ab57fe52b001e493f243ea415405501e12058a3
  | 0, 2 => 0x1619c309c409cc8b322a02977ef7b6d4925401fff54a95007fffd710007e48000e1500fe0003e049e04d809fc0aa25e1478f181ce72eb3ff9cff9df9bfdfbf7eeeef7ffffdb6fedaffffffffffffffd1f3cc78e31c233027366c58a20a5dfbdedb7f6d7ea7ffd57f55e1ffffff
  | 0, 3 => 0xf24890008038fe0150000f83e28681fd80fd076870e1c3998c63453db6fedafd4fffaafeabc3fffffff6d92001007ffffaa5401f47c502b404da05f12f1e3c78cce23871c492924a957ffffffffffa100003fffa492a00fffff54a803fffeb84d8096c0aa25e14785181ce72eb
  | 0, 4 => 0xb2496921f500aa02a80f0002c51ffff4925401255aa000004a5600078e71c620027366cd9800a5dfb9f6dbfb6bfffffffffffffa458a34493fffe003f54abfff00ffd3fe2f5dffffe656e6cddfbd55efbffbedb7f6d7ff92ad5ab57fe40b14776dadb6bff8156ad5abfe0058a3
  | 0, 5 => 0x1e3882088009cd99122002977ae7fff4925401255aa000004a56003c927e487d4e3f80fe03c3e0f9e7e493f243ea71fc07f01e1f07cf3ffffffffffe4ab56ad5ff94ac518f1cc30cc444e6cd9b35514bbd7036d81b782b1c07f01fc3c1f06181b6e4dbe558e03f85fe7e0f830c
  | 0, 6 => 0xf249f921f53bfeabfaaf0fb7fffddb60000ffedfffea957fb5bfd7c78e71c673227366cd9aa8a5dfbc44809240aa25e14785181c672eb1209c101c409cc8b322a02977ef02490125000000000000002e0c33fffa492a00fffff54a803fffeb8edb5b6d5aa000000000017bffff
  | 0, 7 => 0xf249f921f538fe03f80f0d02c51f924fc90fa9c7f01fc0787c1f3cfc927e487d4c3e80fa03c3c0f1c6924bf24015f0aaaff001ff024f01e39c7198889cd9b366aa2977ee66dbdb6f957ffffffffffffe9d70bf012d81544bc78f0a3039ce5d7e491b241aa415405001812058a3
  | 0, 8 => 0x1e39c718cc09cd9b366882977ef0f1c41044004e6cc8910014bbd7224949254abdbefdfbf7fd080001edb7f6d7ea79fc07f01e1f97cf32fc04fe05f12f1e3c78ccc62851fffffffffffffffffffffffffffd124a492800900000000025200002c338e33881399166cd4052efde
  | 0, 9 => 0x2fc04fe05f12f1e3c78cce739758f1ce38ce644e6cd9b35514bbf79124feda800fd52afea803ff4ff8dfa5bfd4be6de3c78f199ef72ebffffffffffe4ab56ad5ff94ac51fdb66ed06f9fffffebd667d1f3cf36dedb7cabfffffffffff5a0001e491292915f1fc02aaa1ff07c50
  | 0, 10 => 0xf248d920d530fa03c00c0f03c718f1ce38c4004e6cd9b30014bbf73fffffffffffffffffffffffffff124a492a55ffffffffffe8400004493fffe00240002ad5009480504492924a957ffffffffffa100003c927e487d4e3f80fe03c3e0f9e7edb7f6d7ea495405501e12958a3
  | 0, 11 => 0xfb6dfdb5ffffffffffffffa3e7997e027f02f8978f1e3c66739cbafc927e48354e3f80fe0303e0f9e7edb5b6d5aa7ffd57a5581ffffff092404940ac001540550f0000007924fc90fa91d5555557849b6ebd7aea492a00b7366448802f7deb976dadb69000156ad5aa000058a0
  | 0, 12 => 0xfffffffffffcff57fd5fffcbe79f924fc90fa9dff55fd5787dbfffc0005b6d5ff6d52afffffdad4ffe5f809fc0be25e3c78f199ce72eb0db606de0ac401540550f0480002f5d4925401feedca95007ffbd71124ffff800b5122efdc02f74ff889252496fffea952a55ffffa75f
  | 0, 13 => 0x5ebbffffccbfddbbfffaafff7ff7ffffffffffffffffffffffffffd124ffff80090000ab54025201400002db6aff8000055abfe0000a3bb6c0001ffc0ab54000ff002c018f1cf7deffe4e6cddfbff94bbffffffa492ffffffff54abfffffebf76d80001000156a800000005800
  | 0, 14 => 0xfffe924a803ffffd52a00ffffae4492924a957ffffffffffa100003db6fffffd4fffaaffffc3ffffffffffffffffdbdfbf7efff7bffffcdb7ffff2afffffffffffffd3fe2249db6f001faa55fff807fe9d73fffedb7eabffffffffffffffeb81b6c0dbc158a03b80ee1e0b830c
  | 0, 15 => 0xe0c238e631363220c9950d6881097e027f02f8978f1e3c6677bdfffdb6a492a00fffaa54a803fffeb88927fffefffea957fffffffa7ff1e39c719cc89cd9b366aa2977ef7fffffffffffffffffffffffffffffffffffff92ad5ab57fe52b147fffd2495007ffffaa5401ffff5c
  | 1, 0 => 0xfb6df921fff8ff57f80fff83e79d9240000fa80550000078001600c12480928006d52a54a801bf4eb9fffdbfd5be7fffffaf599ffffff6fd3fffe5f3ff5ebfffccfffbfffffffdb5fa9ffffffd5787fffffd7aefffff3292244ab56aa529145e493f243ea51dc07701e1707cf3
  | 1, 1 => 0x4493fffe0aff54abfff0fffd3fe1924e490ea8c7e01f8070741f3ce36dc9b7cab92ad5ab57fc1200008927fffefffea957fffffffa7fffffe924a803ffffd52a00d6ac005db60000ffe055aa0007f801600c36d81b782b1c07f01fc3c1a00003c73df7b99139b377ef5452effe
  | 1, 2 => 0x4493fffe003f54abfff00ffd3fe7924fc90fa9dff55fd5787dbffffffffedafd4ffffffeabc3fffffe8925bfd4007ea957af401ffa7fc4493fffe003f54abfff00ffd3fe5db6024affe055aa02aff801600ffffffffa00ffffffffc03fffff80002db6affb6a957ffffed6a7ff
  | 1, 3 => 0xe1c618e213363264c1844d6881080000000000c2a00a8000340914236dc9b7cabffffffffffd1f0618edb5b6d5aa000000000016b7aebf249fdb5fff8fe03fd5fff83e798000b490ba80000154078000028cad0136817c4bc78f1e33308a146092404940000000000000090000
  | 1, 4 => 0x161882088009cc89122002977ae06db036f056380fe03f8783e0c33fffa492a00fffff54a803fffeb9a07f6017405a1c3870460318d14f6dbfffff53ffeabffff0ffffff97fb27ff2feb78fbe3ee7f3dcbafedb7f6d7fffffffffffffe8f9e7c38c2084006c64c881001ad1000
  | 1, 5 => 0xe1c638e633763264c9955d68810fb6dffff401fff55fff807fffff00005b6d5ff00000ab57fc0001468003fb68007ea957ffe01f424f00000000000000000000000000000f1ce184e204e6cd9915014bbf7878e71c673227366cd9aa8a5dfbd76d89243ff8156a8001fe0058a3
  | 1, 6 => 0xbb6c0001f500ab54000f0002c01a249ffbd001faa55ff7007fe9ff1124ffff800fd52afffc03ff4ff85f809fc0be25e3c78f199ce72ebfffffffffffffffffffffffffffd0a2000019a919322042aa1040040005b6d53200000ab56a8000144800120000070a802a0001f02450
  | 1, 7 => 0x1e39c719cc89cd9b366aa2977ef4492b6dabffffffffffffa10028fc93fe49fd5f3f81fe07c7e2f9e7bf7d2495007ffffaa5401ffef5c76dadb6ad500000000000bdffffa249ffff2a9faa55fff807fe9ffe36dc9b7cabffffffffffd1a00001b6c0d94140e03f80f4180f830c
  | 1, 8 => 0xfffe924a8036fbf542800f7bd2406db036f056faafeabf87b7e9d71124f5d6800fd52addb803ff4fb8fff7ffffbf5bdbb77efdd7bffff0001201520c00000285330000007fff4925401ffffea95007fffd7136da5b782bfd57f55fc3fff4eb85f809fe8bfa5e3c78fb9fce72eb
  | 1, 9 => 0xfffffffedf3ffffffffccffffff8fdfe3efe766e6ef9bbd796fbf7878e71e773b27366cddebca5dfbdffb52495007fffd2a5401ffff5cffc9ffe1ff3affe3ff8fcff3f7dbffd4925401ffefca95007fffd73ffffffffffffffffffffffaf9e63c71041399139b322455452ef5e
  | 1, 10 => 0xb2484921f510fa03c00f0e03c71efdffffff776f7efdfbffdefbff8ffe73fe77e02a54a953ba10b1460002db68000000055aa000000a00492024a00000000000002dd3ae7db6fedaffffffffffffffdbfffd124ffff800fd52afffc03ff4ff9fffd249566fffffaa54abffff5d
  | 1, 11 => 0xffc89240803affe152800ff3f2c0f1ce38ce644e6cd9b35514bbf79124ffff800fd52afffc03ff4ff9fffff6d5007ffffff5401fffffcfffe924a803ffffd52a00ffffae50a2b6dabfe0112356aff800428d124ffff8cdfd52afffd57ff4ffa5f809fc0be25e3c78f199ce72eb
  | 1, 12 => 0x4940ac000000550f0000002249ffffba9faa55ffff87fe9ffc78e71c67ff27366cd9bfca5dfbe1b6c0dbc158e03f80fe1e0f830cffffb6dfaafffffffffffd6ac005db60000e64055aa0005500160080005b6d5ff00000ab57fc000147fffdbfd5be6df7ef8f199ef7aeb
  | 1, 13 => 0x4493fb6a003f54abfaa00ffd3fe2249effd001faa55fbf007fe9ff340fec07e83b43870e1ccc631a280002db6aea0000055abe00000a3fffffffffffffffffffffd6ac51e81fd80fd076870e1c3998c63453edb7f6d7fffffffffffffe8f9e7c38c618c44ec64c9932abad1000
  | 1, 14 => 0x1f3dc719cec9cddf366af2977ef7924fc90fa9c7f01fc0787c1f3cd7aef5d6f32b7366cd9aaaf7dfbdfffd24950079feaaa0001f97c50bb6c0001ffdbfffd52aff6b7faf80000000000daa54a950035a9d73fffb7fab7c92ad5a1433252b1479b6ffffe55c956ad5abff2900a0
  | 1, 15 => 0x6fd2924a003ff5e952a00fffbae2249fff5001faa55ffd007fe9ff0000124815400000000000000147fffd2495007ffffaa5401ffff5cf249f9208038fe03f8000f83e787924fc90fa9cff05fc1787c3f7dffffa492a00fffff54a803fffeb87ff104910037fbf2a5401deff5c
  | 2, 0 => 0xfefa924a803fffb952a00ffffae22494925001faa54a95007fe9d73c927e487d4ebf88fe23c3e8f9e65fa49fd4be25e3c78f199cff3efafe56ff57ffffffffffffe73975ffff4925401ffffea95007fffd73edb7f6d7fffffffffffffe8f9e65f8096c0aa25e3c785181ce72eb
  | 2, 1 => 0xffffffffffffffffffffffffffffdb6fedafffb7dfbf7efff91e38ffffffffa00ffffffffc03fffff9f6dbfb6bfffffffffffffe478e31e39ef39fd89cd9bbe6fa2977ff86db036f056300fa03e8783c0821db6b6dab5400000000002f7fffe3c73df7bff939b377effe52efff
  | 2, 2 => 0x4493fffe003f54abfff00ffd3fe7924d800d01c7f01fc0787c1f143ffffffffff92ad5ab57fe52b14776d80003ff8156a8001fe005803ffc8dfe0df3affe3d78ccff3f7dfdb6fedafff6f7efdfbffdc1f3cc00000005ff000000003fc000007fffd249515fffffaa541fffff5c
  | 2, 3 => 0xdb006d80a8301f807e0e07418604920000056000aa000078000000eda736c77e6ff7efdfbbba8f9e7fffffffd004956ad5aa012958a04493fffe003f54abfff00ffd3fe00000000000daa54a950035a9d71124ffff800fd52afffc03ff4ff9124a492a55ffffffffffe840000
  | 2, 4 => 0xbb6c0001ffc0ab54000ff002c01cf9e4104401ffffea950035bbd73fffa492a00fffff54a803fffeb88927efbc007ea957ffe01ffa7dcf249f921f538fe03f80f0f97ffffdb6fedaffffffffffffffd1f3cc78e73ce77627366cd9aa8a5dffe8927fffe41fea957ffe67ffa7fc
  | 2, 5 => 0xd03fb01fa0ed0e1c387331084002249ffff001faa55fff807fe9ff2edb00006ab02ad50003fc00b00000000000000601500540006830c1e39c719cc89cd9b366aa2977ef2249ffff001faa55fff807fe9ff3fffffffa00ffffffffc03fffff9e493f243ea415405501e12058a3
  | 2, 6 => 0x16db57fc00002ad5ff000051ddb600006f8055aa00066001600fedb6d256abfffffffffffe8f8a08927fffc007ea957ffe01ffa7fce1c6386231363264c8850d68810ffffffffffffffffffffffffffffc927e487d4e3f80fe03c3e0f9e7ffffffff55ffffffffffffffffc
  | 2, 7 => 0x892524952afffffffffff4a428a17e0b7fabfe978f1f7efff39cbafc927e487d482a80aa03c240b147a05b602b41da1c3870e66300c10000000000000000000000000000136027f02a897851e3c60739cbac2495b6d5ff00055ab57fc0001479b6d2494007ffffaa5401ffa75c
  | 2, 8 => 0xfffe924a802defdd12200bdffae70e31c73001b193264c806b44081bf4b7fa97cffd7af5eb33ffefff3e7bcf3bddc956ad5abfe0048822fe44fe05fd2f1f7c78cfe73975ddb61452ffe055aa448ff801608eedb48057ff02ad50a17fc00b007a037603f405a1c1070e60318d14
  | 2, 9 => 0xfb6dfdb5ffffffffffffffa3e79f924fc9afafc7f01fc2f9fc1f3cc78e71c673227366cd9aa8a5dfbdffffffffffc956ad5abff2958a3fffffffffff6fbf7efdfff7bd758f1cf38ef664e6cd9f3dd94bbf7aedb7b6d7fffffffffffffa8f9e7c38c71cc66ec64c9932abad1021
  | 2, 10 => 0x1210204080042000017e027f02f8dfaf5ebd6677bdffefff7bff7fffffffffffffbdffffffb7fffffe7fffd7ffff9fffffffe79ff39fdb9ff9bfe6faf97fffb7e0fff02f9d7af1ffc667f9dbefff27ff87fccbef8fbe3f3dcf5d6bd77aeb7997fbb76edd55ffefde
  | 2, 11 => 0x4493fffe003f54abfff00d680504492924a957ffffffffffb5a9d73ffffffff32ffffffffeabfffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebade65fffffbb7557ffff79830861884400000000002522042dfa7fffcbe4942855ab992950a3
  | 2, 12 => 0xfffffffffffdffdfff7fffdffffffffebade65255ab122554a5620bbfdffffdfffffffffffffffeffe00000000000000000000052a75cf6dbfffff53ffeabffff0ffffff8249036f0003805403f8003e0c31ffefffff7efff7effffbbfffffe3c738e339937bb76edd54d6efde
  | 2, 13 => 0x491cff8001b54abf7e00ef53fe7ffffdb5fa9ffffffd5787ffffffffffdf7fbbfffffffffffffffbc006c003c018a003800e0601810400000000000904081020008428a5ff627f0ffe97dfbe3c7ff39ebafffffffffffffffffffffffffffffff3fff3ff77fff7ffdfdfeffff
  | 2, 14 => 0x411e79c003f54abfff006b53ee06db0125000380fe0150003e0c3336dffffcabfffffffffff5a0141205800034180142800066000800ffffffebff3fffffffafcffffffcf9ef3cef77ffffffffffb5bbf79124ffff800d9428fbf403de45d1fefbff7bffffffffffffff6ffff
  | 2, 15 => 0xffffff7bfdbffffffeefaffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffefffbffff7efbfffffffffffcff57fd5fffcbe79d0a2000019a011220002a80040077effffffbbfffffffffffffdffdfffffffffffffffffffffffffff
  | 3, 0 => 0xf6dbfffff524aa02ad5f094ac51fffffffffffffffffffffffffffeedb49257ffffffffffffd08b0077efb8e33ff93dfbe6cdfe52ffdf6fd3fffe5f36f1e3efdccf7b975e492feda957fffffffffffd093c0c9200003540000000000000b0060000514866800001122aa000021
  | 3, 1 => 0xffedfff5fffffffffffffff3f7dffffffffffffffffffffffffffffffff7fef7effffffdfbbbfffffe8927fffc0078a807faa01f924f0fffffffffffffffffffffffffffe003180310320102040888840003db6fffffd4f3f80ff57c3f2f9e7ffffffffea7ffffffffe1ffffff
  | 3, 2 => 0xfffffffffffffffffffffffffffff7dfffffedfffddffffd7ffffffffffedafd4f3fd5fe03c3f2f9e7fffff6d7ea4956ad501e12958a34481ffe0003a54a3ff800ff137c7ffffffffffe7fabfeafffe5f3cfff27ff87fc82ad0ab43f250b147fffffffffffffffffffffffffff
  | 3, 3 => 0x3ffff5d6f32b7bf7cd9aaaf7ffbdfffffffffffffffffffffef7aeb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 410 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 410 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 410 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 410 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 76
  | 7 => 585
  | 8 => 529
  | 9 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xda33356a
  | 6, 0 => 0xdbb9dc2dda2dc1ecd2253d9acb1b3b75c8670d51c4177da0b16e40ecb16b2cc5af32d70caad9e1aba4282f4ca31a00a09b1930ec9a86b5bd97301eae9599685f90b43017908e417a8e7bda5e8e74fd408df7492f8d01cea083772c8d7f240cca7f075b7973cb9e5872982f1b710bb1cd7041ecf56dbe00926c47bdcb6b04e2a16aaff6506a0f681262b1c1a55d07862f5bbaf5365054b51f4ded3da04ce7c78c4a042b6249518e464859225446fb4789462912603ba57d6c39bfbc983773f4863448732531e6dc2431bcaba62e32fa432d332ccb2afad712294a1a8d2711c4d4269fab0c1af83b85181ec81c138e62500a3cfd460653eb08057c543a03ad447e
  | 6, 1 => 0xfef908ecfb9eb0c7f52de24af36e8cebf0dd53f6f09832cbed1933caec2eb978e4c261bfe490b85ae04d03bfdbd89dc3
  | 7, 0 => 0x1cf51ab41cbc460c1bf5e1041b5765041b411cdc1aa030a6195e111b193520121931313f190c0876170a4a6016d9da46165ad6cc15bdb9671561f20e154ba2b415398ceb1499daaf13b0aa69137d159a130fd46b12f4614a126ee6ee12373fbc12344f2212244500120d0f3e116af141111164b510e7aa0c10e7060f10c2f5050d69f8b30cfc52f40c51f0e90bb1a2c40ac65b250a91bd830a6e173a0a4866b609380fd4090035de08c240fe080ed28007f001d1074f5184074862a9072f7f9a0703f3cf06ea8bbd068504fc05f79f4605adbcb605754716056a173204bc783904597f0c0406ef930285c8da025be685021931bd01701e9d00fe0bba00ddacaa
  | 7, 1 => 0x37235dc336e9b4de36c87d1935d2ac59347febe2342ef2dd33a2557d32d9ddf032607e9c321b92e731bcaba63154b12130fdb59830e893b330be6335309f5c533061e1e030166e862f712a4e2f2ce4cc2df7d7e62d3c4e342c9af34c2c76e7bc2b6264c42b26e8c12a9d14172a2b1e1129ef0c8229e3487529d8b8d129cd4a9829689b0729018c1128f9aa7628c747de28a985ec28727a4427658a0526bde4b626aad175268b5817263606932619d54a260419142592bbe824122c4323f4142323d66c0123cab35323ca97f7237cdf7522ee67972277646121fd997521fca9e320d9d26220ae55402095c482200418631ff503dc1fcb55db1f83d1e61f3d62c7
  | 7, 2 => 0x53fc49d052d7e4e852747b55525f0f3151b27c0b51a7b9e051755fe35132e2df50d6549e5091884c4f794c924f3dc68f4f0792e54e8b69174cf7253d4cbfb1264cafc42b4a9105ab49dd75b749a100fa4982a83a497e448c48eba98648d1af4748a074f0487e9e8f484fadc84768ab41472d534d470492d14640145345c7f05644e89d09449cab7f43c02be142cc11f34211d02241dca50e4183e57e4128b8584062af313f565a033e9706b43da1925e3d53b7463c799cf33c1464d73bbfd1513ad276f63abf5c353aa6996f3a7021c33a6e72be3a1361173a12801f399419c3395d73d23926d0fb390fc926390a1faa38cfb0da3881e664376e87fa373c43c5
  | 7, 3 => 0x77e1fdbd77dab3ce75b65fd3758df98c73826e1e736600f47340ec50722f1a6071e9d2a1705096566fea429c6e295eb96e0aa3406d3864836cf2899a6cd6c8606cc2c48c6b71051d6b34f9f16af397156a5b11cf69359b3d687693c667bc2ba9679e9220679d2e7c669befb865a071736534f21a6522b22b64e7d4c5647e4f74643191986401096263e0daa363d7187c638280e962ccf2c462c3733961dfb50661c4ca09607aee0f607a60be6007cc165e5e75555e588f0c5e2af37d5d81b6995d2a089a5d1cc4d15c09abb45be9bf4c5bd210fe5bc1c96e5b839fc65b5bdba759d312405998ce0d58abd5f6583bc269577cac46569d4a9c55601229551bf51d
  | 7, 4 => 0x90d400988ff1716e8f212ce38f0439188ef38f198eec82708ec1da9f8df3f5888deb1aab8da15e9c8d6196138d2a907c8ce575f98cbb457b8c384a368c2801cb8bef4d348aa6c8a88a6c67b389a81592890870db880948ff87e6404787af6dbb868e905286492d6885325e86851dffa6848f9194847892e4846045eb84554d6183bdb7d783bda70983b5fb2483b3d10982b9ab5582af60f18269d182817ed133817774a28159c9f080b062338031dae5800163fe7ff077797fefb15a7f7740317f4cf4837f16c98d7ebd748f7e36f1407e1a41d17d6c15fc7ca1df8b7bfd909a7b7562417b72c8097b4e07a07b3c6fc47b31f1ee7a6c2b387a4fcabb77f3687c
  | 7, 5 => 0xa80d0559a7a9eb0fa6dfbf41a6c8dad4a6b3d68ea67d49c5a6317da9a5b70c88a5a74b17a50c4a0fa4dddfcfa4cde5cda47b80d5a454e127a357bc29a2ed63c6a2d128c4a2410fa2a21bb82fa20951b7a1cdfa4aa1bba7cca13bc272a11191f4a0e07800a06ecb919f347fa69f27e2609ee8402f9e937c8b9e57715f9dede79d9d693aad9c542b6c9c3bf0219be8896a9b69b2ca9ae44e4e9a552cae9a1f04419a1ae87b99eba472999e74a49995b95898ede31198d1428797acbdb197457b0a96a41741966c1a70966738579631d63d95e0fb97956f33f79537d78c9430861d933652cc928f3749927e86e491945fd991890c559181ae309113a2ba90faa972
  | 7, 6 => 0xc3d6a785c32c8b33c31dbbbfc1e4520dc19e8ce4c19e51ccc16ce0f6c1609695c11c134cc07bc497bfc0ef26bf9a88d3bf96f89dbf16cc31bdb05b7abd816734bbc864ccbb4a70cabad1e529ba1b9cc9b94fde4eb8d73c9cb8980e8cb846c6edb840d969b7ae08a2b7a1f54db787051bb777c4cfb7599c14b6b87180b678c9cab5f57ea1b5f12616b5a174f8b3dc40a1b398956eb30c7f63b2de4f3db2754e97b17be717b12b8a76b0a26912b03607c1b01f7f16afcd29d1afc067caaf95b2a8af78d74daf30a67bae68b58cae532b4aadf88a58ad71511cac9565f9ac52b293ac013418ab6b9f0daafb48bcaafa63baaae01827aa5056b2a8faef52a84c7657
  | 7, 7 => 0xe123dac1e11b01c6e1148905e01c9ac7dff0c459dfcc4edcdeea97d0dda7b50cdc730046dbef145fdb8828b0db126aabdb0e39a9dae8fa02da208f12d9bea2ced969bdaed92f797bd8fdc39bd7ef4a94d7a28d68d74fbb92d72631afd6e62819d6ac7b4fd6377cd4d633f60ad53e2f9dd4f9c91cd4a27a0dd31ebaeed28a48fcd25385eed24a3b68d2218c4dd14ba1afd0e77031d02833bacf380029cf1008b0ceaf8706ce143b7dcdea06cecd88a925cd679067cd3d5fe9cd09af41cc7f1d10cae57657ca9be243ca716375c9ebfcccc98c4d42c9544dabc861f688c76de763c763f3e1c6629bd9c639282cc5c2c8f7c55a2346c5321e52c506b13dc45af3f8
  | 7, 8 => 0xfc5978d2fc29c4fafbdf11d5fbb3eaeffb7b65c8faa06856f9b12052f905cab7f8b10098f882ce78f7bd783cf6819ca5f5d73308f5a8419df55976bbf55246cef4a87c20f494a606f48dc47df3e928d1f3c280c9f383f695f2d5091bf22a66b7f176b8b7f0ca90eaf0b3f493f0af8180f0a4b23ff05a6807f05528faef7bc3b0eefdf988ee5c41c7ee587d50ee573222ee4b3756ed7f06a7eca7257eec3446d8ebe9a055ebbf6fd7eb693e5beb5b6847eab87239ea86bbddea5ac554e9d6bf0ce917f60fe8d49d57e835be74e7b50888e5eb0704e574d706e53c10bfe4fd9b43e4cb9d88e490b85ae485ba91e43165f4e3d9d697e38db4d9e1ed1569e13cfe9d
  | 7, 9 => 0xffe094c3ffd52eb8ffc092f1ffa1947eff26c921fde618fefd9364acfc8ae343fc792c06
  | 8, 0 => 0x1b5837d81b23c1681a0a904719d9378518668b021795e897168f19c1165c071915d593211526407d13d5d67113753dcd13741cbf12afea601203cd3d11f56dd810fb98ac0fc3b1df0f8b0a810f3fa5900f0eb80d0e0815b50dcb36fc0d82bce40c773f860c61d3620c0d30c80bfe0a830bb540450b0609310ab35a530a944c7d0a39349c09d68ccf09b19a35098434f409362f25090539cd08f35af2088e2d480833f08107db97c807c4f17b076dbcc5074f5184069910f8068a022605dedabf0542e9eb053879fc052a6dd704d9263804c063540449746d03b7b653039fa6b5036a1861017be39a011ae94c0109c30d00e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x394fb8b438e13390386f3fd6378e462f375cae6736c21e2336b8da2f36a4a3bc367490733665029135758c3a353ad8eb3517af4534f24128346eef69343d60ba32f7a626327bf05331f62cad31cd2cc230f8a76830be63352efa42272eaf12402e4d59812e1d54c32dc2dfc42dbc729b2d85324f2cb507312ca599e42c54b4db2b6a57012b44983c2b1fd4852a709c1529c14690298a64c92946da27286ba29d281f543527b71d742603f20d254a64ef24ebbc02248ae7172456a3632406283b23d66c01237cdf752337f35b22a83ace227957f722628db621d1e5fa21bca95920c162cc209f67771f1de2f31e52e8751dedaf2f1cca14431cb620801c4f9d40
  | 8, 2 => 0x586cdc5d5843cc145709eed657071c3856f6dacc56cab362563eb45255ca6f1f54faa4b654e7127f547a381d5408293353a138d55288adbf5259d3f651755fe35169f3c25146eedb4f47666b4ea4dd984d654bd94d1f0d0a4b8bd0864b7de2204ad6c4c94979bcf248c49ed0479eb2bf475dbbe84732c7a14719203d46710d204601619d45f21165455186bb44fac76444bce07c4328eb0143007ac442b3a25d4273a13c41dca50e41a5e6104127055140fbaa51404f1c0b404bf1993ff68f7c3f2081f13ef803273eaffdf93e95daab3dd5d1c13dd234a33d79f0be3d5b38783d4653de3cecc7523c7335f03c5a87423c4fa8a53b7a38d33a93fdb63a5d6d8d
  | 8, 3 => 0x763fb6b175835276757c98e975799391744b2fc673f5bfea722f1a60716e180b7124643070c409cc709f29e0703826c06ffb47d66ff842d26fe334a96ee24f846ecbe70b6e9f6f316dc9ac696d7021b16bdfc9916b6945db6ab65cf36aa615616992b6f76990f250697b9b7e696c7d4d692997356905f1de686b79bd67fd978d67faecc9670c27f96673a3f36633c4bb658d4dec653f8376650d018564fe0ced640b0b2163e0daa3632cf89862fdb38362e4a82461acaf40619d587e61437d3a6123ef47611f4c9560e2837260800df66068b1075faa0f485f0070025efb95e65d5a6afc5d17cb925cd9d4965ccd19515c4f4d0e5b642e405a718fc258d9d417
  | 8, 4 => 0x93ed392e92e0a5cc92b76c1d924c0e4492271bc39222e77090bdf75290af3f808e6174548dbb17a38d7050208d6196138d217f1f8ca08ee28c564a1f8b313f3787eccaff87d44ae6878bfb7786ca8c4985e9baae85096e75848e7339847d64f5847427a684515c62838f11738335bccb8166b8128147473580f867438065600a805cdfa1800163fe7fe33ba27fd0a08c7fc58d287fb76cb07f4e6f717f4caa8d7f3218677eb1fcf27e1a41d17df89e587d7af2fe7cd1c3137c5b23ec7c5139427bf5a68f7be7163e7ba151157ba115fd7b9511f57b4906297b34b1e67b0689127a7d51517a73dcc578e8b0d578bbf1df789c2ad67761408c76f5200b769239d8
  | 8, 5 => 0xb3030af2b2f317fab1c03c6db1935d20b1835a13b0ba412eb08cb4d5ae42d19aadb40031ad59fbe6ad2b887facd12ef0ac905a35ac03c689aa8f5ebaaa83b7faaa57ed2baa179779a9dcb0daa87d0737a873edcca854886da8249728a7d6ccb2a7b45779a787170ba7451c10a6c36e48a641cd3da6132c8fa493f4f9a46f7ccda4219285a31aba40a1f93924a1b7ccb9a11191f4a0879d3aa0580e3aa02f27be9f665d639ea809f79e937c8b9e6b37349e2ebeaa9d99e6009d7dd3be9d74f3089c2db8489be8037b9af4a6149a6fb15599e605dd99b0d3c29980045f9953801d988a940b98183d3a97ac1cb9971576b396d0746a95a5e4029510fdda94228548
  | 8, 6 => 0xd5785759d56e1b5dd4faffb6d3360f72d2f20251d2ef6187d2cc32a8d292fa8ed12c9509cf3c511ccf2bfc21cee4c0d7cdfdc547cd087d4bccf7257bccaea0ebcbf8a2e1cbf52518cbc2a3a1cb4cccc0caea6e3dcacc134fc88e04d1c8056c20c7b2b977c78ef939c74fc98cc6ff1725c6961c3bc5d12534c5b466f5c56e85b2c4fea445c401c7bcc3c94e1ec397ce49c2f82f95c2838668c24a4dcbc1c961a3c1c2c016c1a17268bffa6377bf932072bf203be4bf043721beaa9bedbe9151c1be46a967be137c31bde04f65bca76cc7bc493651bc1bf5eebbe65413bafd5248ba9d028bb8d96746b8acea46b68da774b5f3d32ab3a73663b398956eb36f1e86
  | 8, 7 => 0xf5e2e823f589f083f50052a3f4d53b27f3f7ad9df3b5d1abf3481209f2d76f2bf2d2750bf284aa95f2721ab8f2355aabf1b3c92ff1714c2bf1585dc2f110d2ecf0fd7c3cf0cb414af0ca0198efced22eed4cb68ced407379ecdca221ec49cb77ebd29a6debbf6fd7eb693e5bea5ac554ea52f08fe9c11186e945017fe917f60fe7919837e7484ecae71ca81ee682d354e5b9d19ce57b7d34e4f1973be42de242e3e7eb29e2b31bb3e2699555e1daa23be11b01c6e10884fde052c65fdfdc66f4df752a01de2301cdddcd7784ddcd5c28dcae7700dbcd82d2db22e5a3da3e4308d9ce1a0cd8a178c2d85ec19bd7202886d70629ebd6d9413cd64c5e49d5a17579
  | 8, 8 => 0xff4ee851ff1600c5fe2600bafdcbb131fdae81a5fd3f6a72fbb07c3ffb7f6cb6fb443382fad91c3efa8ae9a3fa15893bf98822def8213c27f7e6f7f4f7965a78f6b1a46c
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4cd087d4bc2f82f95b2f317faaa179779a31aba409222e7707b9511f5586cdc5d475dbbe83f2081f1343d60ba19d9378515d5932113753dcd0542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4208080000058400000001420400000c410200000640820000000001000000a820000000000020000060081000000000040000000000003200e200001926410000105320800000d19040000300c8202001826410000100430804006400c40000434c82000021880100800c8300800006408040000320122000000042081800c8310808006400440000058c8200001902a100000c830080800c2990401c0614c8300
  | 1 => 0x8a08100000058404000000420400601052000000020080000000484080000014200000000e101000000708000000430404000000c20200000c8102000008288000000250404000028820200320d4200000000b08100000018408000000c20000000541020000001080000004144080000004202000000e1020000009080800000000140000290202000000a10100000800808000000000c000002420000000c8100
  | 2 => 0x428810000010040800641884000036085202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x20345851e382060634107182c5090a0840708101830208305080c101
  | 6, 1 => 0xe3490b0c4c412243c587083c191101841222345870e0418e0220691
  | 6, 2 => 0x1808307241438b2650886
  | 7, 0 => 0x3409220308cf22426901f3c54a9d2c70c9b30681153464c170458a95
  | 7, 1 => 0x5eb93aa1688d2d34b15985054d2a1680b2946811282a693a64c6d125
  | 7, 2 => 0x34d99365088aab40891366a6969a30d10185ca113364c4d164cc0b1a
  | 7, 3 => 0x3454da26e61220306902630e8b202c60b2b5660ca23c05ca066e0c37
  | 7, 4 => 0x3254c32765923a3ce51212a65732186902944553164e550220a803b4
  | 7, 5 => 0x64602203088b1970d0c37400dab750713a05ad8f1e32843a06cb4e16
  | 7, 6 => 0x76b0a96345512a50d1e062acd19a688973640bd4b96cd962056d0c1e
  | 7, 7 => 0x4080b3668d0a9570c8c296a65f1544852bd40ccd953469f1a4059e9a
  | 7, 8 => 0x4480c1d34ace1a3675a982a60d2d6c6121a2a8902c7e4ce95401db02
  | 7, 9 => 0x16e51182c55b1a34dcaac68d90334058a9534596be72d1ba3709cab8
  | 7, 10 => 0x2a78d9a3409f2c7cdd0262c5ca9a6cc8b324c54b2d58688a61ac97a4
  | 7, 11 => 0x4080a3b408119e0ee0b224069a22445521a3259e9540820162a5591d
  | 7, 12 => 0x10dcb9630590967a68dad30691176c70d954c89921309e0a96699018
  | 7, 13 => 0x4089a360e80d3830acd222c99b352ca9f18848cfa634f4ea07054d37
  | 7, 14 => 0x1e88e2a40b9c9a4c74d9a5ef99a7348102004c94a0048110b2c59139
  | 7, 15 => 0x6e60caf58553af68a111540d4f2c48913164489f2024657242a845a6
  | 7, 16 => 0x3489c165688d952e54c1530dcb2c4068a8b448991e5a81c1a5e88c9a
  | 7, 17 => 0x4e5d01a34e8b1a6e6901a648d9b972e9f222a89139765933964983a2
  | 7, 18 => 0x2042813b62a543be
  | 8, 0 => 0x7a68b432c58a993068a962addc9a2c555184460d166681d332a556a9
  | 8, 1 => 0x3468e163261c162a60b155ed4d182c556186e58c1a3c54c3a449cb18
  | 8, 2 => 0x2c693216e54d322a61f212ad0b2d3060c1a34d15326c74b16345511e
  | 8, 3 => 0x2cf4a982a59e952abca9552591182ab0b952c58c1a2ad8c1530a8b3e
  | 8, 4 => 0x6654d1a2a60d365258c1834dcc16305501a2ab0a9a3060c15406969a
  | 8, 5 => 0x2aa14983498d156a5dcb32ab8b1634dcea22c756b84654b352c61718
  | 8, 6 => 0x68e4a96565579530555955e54b3e58dca9568890ac64d0b382ab4ab8
  | 8, 7 => 0x6c54d2e3060abd4e54c362c84d202cf8b38449191534d4b396658d1a
  | 8, 8 => 0x2c54c2146ccb323c60a953078c3d2c591152a654153068c965e59d18
  | 8, 9 => 0x3060e9644555b32a60b154658a963474c1530694952a54bbe2e81415
  | 8, 10 => 0x5c557232acd2223460a9a2abcb163065c2674b0a9634595352a60a9a
  | 8, 11 => 0x2c54a962cf8b184860ab234e4b16446142f34795955068b22449d620
  | 8, 12 => 0x30dcd162c5521e44dcd182a68a965a54c962c5d6a05460aa23458c27
  | 8, 13 => 0x34e8a956854c15308dc962c60a9a3080aab3455d273090b172a68a98
  | 8, 14 => 0x5cf55187258f154c8542b30650962a58c155c80ead2a54c1a2a54b18
  | 8, 15 => 0x689cc152a54c165654a982c88b154468c245060a966c54c162a89520
  | 8, 16 => 0x183460c1d2c60f153060c182c58cb9
  | 9, 0 => 0xc182c60b153054a952a58c182c54a96
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 1 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 3 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 4 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 5 => checkCutEntry dom_93 roots_93 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 139 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 139 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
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
private theorem z7_992 : ∀ i, 992 ≤ i → i < 993 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 992 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 993 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480))))) (range_split (range_split (range_split (range_split (range_split z7_496 z7_512) (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608))) (range_split (range_split (range_split z7_624 z7_640) (range_split z7_656 z7_672)) (range_split (range_split z7_688 z7_704) (range_split z7_720 z7_736)))) (range_split (range_split (range_split (range_split z7_752 z7_768) (range_split z7_784 z7_800)) (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864))) (range_split (range_split (range_split z7_880 z7_896) (range_split z7_912 z7_928)) (range_split (range_split z7_944 z7_960) (range_split z7_976 z7_992))))))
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
private theorem z8_656 : ∀ i, 656 ≤ i → i < 658 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 656 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 658 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320))))) (range_split (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400))) (range_split (range_split z8_416 z8_432) (range_split z8_448 (range_split z8_464 z8_480)))) (range_split (range_split (range_split z8_496 z8_512) (range_split z8_528 (range_split z8_544 z8_560))) (range_split (range_split z8_576 (range_split z8_592 z8_608)) (range_split z8_624 (range_split z8_640 z8_656))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 43 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 43 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920900688090436219806171529216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [13, 0]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105718__k11_aux

theorem PEqualNP.Outside.V_meta_105718__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920900688090436219806171529216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920900688090436219806171529216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105718__k11_aux.upper, PEqualNP.Outside.V_meta_105718__k11_aux.lower⟩
