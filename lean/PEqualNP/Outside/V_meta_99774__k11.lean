import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_99774__k11_aux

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

def dom_116 : Nat := 0x110011001100110011001100110011
def goal_116 : Nat := 0xfffffffff0f00000f0f0f0f000000000fffffffff0f00000f0f0f0f000000000
def roots_116 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_107 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_107 : Nat := 0xffffffffcccccccc8800880000000000ffffffffcccccccc8800880000000000
def roots_107 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffffffffcfcccccf0f0f0f000000000fffffffffcfcccccf0f0f0f000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffff00000fff0f0f0ff000000fffffffffff00000fff0f0f0ff000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffffffffccccccccf8f0f8f000000000ffffffffccccccccf8f0f8f000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffffccccccff008800ff000000ffffffffffccccccff008800ff000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffffcccccfff0f0f0ff000000fffffffffffcccccfff0f0f0ff000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffffcccccfff0f8f0ff000000fffffffffffcccccfff0f8f0ff000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_116
def pairsG : List (Nat × Nat) := [(4, 36), (20, 52), (20, 84), (32, 36), (32, 96), (48, 52), (48, 112), (64, 96), (68, 84), (68, 100), (80, 84), (80, 112)]
def r1sG : List Nat := [4, 20, 20, 32, 32, 48, 48, 64, 68, 68, 80, 80]
def r2sG : List Nat := [36, 52, 84, 36, 96, 52, 112, 96, 84, 100, 84, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [52863805186084, 74973290177632]
def xsM : List Nat := roots_116.map (· &&& dom_116)
def goalM : Nat := goal_116 &&& dom_116
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xaa8f48d2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x880088000000000088008800000004400000044000000440000004400020002000200020002000200020002110011001100110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 117 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x78c66307f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafbd6672ffd4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_116 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_116 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_116 == dom_116) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_116 goalM u ys) : RunD dom_116 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_116 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_116 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_116 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_116 roots_116 goal_116 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_116 goal_116 := by
    have h0 : isConstB dom_116 goal_116 = false := by decide +kernel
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

end S_116

theorem low_116 : Lower dom_116 roots_116 goal_116 5 := S_116.noCircuit

namespace S_107
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (10, 74), (11, 43), (11, 75), (32, 96), (33, 97), (34, 98), (35, 43), (35, 99), (40, 104), (41, 43), (41, 105), (42, 43), (42, 106), (64, 66), (64, 96), (65, 67), (65, 97), (72, 74), (72, 104), (73, 75), (73, 105)]
def r1sG : List Nat := [2, 3, 10, 11, 11, 32, 33, 34, 35, 35, 40, 41, 41, 42, 42, 64, 64, 65, 65, 72, 72, 73, 73]
def r2sG : List Nat := [66, 67, 74, 43, 75, 96, 97, 98, 43, 99, 104, 43, 105, 43, 106, 66, 96, 67, 97, 74, 104, 75, 105]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [80312284176450, 80414860067424]
def xsM : List Nat := roots_107.map (· &&& dom_107)
def goalM : Nat := goal_107 &&& dom_107
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb21bdc1b
  | 5, 0 => 0xd9cde658
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f0000000f0000000f00a0a00000a0a00000a0a00000a0af0f0000000000000f0f00000000c0c00000c0c00000c0c00000c0ca0000000a0000000a0000000a00f0f00000f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3aa05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 108 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c3e0e661b5a00ffc0018e7f00c0c7f8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c3e8e663b5aaaffd0abae7f01c8c7fd6f7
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_107 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_107 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_107 == dom_107) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_107 goalM u ys) : RunD dom_107 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_107 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_107 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_107 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_107 roots_107 goal_107 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_107 goal_107 := by
    have h0 : isConstB dom_107 goal_107 = false := by decide +kernel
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

end S_107

theorem low_107 : Lower dom_107 roots_107 goal_107 6 := S_107.noCircuit

theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x440044004400440044004400440044, 64, 66)] (by decide +kernel) (by decide +kernel) low_116

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x11001100110011001100110011001100, 16, 24)] (by decide +kernel) (by decide +kernel) low_116

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000f0f00000f0f0, 32, 36)] (by decide +kernel) (by decide +kernel) low_107

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000f0f00000f0f0000, 8, 24)] (by decide +kernel) (by decide +kernel) low_107

namespace S_126
def pairsG : List (Nat × Nat) := [(2, 66), (4, 36), (6, 38), (6, 70), (8, 24), (10, 26), (10, 74), (12, 28), (12, 44), (14, 30), (14, 46), (14, 78), (16, 24), (18, 26), (18, 82), (20, 28), (20, 52), (20, 84), (22, 30), (22, 54), (22, 86), (32, 36), (32, 96), (34, 38), (34, 98), (40, 44), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (48, 52), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (64, 66), (64, 96), (68, 70), (68, 84), (68, 100), (72, 74), (72, 88), (72, 104), (76, 78), (76, 92), (76, 108), (80, 82), (80, 84), (80, 88), (80, 112)]
def r1sG : List Nat := [2, 4, 6, 6, 8, 10, 10, 12, 12, 14, 14, 14, 16, 18, 18, 20, 20, 20, 22, 22, 22, 32, 32, 34, 34, 40, 40, 40, 42, 42, 42, 48, 48, 48, 50, 50, 50, 64, 64, 68, 68, 68, 72, 72, 72, 76, 76, 76, 80, 80, 80, 80]
def r2sG : List Nat := [66, 36, 38, 70, 24, 26, 74, 28, 44, 30, 46, 78, 24, 26, 82, 28, 52, 84, 30, 54, 86, 36, 96, 38, 98, 44, 56, 104, 46, 58, 106, 52, 56, 112, 54, 58, 114, 66, 96, 70, 84, 100, 74, 88, 104, 78, 92, 108, 82, 84, 88, 112]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [83743511553120, 88288054745172, 55071418376228, 83657612204116, 44308230332452, 88056128480340]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xef1d8f74c9dcc0d1ade52d5477c76deb4900c2cb
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaab555555555555555400000000000000000000000000000002aaaaaaaaaaaaaaad5555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402828282828282828282828282828282844444444444444444444444444444444
  | 0, 1 => 0x155540001555400015554000155542828282828282828282828282828282d5555555444444445555555544444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x4210a664320966843216632107665432106
  | 7, 0, 0 => 0x4321066
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfffe0001ffffffffe0000000000001fffffffff0001fffe00000f001f801ff0000fc007e000ff00e380001f8f8e0001c719c6e6d
  | 0, 1 => 0xffe07fe00ffff1c7fffe070710001ffffc6e6d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x76da00016faf9ffff2495248490000db6adb7b68925fffe90506f491fa41ff2b04fc097e04bff02e38492bf8f8e124bc719c6e6d
  | 0, 1 => 0xb6e05be00d4fd1c7b6d4070719b6fffffd6f6f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfb022fced37497c9a2731a4e74fd958214e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x12
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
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
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (4, 36), (5, 37), (6, 38), (6, 70), (7, 39), (7, 71), (8, 24), (9, 25), (10, 26), (10, 74), (11, 27), (11, 43), (11, 75), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 24), (17, 25), (18, 26), (18, 82), (19, 27), (19, 83), (20, 28), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (32, 36), (32, 96), (33, 37), (33, 97), (34, 38), (34, 98), (35, 39), (35, 43), (35, 99), (40, 44), (40, 56), (40, 104), (41, 43), (41, 45), (41, 57), (41, 105), (42, 43), (42, 46), (42, 58), (42, 106), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (64, 66), (64, 96), (65, 67), (65, 97), (68, 70), (68, 84), (68, 100), (69, 71), (69, 85), (69, 101), (72, 74), (72, 88), (72, 104), (73, 75), (73, 89), (73, 105), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (80, 82), (80, 84), (80, 88), (80, 112), (81, 83), (81, 85), (81, 89), (81, 113)]
def r1sG : List Nat := [2, 3, 4, 5, 6, 6, 7, 7, 8, 9, 10, 10, 11, 11, 11, 12, 12, 13, 13, 14, 14, 14, 15, 15, 15, 16, 17, 18, 18, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 32, 32, 33, 33, 34, 34, 35, 35, 35, 40, 40, 40, 41, 41, 41, 41, 42, 42, 42, 42, 48, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 51, 64, 64, 65, 65, 68, 68, 68, 69, 69, 69, 72, 72, 72, 73, 73, 73, 76, 76, 76, 77, 77, 77, 80, 80, 80, 80, 81, 81, 81, 81]
def r2sG : List Nat := [66, 67, 36, 37, 38, 70, 39, 71, 24, 25, 26, 74, 27, 43, 75, 28, 44, 29, 45, 30, 46, 78, 31, 47, 79, 24, 25, 26, 82, 27, 83, 28, 52, 84, 29, 53, 85, 30, 54, 86, 31, 55, 87, 36, 96, 37, 97, 38, 98, 39, 43, 99, 44, 56, 104, 43, 45, 57, 105, 43, 46, 58, 106, 52, 56, 112, 53, 57, 113, 54, 58, 114, 55, 59, 115, 66, 96, 67, 97, 70, 84, 100, 71, 85, 101, 74, 88, 104, 75, 89, 105, 78, 92, 108, 79, 93, 109, 82, 84, 88, 112, 83, 85, 89, 113]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [84761435839572, 53967628558372, 80484082868291, 56139905767467, 89391844563028, 45145699402283, 83623703961922, 76085600143968, 45300383356971, 84761873750100, 89160086070356, 44308247175460, 45410945213536, 38514338059300, 83657629047124, 56140882778155, 55071435219236, 89279875392609, 23420710044244, 76086710132772, 45412055536676, 84882129379394, 74861970678082, 37410530481188]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 205
  | 7 => 1403
  | 8 => 856
  | 9 => 56
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x516a0991515f7ecf515d068c50ee2d9b4fc1f5864ce70b874a219f0049410503493dc7a4491f834c4878206e48599ce046788122441193d04267b6d23f1d5d3d3eefdd4e3cac987d3c2a75c739f254e73701c37135a4075734d7bef531677e7331450d0f313500033110a18f2fdecf212f1ca0a02d6a87432c5c186f2b55833a28396680259638ff24cc59b72490ac85242868b72073550b205506d31ef415b71ea21cfe1ba4085e1ba1e35918fa98b617f6bf5a175d596415520c6214d380b114820ea512dbdb5f12b62a7c1273cb6611614ffe0daac4780cfb0c270843ffd707efa623061a405d05164261049479be04741fbf02bd19d80212093c011bc3fa
  | 6, 1 => 0x9a15b96198bcb4959796fbc196fe49e2965bd3519639b8e6936b210f92c7fbc091ab049b90eb8a8f907e9a918e0d76f98cdb9e19885258a485a3c81a8580cc988275190381c42aa881a9fc7f7f6ef1257efa5e287abdd544789afcba76cae02d7660b46876372dc87261553f72507ff0723a369871a0851d707c0f736f3694be6e25cd9b6d98f4416d0915d56c7f18436c539c31674df780671bcd1d66f161556489f5e163c3c50c635d993c61ea802161e807f661190ac960b8b4d66055b4b65ea46c3d5e58887e5e08a6b75c4f2d535c0c814d5bdaea035b5bddee5b2355b1594311d4591270ca57fbbaa256ebe038565162f8558eafaa538912ec51cabb7c
  | 6, 2 => 0xebc73836e8cdeabbe7a6e098e768ec66e704dad0e269f9f7e1adce11e11e78a7e07caba6df9518d8df4548b4dbd353eadb1bff6fdaa2069fda942eefd3f63a2dd2b7980ad1ff58abd1a6d0e7d12d4ba0cefa1eebcbdd53ddc8db1523c8453d60c82f8eb0c80af92dc78df739c6f9422dc405e489bfad1b1bbf8d8499bedce13abbcc9c4eb9d26644b96108cfb820e00db6ef4b12b6703472b4064413b32e3473b3149fb2b2f57cf0b1c02771b0b5161db0551445ae4b25beadf4fb33ade04cb2ad3a5e9bacbecaf0aab6e66ea978c5c6a959a536a39e86e1a2993d11a2851de3a0fbc724a02b8d439fc385d99da057329bac5bda9b41eb6b9b40a8cf9a706eee
  | 6, 3 => 0xfd98077dfcf08f62f8ce2a07f739adcaf735710df6cc92e6f5c7066cf2798b03f0080fa0edde7b83ec40f23aebf6fb41ebc75e12
  | 7, 0 => 0xa8a9ccb0a731c6f0a5779500a56a2dd0a503fce0a35e04f0a3338700a15f3e709e8b8d70959526e0929abb70909518d09085715089a90f10891d3ec08809e490843ffd70827c1c507fc343f07b3f6a5076ca8b507392e7e0728576d0703f3cf06efe27e06d02214069ee05906931115067fba65061c45b50617843905e8b3f905da0f7805d95f5205809f57054191a10536ccb804cf7e7604c9485504c274a204b838b304952179045ad5920435a422036d905c036ac18803688d650308337902d6b59702a5da0702884e51021f2158019d61e401701e9d0162624001520e140127e61401065a0200ed2f4f00e3454100df4cef00b4ce0c00b2724200a61875
  | 7, 1 => 0x142779ef1426747f13b0aa691385109f137d159a13608136134c178f134094ce1333ac36132087721313846d12e3be4f12b0971f1250a6cc124b489e12468c3812378f8011ca90d311bc74d31184775f116c38d111614ffe114d193b113ef713111ba5e110ffcc9c10d0e74110c2f5051093195510820ec2106f59aa106698e4105b5a6710048b0e0f9d2ef00f4c529b0ee0f71e0e9ae28d0e7231730e6bf76b0e657e930e5087eb0e3a65150e150fb00df55ab60d65691d0d5866180d1c85c60cefce3c0cd582ae0c902a490c703de10c3a54940c18f2de0c110c300bda75390b7defd80b37ca880b35b8ad0b0786ce0af91c830aef37990aec1de60a91bd83
  | 7, 2 => 0x1ebe1cea1e78be8a1e40051e1e1458bc1e107f421d79596f1d5aa8681d3650a61d18c2e81d172a851d05ce711cfaceec1cf51ab41cd19f961cbc460c1caf01861c71e4881c2ddfdb1c2ac9171c1b4f211c0c404f1bf0ceec1be5404a1bd7173a1bce40da1bbca6341baa94c31b6ff8e11b6db82a1b61e0a31b072cbb1af6cb6c1ad7126d1abab8251aa030a61a4cf7cf1a42a17d19fa848c1964f5ac191fe157191b9f8b188ddd571874ded0185335d2182d10ee180bc52117f82e6017f2add5179f56e0178e88c917650aec175f864b17496375173fb09716f4d72516aed34e166030cc1651f184163d2d17162a77ff160187df15e1007b15d145f615c215b0
  | 7, 3 => 0x29b8cb43293f6436293bf0c2290193c529018c1128fb3b4428e7344628c747de28bfbbf228a985ec28799b5228727a4427f0a73527e6dd3527daf619279117b5274327e326c7b76426c4124826b70f43268b5817267a268c2678b849265d76572650a4c82634f4c42604191425f6fac725d99be225592b362525f79c252081eb2507996624d1ae5b2490f6362449b05c240f806623ec7f8923daaaca233bb58922fe1ce922ee679722776461222e29c821ef650521abed412192358f2179fbd5211d4ebc20d44a1520cd21e820bf63c920ae5540205b4efb204dcd232014f6c61ffdbfd21fdd55ed1f951b0b1f83d1e61f5c86281f051b731ef8e0651edc11f8
  | 7, 4 => 0x364a855436269e4a361f61a7360e644d3601a23235c8ed5934ee810e34edf94534dbcbf633aaa62733a2557d337549813315346132c06a0632c021e8328181fc327c9789323d584732385ea931d426d331d1db6931c4d8643189e8f9318250eb30fc9c9530f2eb1130e893b330c1874830be6335307d7e7c30298b25300dcf042ffdb8462f6a5a242f54374e2f3605002edc79862ea2529b2e8cb5ee2e2d98992e0e63d32dcef4e22d475e712d054bb12cc663a72c8f927f2c8d27402c6000622c46766c2c2442da2c1954252c0bc31d2bf013192bba257a2ba205482b92157d2b87e9732b7c66cd2b57f9062b03cfe62abcd6762a6e6cd029e3487529d1ce7f
  | 7, 5 => 0x417fc0944128b85840b0f8cf406c7ca2405f465d405d4138404f3bbe404389863fedb9963fd7371e3fbaa9753f7e665d3f67d1eb3f66c3a93f61959f3f5a3a443f4384b93f3f760b3f0ca2f23ea0d5ee3e9e3d9f3e5784fc3e466f023e1573a43e0eeced3dbcd7213d6d90453d306db33cf239d73ce05d593cc6851f3c94d2bd3c766e513c338dad3c24b81e3c1464d73bdd2c653bd3869b3bb7bdcc3bac22e33b7d12d03b6da7023b4a39333b1ec6503a6dfa2b39f0b0df399419c339886664395d73d2393cb7cb3904d840390150a338b4604b386bbf5337ccf38237754f5e37253f043718513936bd191836ae235836a54b32367e9fd2365c1b033652973f
  | 7, 6 => 0x4cec7a084cdeec904cafc42b4c9b77ea4c16ca034b64531b4b4d97c54afd9c0d4afd6da54afb74aa4af7ca634abd17144aa167104a77870c4a39303b49ddea4d49a8dea749a7cb77497a9c3e48e27d6448471d164842a79c483fac19483633aa481ce81548171bd14800f8fb47bfe51347b23817479ddf184776b23b474f6aeb472b46ac45c9e80e459b6cdd459860934575c7ca45553f88449aec0f449028304483c76c44607cb84434ab204410d9a143dcf02d43beafb74384788b434e2aa4431c03ea42aed54d428bfec1428814b94286ca784283469f427d6d00426d23c942549c724234e4024201beb641ff797741f503d841f4a30541ee1c4e41d04df2
  | 7, 7 => 0x5a91c5055a82492a5a7aa1765a5319465a44c58d5a25d2055a1bbdbb5a0cd13059eaab6659e265be59df87b4593190ac5913de895843081a57ba3e1f57b3b76857896fd056cf2e8f56b3e7e056a319c9563011c7560b7c0555e5f96d55ae46e15596417f55645e645510b39e54ff352254d6a6b054adaf95548765b6547a415054323c2253b5266e53100bff530a146a5302960f5270df81525c0700523518725230629b51d5b2f25171bdfd51588a915127d96850a7bdf1507ebff74f8217a04f2366ae4ee9b0de4edadf1c4ec45ac74ebf7f264eb01f0b4e8b8b504e7fcf4a4dd8066a4dd0041a4dce60824da9bc984d993b704d974eeb4d9065bf4d6c8804
  | 7, 8 => 0x66028f3c65d8a34865a3f96a659cd13d6599a71c658cbf66653b971b6533a782650b8bc76489f5e164271bc1641f14036403b65763f6989a63686534630f399962dbd300622ef63a61e7721761c90b8661c4ca0961824b9e60c2b5c860b4ef9f603d677f5fe8db155fe1b2e85fd6dc105fd12aa25fab53705f7e8fdd5f5746985f4037585f2e7e875f21d5aa5efa1cd85ec9502f5e84028c5e0842b65e0547335e0501665ded0e415dca229c5d9fc2ae5d637a325d46a2d75d448e255cbb1baa5cae030c5c8a03075c6f06355c5e68305c5e381e5c34b5515c3084cd5c09abb45be1c1aa5bc1c96e5b91b1505af9d14a5adb56825abb34795a9eb6445a9addfb
  | 7, 9 => 0x70f86d2570e76e8670e66c6970b89b57708c04e0706079157047e444702172806fc74e8e6f8745256f41c2ea6f21f7fd6f0d31046ed607c66ece9a516e295eb96e13b0096e0f47026e0351376d9f73646d314eef6d06753f6cfe579d6cf2899a6cc13a4b6c99e6ea6c895a616c38ee186c30ddd46ba0e55a6b93c19d6b47c2456b34f9f16b12ba756aef6af06acca3e36ac6aa1c6a9942516a09992e69df908669c0783c69b666e9692745de68da22de68c8a28a68c8312968825ff868631a7e683716da6834ef7c6810f87c67fe4364678cc44f678a2830676ab943675ce0b8675bbe4b6749437767479495671fb65166c4008666acae23668ca777661882bf
  | 7, 10 => 0x7dc3de7e7d967b3d7d6c15fc7d4e079d7d2fe58a7d0d2faf7cf068a87ca54b707c91b8dd7c4770d37bf5e21c7bf4613e7b6994847b4e4f277b2246947b205a2c7b0f8c157a9af9cf7a68497c7a5ea19079f31e1879bc33b4796f7775794318fc7911f3f078fa934d78c5b32378804a33787a557c77353d237708dc6a76f61fc276a18abe767f722f7679e2cb7664c19b76382ba3761b003276163cae7603029975ae762f759330d2756f97c57567283f751a0d7c74ffc07c74e94e557480cfe873dba2437387e253737fb8a6737a60f972dac8d272cd55e772bf372772bb0887729ab36a725f7168721be5d971d4fb0671d18b3771bb686171a4de58713c407e
  | 7, 11 => 0x88dc4f8288856b3a884a06e7881e37f9880948ff875bae1686fba0df86e9adc286d4761386d2dcde86ab8a5a868b433b867f2035867e3c678676cf71864f6fe9861c2e0f860e2510860575f98583aa29852758b685056fa584a63bd98494356b848f91948481f63d847892e484554d61844e2534844e15b283e9904a83ba29e483a1def08395fa12834dc402832734518303c5de82e46cf482de065382d337da82cc105982c6b67682a48f0e82649a20812d36fe80b06233809ab3838094519480761e00803e2e717ffcc4f07f6643967f570ff07f19fcc57ef0b9af7eeebb767ebd748f7e92f75d7e8830077e5bbcb07e3cba347e1af66f7e0913087df9ddbe
  | 7, 12 => 0x96d51fb796cecf1f96c8486896c5f825965f42d896416d5295faf2c594b95f9b94b45690946084ed943b823793e5cbe9934564309248a43491bbdcff91a1805b9191ea2f917a4b4e915194519144f39b913be5a19113a2ba91109a7f90fc68cc90faa97290c20f4b90a5c82490864efd903084ac90243caa901e67d38fd751e68f81bb738f7be49c8f71a4c18f7116658f4736618f338dec8ef38f198ed4892f8ec594d28ebddac68eb428be8ea328cd8da333cb8d391bff8c8f94688c4661908c3f7de58c36d43f8bf1a60a8be6761c8b9b95078b26a4c38a45159489f3052f89b5f810898c180c8977fe138972a0688959ec9e892ffc6e8907695389005f27
  | 7, 13 => 0xa2feb719a2d7f20ba2d4f688a2d4b0bba23cb56ba2332987a1d88848a1c664f7a11e80c9a0fc0317a05b11ed9ffe549f9fe3b1b99f774de49f62832c9f25729f9ef5815a9eddb0b79ebae6bd9ea443139e9fc99c9e54c8589e4b06549e2701e89e1e2fe69e0ab4289d6834e89d1cd3b69d19d8339d1992669d0b531e9cfce74e9c89ed749c8253ef9c780b329bab27c59b78c7539b7673659b3a01d29b0d9c679a92b2a79a8d30b19a552cae9a3f7dfe9a3e72399a1ae87b99ffa31e99dda66a99d39a8b9997dd0999890587996a544a9969f8b9993a6305992c23bd9927118b98f0df7498dce2479871d748980f254a974c7aef9749932f972ba973970011f0
  | 7, 14 => 0xad97e07ead8ac0eaad121609ad06c62fad051304acda571bac9d4b7eac80bdd1ac76ca47ac65e7a8ac65906aac5bd2c7ac1622fbabdbc5feabc4f88bab8a2d29ab4a57d0ab40e85fab3d98d1ab064891aafa63baaaf7b587aadd1ef4aad9a13caa660666aa0b4670a9e134e3a9bea70da999d69aa966df96a959a536a93f929ca93de178a92d2baba868787fa825c7cba816a15ca7dcc229a76b286fa74ba7daa6d67604a6b7216ca6a8f0bfa696b787a641fffca64064c5a62bfb76a611727ba60bcf3aa5ae07a4a586cc79a5079c5ca500c3e0a4dddfcfa4b31deca49337c9a450281ba40fe6ada3ff13cfa39e86e1a35969a7a31ddd0da3120dc9a2ff69a9
  | 7, 15 => 0xb87e39feb8648740b81bab46b7c8b347b7b5fe2fb78a7264b7709ca2b739b4d9b6fad843b6d3c395b6c19e31b690892eb678815eb6316716b5f18713b5f03dbbb5d6b45db5b165e7b5979071b55e57c8b55bb435b530286ab5179399b50cda0bb4c5affbb4ac0da2b49f0a9db48a66c7b47928f6b43b05b8b358ba44b335e757b32dd002b3225e76b2ff64dbb2df2d80b2d23b4ab2d0ee38b2a49e13b27c0e72b25f9167b2433ca9b2115aa0b1f69d32b1aaa775b13fee63b125cd7db013b2c7b0040d53aff5525cafcdf249afbaf55fafa095e0af9c5338af78afc3af750a15af611029af36190aaf2f93d3aeb1f0d4ae322b3fadf88a58ade04cb2adbefb81
  | 7, 16 => 0xc37688c2c352c8ffc3377371c32fd95bc3246cf4c2c98d13c2c13aa4c2279907c21db6f2c1ef4465c1e0a159c1df61dcc1dcdf04c1daefc6c1b77b09c19019f2c1894602c1864a7fc18604b2c1609695c10ff2eac0e47d7ec0ad224fc0979772c041c7febf9f4a40bf6b2baebf57f4fcbedeba0fbedce13abed35d5dbe86551cbe70644dbe5ac951be32d5b9bdd6c696bdaa96bcbda6d551bd816734bd767ab2bd3034d4bd0e6ebebcafb1cdbc8cd5b6bc7dc022bc7cbc86bc62989dbc5c52a1bc21c0afbbe8989fbbd88bbfbbc40b66bba7e2a8bb907953bb83c426bb3b416bbb34bab4bace1b3bb9c5edefb9509c4ab9012b50b8c6f41fb89a4bd5b88b3d03
  | 7, 17 => 0xce675148ce4da72fce43d518ce30afc8ce229952ce0eb41bcd7b9949cd679067cd3d5fe9cd2dcdf1cd2a2ddcccfc7b30cc88d239cc5c9d4fcc493475cc446739cbb81a26cb214f4fcaf61bb6ca432e3eca3e3972ca3cff01c9f7080bc9eeb17ac963e4c0c945605bc90df1b9c8d006c4c8bc9a67c8af9a56c899eba6c813aa97c80af92dc7d6f5bac7b683f0c7adb006c79bbfaec77a0287c76058dbc71ad989c716a2d2c646d81fc639282cc61e73d1c5fd51b4c5fce653c5baed76c5809079c5687563c56630fac55a2346c5464492c537b917c5321e52c5032ca6c47e3942c47709d4c4418cf6c43be9b6c42598aac4198dc8c40e01fdc3ec82f8c3a8c66b
  | 7, 18 => 0xdb8c6a4adb8b9fa6db8828b0db354156db2e107ddb2135bedb18d9e7dac56bb6daa84752da89dfb6da222d67da17b84ad9ec8cf9d9c529f5d9b8e341d98405e5d975849ad92f797bd8c02ba6d889e4bdd84cc917d82b1f97d8233b4ed74b9fccd72631afd6ecf6dfd64c5e49d634f5a4d633f60ad6076318d5a4643dd544ecead52267b9d4f3ebffd44bf036d40d082cd3e17c61d3c8e790d39f0defd33c15ccd33149ccd322fe80d31ed56bd2c617f7d28a48fcd280a71fd256b5f8d1e59b74d16d7dc2d16ba524d165bd89d15ac8aad130158dd0e5cc5ed0aad1dcd0995d6fd07c3b97d01cb6e7cf8fac33cf6c9496cf38cdaacf007eb0ced644e2ceb75b5d
  | 7, 19 => 0xe64d13a5e618b202e5f107d1e5eb0704e5d3c32de5661d35e520ea3ce519b546e4d821d4e4d3fea7e4ae3a4ae485ba91e3fe676ce3d9d697e3ce679fe3aa4360e31ab5a9e24b12eae2326e0de2279065e2269ec9e21090ece20e9720e206efa7e17ae10ae172a024e14ef3e7e144e1cae0cf0ae9e0a2eb0ae08e32fbe02ea024e01c9ac7dfe1425edfdd4bbcdfc005fcdf8a22f0df75648adf4da885df0df2f6deea97d0deaa51e0de6be389de50faa1de495e59dda7b50cdd99ddf7dd8a017bdd5f9754dd5c091fdd3d3700dcef6347dcdc3decdcc2863adc9f5b07dc475d5cdc3e8f5edc198727dc08d4c8dbfed891dbef145fdbc2816ddbbe72bfdbb49797
  | 7, 20 => 0xf4abbd70f4959a9af494a606f48dc47df3e8467af3c3f0e4f3c09ea2f3a53ff6f39be306f38df48bf2cf9289f2cf0fadf2affc07f295e96df264f621f1ff58a8f1ee5b8bf1e57f38f1e1c55ef1aa0670f0b138d6efc08131ef62260bef55f99cef1d2838ee5c41c7ee573222ee0f2c2aedbdd211edb1d2a7ed4a3ecaed0991efecfd6279ecf4ddb2ecb0f16cec63bf3bec484955ec26a709ebeee81beba62559eb59dbd0eb1cbbc8eb0a8804eae07d5beab6c049ea72985be9d2a346e9615dc4e95de944e8f0a037e8b96856e8a85c02e87e4c4ee84f7ceae839ce3ae83190e8e81538b7e80d844be7ed8c62e7e1bd1ee7d97a98e776c717e73c13c8e7014dfa
  | 7, 21 => 0xffba6adbfedb5971feb05e48feae41b9fe8e9fb3fe39f8d2fe204b9ffdc0814afd5aec58fd31deb4fd29e40ffcd36892fc792c06fc6db308fc5978d2fc1d4b35fc098cb2fc09642efb3a3182fb3400ebfb2d709bfb0291e7faebec65facdb0a8faa06856fa7c244efa73d564f9f3480af9b12052f992519bf97bbcf7f9573119f94e73fef906bdb1f8d869e2f8d54773f88aecd1f874c9fbf8652d4af860be5ef85763bff84907b6f810ae04f8076cb5f7aedcd5f7a09d8df79fce03f78595cbf75b0221f7481018f6d24ef4f64e45d9f6316362f5ffd47cf5e99d22f55daa45f510b050f50333f7f4f61812
  | 8, 0 => 0x13e03d4013b9b29913b0aa6913a62290139e092c1398ef5013741cbf13172ba712afea601297dbf8127e0843120d0f3e12034bf411f2fca411a74fbc1134d98b10cf47f7105fae6e100673930fd78a7a0f4b63b70ebf39420e5087eb0e1ba54d0dadfa5a0dac57240ce9471e0cd5cba30ca67d530c96cc030c8c6ab90c5d09e50c51f0e90bfe0a830b0609310adca4e30ab35a530a7b81a90a79ceff0a6e173a0a1fa6d60958a75709362f25090539cd072f7f9a0703f3cf06eb5efe0681adb40653c13a05133d1404e2615e04c06354039fa6b50335e21d02c61e3b029f3d030207384501701e9d0149a9e5012c952501203cb5011ae94c0028e6e600274461
  | 8, 1 => 0x28d33cda27fb74ab27b71d742770017726c7b7642629e4ba2617efd52603f20d25eb3ab625c7729b252c39f925050bbd247c3e7f24582c8423511c7e22e2f89f22643afd224ab55921fceae3213adaef211ed87820e98c7920e76f1520d53b2f20d44a152073dbac20413c611f6c42e51f598dcd1f1de2f31ee09f861da0ad9c1d6cc1251d29cf891d12c60c1cf51ab41c92f1f71bfa5e071bcad3701b7a5e6c1b37b0251b2c93f61afe2ed51a69146e1a18ad0219d9378519adf713198c7073196f8b1319056fde18f6971718d249fc17d0b1b8179e9253168f19c1166078f415ecdf7b1526407d14e4c638149d58781472a59a14675938143b447a13f18257
  | 8, 2 => 0x3a9b4ae039c157c739a40a0839a231d33992875d394fb8b4392c4c5d38fa1ff638b5980337839df33758d8c136c21e2336703f893670394336650291360b263135a63ddb351f28e73517af4534f2412834ee810e3415ef49340a2dc33380ffa7333debc032c6f131326090e2322fe9df321af59831b11721316461b0315b8c3830f8a76830ef0df930e2f8b830be63352efa42272ee480802ecb0af82ecb07db2e8161812e5ad0f42de250752dc2dfc42d964cd22d85324f2d194d4a2cfa0dc62c6d94d32c54b4db2b7606152b61d0852b57d14a2b1fd4852adb030f2a92cbe42a68cb132a4383fa2a23fcd82a134ad929cf964b2993b03c292cd5a028e43b1e
  | 8, 3 => 0x4ea4dd984d6518eb4c197ce34beff0934bb054c54b8cf7014b7de2204b4f885c49d14abc4982a83a497468f248c49ed048812873485d335648262bfc4824f9f147b97a1f47aeab8247aa8650479eb2bf479b573f4747e7a84729fcca4719203d46a7880d467d24f3465611ed460f732745d30e8d454ab35b451c491b44e8ce4a44cc331244a1f9124483c76c4464ac9d44474d2343b590c3437dd1d5431145a4423aaae84210a9cf41f729fd41a5e610416b83fa4129e34b40cb005240bb7374404bf1994005044c3fa2db913f6bf1183f22939f3ee651823ea9d6383e8e344a3e70b6583e26646d3d4090303ceb48163bef7fd43bec44403b6409d33ab90383
  | 8, 4 => 0x61c4ca0961aab76f619d587e616e6cfb61437d3a60de9ed75ffebdc45fe8db155faa0f485f42f66a5f09e6af5ed814615ec4e5225e7a70745e76f40d5e46c38d5e10b92b5df314645d2578a05d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c5e68305c240b335c09abb45be9bf4c5b5f44915b104e755b0a368f5aec5f875ad63cb15aaf22835a659f515a3189ca59f643b958afec95583fe4dd57b36da45709eed656bc14ea55b5695755802c59555817c955432b305531749d53203740530624a652ffcd5b52f4ce4052c74340528778155259d3f6520cb61851b693ab4ff417044fd860234fd261444f3dc68f4f2eb7bd4f23b3f54ef8d9b44ee79c97
  | 8, 5 => 0x73e2a59b73d65445739aba4d737fb8a6736600f472f0848b72ddcc4d7265fc277261ed79724be98d723112c271d18b377168e670709f29e0709007b3700d6a296ffb47d66f18262b6ece9a516ecbe70b6e9f6f316e99fac66def1a866ddf9bf86ddf391b6dc9ac696d7021b16d0443e06caaddd26ca5b7746c6fb5386c3fb0cc6c2af9786ba5f3e66aef6af06ad2bbe86aad1ab569df908669c6793a69a020e96990f250698745fb6905f1de6810f87c67fe436467c3833566a00faf668492776633c4bb65a3f96a6589e6d0655ad617650d018564f452d764e74fd2642c250c641f1403640b0b2163e72fb763c0dad3639ff5ea62e4a8246256236e61da8d7c
  | 8, 6 => 0x82d244e082b4986e82912c5381fd568a81ae02be80f8674380bf2f29808328c380761e00805cdfa18033a9f37f4e6f717ee8f9c37eb1fcf27e5546467e439ce07e29b6107e29734e7dc3de7e7dbe67387d8efbe07cc55b347c5b23ec7be7163e7be224367b6994847b560a617b4f81ea7b34b1e67b0410d47a915ed17a7d51517a4f05177a4dbe1a7a4a86af7a32246e79eed83c79eac4a4796de2c778bbf1df789c2ad6781bbe8877d546257761408c771805597703944876f5200b768099a4768084537656ba3b7610422375f5044775ae762f75a3384475846a7275799391756a51b3755088bc7546e97a744b2fc67433b9e77432ac4a73f2d57473effae7
  | 8, 7 => 0x971b0b0c971576b396207c389579d74f95244d0693ef512a925af4c59250f5f5924c0e4492271bc392251e76916cbbed913ca0a89117501e90bb5efa9089b001904481bd9016997d8fd5b8278fb8059a8f9deae28f7e85b78f532f108f0439188eb428be8e53f6198d8d8c8c8d7050208d2ca4e58ca426748ca131358bf9ac1f8bd5dd3d8b313f378af104c38aebb8cd8addefd28abc432d8a59084f8a31c075896abc1d891d8b73890870db887fc3178836d176879fc4ff878f7c008754b390873a781287229b29869920c38679d8ee863e8dca85e9baae85d3cf878494356b848e7339845f52cd84554d61843c13038379858d834f78638335bccb83197923
  | 8, 8 => 0xaa0ea173a9c4022ca9a9ef92a90a9eb1a87d0737a86d7689a7b6a8d1a7b45779a7a34756a7451c10a7325707a729c84aa6c36e48a69ea38aa6762c30a641cd3da6132c8fa5efcd55a5979a20a53e5d47a51d260fa4f402a5a4dddfcfa44f8f04a408e3d7a3a5a005a2dc573ea2856c09a23a47c4a230c1eda22ad984a1f93924a1893cd7a1227608a0580e3aa01ea3699fe86e8d9fdffdca9fabd1cf9f9d36f59f7083209e7fde839e57715f9ddc40279d99e6009d7dd3be9d74f3089d4346a79c702a6a9b2729919af4a6149ac5a49b9a24df759a1ae87b99f3538199e605dd99563c299953801d98a02c339856c76d980b97869749932f973ed5bb971b78fa
  | 8, 9 => 0xbd678d02bd29a123bcfc50b1bcfa3e40bceb6dddbcd86f7ebca76cc7bc9a7581bc99bf6dbc61b383bb004d94ba7e2584ba6412eaba304ae5b9a197a3b94a71c2b917cd8fb8df237ab8a6039ab816bc4ab7f3667ab777c4cfb7709ca2b7687b7fb7304f88b6e81122b6b87180b6ad522db5c96880b4005fd8b3a73663b398956eb36f1e86b3294770b30751c1b2eae545b288bb04b270e6dfb21132e4b1b9b89cb1aaa775b1902a73b1835a13b12b8a76b0def860b0ba412eafe6373aafdf0f0daf3dcd76ae42d19aae320383adeac070ade478c5adb40031ac857047ac65906aac4113c9ac0707d9abb93d63aba938e9aba72f48ab5143c1aaab0016aa83b7fa
  | 8, 10 => 0xd1c2410ad157a9bfd134612bd1300d07cfe6e6c3cfe6bf07cfa4cb5dcf7e006acf1e1ca8cee4c0d7ce791111ce077de0cdfdc547cd75390ecd3d5fe9cc8c9805cb9ed109cb10881bcb0bf4d2caada87dcaa8a944ca5fb61aca4e20e1ca30b375c9eba3e0c9dc7472c9a9074bc963e4c0c95ae30ec949d226c93813c2c92832a7c88e04d1c8755623c8056c20c7d6cdfec78ef939c74fc98cc6fce2b0c6b13515c665ab70c6160ec4c5abd254c56e85b2c4fea445c4c3a943c3a8c66bc397ce49c35c2706c31a71ffc2938dd3c2797b39c24a4dcbc249bed2c2054b3fc1d0a481c1c7c6d9c1162fb5c01f313fc007f3c7bf45b7d7be9151c1bdadf2e6bd919daa
  | 8, 11 => 0xe5b3348ae5439b84e5427ecae4fa4eb6e4ee52bee4c3df4fe48b24f7e3e7eb29e3db6be9e2699555e25122e0e231d891e1e9a166e19a597ce144e1cae1424fc0e11b01c6dffc3c88dff6d8e6df80c0bcdf7e4a35df632782df333469df14aed6deea97d0ded08536de635fcdde2301cdde1a2cf5ddcd7784dd836026dd2676c2dcae7700dc400327dbfc84aadb9cc1d4db6181a4db194a79db1011a3da67937eda3bba91d9d02d79d980a4dad96314cbd92f797bd8bf007fd8a058a1d866e599d8233b4ed76b586dd7575791d744e4e4d64c5e49d621e117d5a17579d56e1b5dd54d50f2d4950c5cd46d5c29d4029aa7d33a43c5d303e22ad2ef3c3dd220727d
  | 8, 12 => 0xf7e6f7f4f7705476f6775773f5e3b212f5d284e5f52ca743f4eb2b32f4e5aef1f4abbd70f4a8c1edf4a87c20f498f3c6f43ab31cf406f4ecf3af6996f2d80fa1f2806609f1b3c92ff16dda4df1551f9cf0fd7c3cf0f93e04f0ca0198f0c94cbff0af7675f09d6ea6efa70086ef8f5aa1ef83ac5cef56e089ef463ff4eee682d4ee9ef714ee5db8d9ee5c5056ee573222ee43f5cfee18f3a5edc89cd9ed529dd5ed4cb68cec4d3744ec49cb77ec02065ceb9a0147eb96dffceb94363ceb6e52dfe9c11186e955a311e92179cde8d3dd55e81538b7e7b46f4be7ab06f8e7919837e7489cb8e6c9add1e6b6c017e6666fb2e65117a9e646e807e642a797e605e7c2
  | 8, 13 => 0xff6babe3ff26a433feda9194feb4916afea82cddfe27bbcafe1aa226fe02d276fdcbb131fd95197efd6648a9fcfd74c7fc53be82fc519ce6fc481500fc1715cdfbdf11d5fbd7cab9fb8c9ad2fb2d709bfa7fc083fa3b72c5f88aecd1f8213c27
  | 9, 0 => 0xfbb07c3ffb97cd91f98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eac905a35aa83b7faaa179779a4f402a5a11191f4904481bd85e9baae7be7163e6aa615616992b6f763e0daa35e7a48b85c4f4d0e4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f71b37b02519d937851467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccccccccccccccccccffffffff00000000aaaaaaaa00000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fcfcfcfccccccccca8a8a8a888888888ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffff00000000fffffafa00000000ffffffffffffffffffffffff00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fcccccccccccccccc0808080808080808fffffffffffffffff0f0f0f000000000
  | 0, 2 => 0xffffffffffffffffffffffff00000000fafafafa00000000cccccccccccccccccccc8888cccc888800ff55ff00ff55ff00ff55ff00ff55ff00000000ffffffff00000000fffffffffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000cccccccccccccccc8888888888888888
  | 0, 3 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000cccccccccccccccccccccccc00000000ffffffff000000000000000000000000fffffffff0f0f0f0aaaaaaaaa0a0a0a088888888cccccccc88888888cccccccc00ff00ff00ff00ff00ff00ff00ff00ffff00aa00ff00aa00ff00aa00ff00aa000000ffff0000ffff0000ffff0000ffff
  | 0, 4 => 0xffffffffcccccccc0000000000000000faf0faf0faf0faf0faf0faf0faf0faf0fffff0f0ffff0000fffff0f0ffff0000ff00ff0000ff00ffff00ff0000ff00ffffffffff00000000f8f8f8f800000000fffff8f8ffff0000fffff8f8ffff0000ff000000ff000000ff000000ff000000ffffff00ffffff00aaaaaa00aaaaaa00
  | 0, 5 => 0xffff0000ffff0000ffaa0000ffaa0000ffff0000ffff0000aaaa0000aaaa0000ffffffffffff0000ffff0000ffff0000ff00ff00ff00aa00ff00aa00ff00aa00fffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f00000ff00ff00ff00ff00ff00aa00ff00aa0088888888888888888888888888888888
  | 0, 6 => 0xffffffffffffffffffff0000ffff0000ffff0000ffff0000000000000000000088888888cccccccc8888888888888888ccccccccccccccccc8c8c8c8c8c8c8c833333333333333337777777777777777ff00aa00ff000000ff00aa00ff000000ff00ff00ff00ff00aa00aa00aa00aa00ffffccccccccccccffff888888888888
  | 0, 7 => 0xffffffffffff0000ffff8888ffff0000ffff0000ffff0000ff000000ff000000fff00000fff00000fff00000fff0000033333333333333333333333333333333ffffffffffff0000ffffffffffff0000ff008800ff008800ff008800ff008800ffff0000ffff00000000ffff0000fffffafafafa00000000fafafafa00000000
  | 0, 8 => 0xffffffffccccccccffffffffccccccccf0f0f0f00f0f0f0ff0f0f0f00f0f0f0fcccccccccccccccc8800880088008800f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000ffffffffff00ff00ff00ff00ff00ff00f8f8f8f8f8f8f8f8f8f8f8f800000000
  | 0, 9 => 0xffffaa00ffffaa00ffffaa00ffffaa00fcfcfcfcccccccccfcfcfcfccccccccc00000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00fff00fa00ff00fa00ff00fa00ff00fa00ffffffffccccccccffffffff00000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8fff0fff0fff0fff0ff00ff00ff00ff00
  | 0, 10 => 0xffffffff00000000f0f0f0f000000000ffffffffffffffffaaaaaaaa00000000fffffffffffffffffafafafa00000000fafafafaf0f0f0f0aaaaaaaa00000000fcfcccccfcfcccccf8f88888f8f8888888888888ffffffff88888888ffffffff00000000cccccccc00000000ccccccccfafafafaf0f0f0f0fafafafaf0f0f0f0
  | 0, 11 => 0xcccc3333cccc3333cccc3333cccc3333fcfcfcfcfcfcfcfca8a8a8a800000000ffffffffcccccccc888888888888888800000000000000007777777777777777cccccccccccccccc0000000000000000cccccccccccccccc8888888800000000f0f0f0f0f0f00000f0f0f0f0f0f00000cccccccccccccccc88888888cccccccc
  | 0, 12 => 0xfffa0000fffa0000fffa0000fffa0000fa00fa00fa00fa00fa00fa00fa00fa00f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0fff0fff0ff00ff00fff0fff0ff00ff00ffff00000000ffffffff00000000ffffccccccccccccccccc8c8c8c888888888f8f8f8f800000000f8f8f8f800000000000000003333333300000000ffffffff
  | 0, 13 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ff000000ff000000ff00aa00ff00aa0088008800cccccccc88008800ccccccccffffccccccccccccffffccccccccccccffffaaaaffff0000ffffaaaaffff0000ffffffffff00aa00ff00aa00ff00aa00ffffaaaaff00aa00ff00aa00ff00aa00ffffffffffffffff8888888888888888
  | 0, 14 => 0xffffffff05050505ffffffff77777777333333337777777733333333cccccccc33333333cccccccc33333333fcfcccccfcfccccca8a88888a8a88888ff00ff00ff00ff0000ff00ff00ff00fffffffffff0f0f0f0fafafafaf0f0f0f0cccccccccccccccc3333333333333333ffff888800000000ffff888800000000
  | 0, 15 => 0xffffffff0000000000000000ffffffffc8c8c8c8ccccccccc8c8c8c8ccccccccf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ff00aa00ff00ff00ff00aa00ff00ff00fcfcfcfcccccccccf8f8f8f888888888f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffccccccccccccaaaa888888888888ffff000000000000ffff000000000000
  | 1, 0 => 0xfafafafafafafafafafafafafafafafa05050505050505050505050505050505ffffffff00000000faf0faf000000000cccccccccccccccc0000888800008888cccc8888cccccccccccc8888ccccccccff0000ffff0000ffff0000ffff0000ffffff8888ffff8888ffff8888ffff8888000055ff000055ff000055ff000055ff
  | 1, 1 => 0xff00ff00ff00ff000000000000000000ffffeeeeffffeeeeffffeeeeffffeeeecccc8888cccc8888cccc8888cccc8888ffff8888ffff88888888888888888888ffffaaaa00000000ffffaaaa00000000ffffcccc00000000ffffcccc00000000fffffafaf0f0f0f0fffffafaf0f0f0f0aa00aa00aa00aa00aa00aa00aa00aa00
  | 1, 2 => 0x5555555555555555ff00ff00ff000000ff00ff00ff000000ffffc8c8ffffc8c8ffffc8c8ffffc8c8fcfcfcfcfcfcfcfcf8f8f8f8f8f8f8f8fffffffffafafafafffffffffafafafaffffaaaacccc8888ffffaaaacccc8888faf0faf0aa00aa00faf0faf0aa00aa00ffffffffffffffffff00ff00ff00ff00
  | 1, 3 => 0xffffffffffffffffaaaaaaaaaaaaaaaa44444444444444444444444444444444aaaaaaaaaa00aa00aaaaaaaaaa00aa00fafaaaaafafaaaaafafaaaaafafaaaaafafafafac8c8c8c8fafafafac8c8c8c8f8f8f8f888888888f8f8f8f88888888833333333333333332222222222222222aaaaaaaa00000000aaaaaaaa00000000
  | 1, 4 => 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaaafafafafaaaaaaaaafafafafffff5555ffff0000ffff5555ffff0000aa00aa00ffffffffaa00aa00ffffffffaaaaaaaaaaaaaaaaaaaaaaaa00000000fffffffffafafafafafafafafafafafaffffffffff00aa00ffffffffff00aa00cccccccccccccccccc88cc88cc88cc88
  | 1, 5 => 0xffffaaaaffffaaaaffffaaaaffffaaaaffffffffffffaaaaffffaaaaffffaaaaaaaaaaaaaaaa0000aaaaaaaaaaaa0000fcfcccccfcfcccccfcfcccccfcfcccccaaffaaff00000000aaffaaff00000000aaaaaaaaffaaffaaaaaaaaaaffaaffaafffafffafffafffaaaaaaaaaaaaaaaaacccccccccccccccccccccccc88888888
  | 1, 6 => 0xffffffffaa00aa00aa00aa00aa00aa00ffffffaaffffffaaffffffaaffffffaaffffccccffffccccffff0000ffff000055505550555055505550555055505550ffffffffffffffffffffaaaaffffaaaaccccccccccccccccccccccccffffffffffffff00ffffff00ffffff00ffffff00ffffaaaa00000000aaaaaaaa00000000
  | 1, 7 => 0xffff888888888888ffff888888888888ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaa00ffffaa00aa00aa00aa00aa00fffffafafffff0f0fffffafafffff0f0fcfcfcfc00000000fcfcfcfc00000000fafafafafafafafafafafafa00000000ffffffffffffffffffaaffaaffaaffaa55555555555555555555555555555555
  | 1, 8 => 0xfff0fff0fff0fff0fff0fff0fff0fff0fffffffff0f0f0f00000000000000000aaaaaaaaffffffffaaaaaaaafffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffffffaaffffffaaaaaaaaaaaaaaaaaaffffffffffffffffccccccccccccccccfff0f0f0fff0f0f0fff0f0f0fff0f0f0
  | 1, 9 => 0xfff0fff0fff0fff0aaa0aaa0aaa0aaa00000aaaa0000aaaa0000aaaa0000aaaafefefefefefefefefefefefefefefefebbbbbbbb00000000bbbbbbbb00000000ddddddddccccccccddddddddcccccccc55555555000000005555555500000000ffffffffff000000ffffffffff000000f0f0fffff0f0fffff0f0f0f0f0f0f0f0
  | 1, 10 => 0xfafafafafafa0000fafafafafafa0000ffffffffff00ff00ffffffffff00ff00ff00ffffff00ffffff00ff00ff00ff00fafafafaaaaaaaaafafafafaaaaaaaaaaaaaaaaa88888888aaaaaaaa888888880f0f0f0f0f0f0f0f0f0f0f0f00000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | 1, 11 => 0xff00ff55ff00ff55ff00ff55ff00ff55aaffaaffaaffaaffaaaaaaaaaaaaaaaac0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaa8888888888888888aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffffffff00000000000000000000
  | 1, 12 => 0xffffccccffffccccffffccccffffccccf0f0f0f0f0f0f0f0fafafafafafafafaffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc0000000000fffffffffffffffffffffffffcfcfcfcfcfcfcfc0000000000000000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ff00cc00ff00cc00ff00cc00ff00cc00
  | 1, 13 => 0xffff5500ffff5500ffff5500ffff5500ffffffffffffffffffffffffaaaaaaaaffffffffffffffffaa00aa00aa00aa00ffffffffaaaaaaaaffffffffaaaaaaaa000000000000000055555555ffffffff05050505ffffffff05050505ffffffffffffffffffff0000ffffaaaaffff0000aaaa8888aaaa8888aaaa8888aaaa8888
  | 1, 14 => 0xcccccccc00000000cccccccc00000000cccccccccccccccccc00cc00cc00cc00fffffafafffffafafffffafafffffafa00ff00aa00ff00aa00ff00aa00ff00aaf000f000f000f000f000f000f000f000fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffff00000000ffff000000000000fefefefefefefefefafafafafafafafa
  | 1, 15 => 0x5555000055550000555500005555aaaaaa00aaaaaa00aaaaaa00aaaaaa0055554444555544445555444455554444f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8fffffffffff0fff0f0f0f0f0f0f0f0f0ffffaaaaffffaaaa0000000000000000
  | 2, 0 => 0xfffffffffffffffffaaafaaafaaafaaaffff0000ffff0000ffff5555ffff55550505050555555555050505055555555507070707070707070707070707070707ff00ee00ff00ee00ff00ee00ff00ee00aa00aa00aa00aa00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aa00aa00aa00050505050f0f0f0f050505050f0f0f0f
  | 2, 1 => 0xccccccccccccccccffffccccffffcccc0000ffff0000ffff0000aaaa0000aaaa000000000000000000ff00ff00ff00ff0000000000000000aaaaaaaaaaaaaaaaffffaaaaff00aa00ffffaaaaff00aa00ffffffffffffffffffffaaaa00000000ffffaaaaffffffffffffaaaaffffffff55555555505050505555555550505050
  | 2, 2 => 0x55555555550055005555555555005500ffffffffeeeeeeeeaaaaaaaaaaaaaaaa00003333000033330000ffff0000ffffff00ff0000000000ff00ff0000000000fffffffffafafafaaaaaaaaaaaaaaaaafffffffff0f00000fffffffff0f00000fffafffafffafffafafafafafafafafafaaafaaafaaafaaafaaafaaafaaafaaa
  | 2, 3 => 0xffffccccffffcccc0000000000000000ccccccccccccccccfcfcfcfcfcfcfcfc00000000000000000f0f0f0fffffffffeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafa55555555555555555500550055005500aa88aa88aa88aa88aa88aa88aa88aa88aaffaaffaaaaaaaaaaffaaffaaaaaaaa
  | 2, 4 => 0xfafafafafafafafaaaaaaaaaaaaaaaaa0f0f0f0f0f0f00000f0f0f0f0f0f000000005555000055555555555555555555babababababababababababababababa030303030303030303030303030303030000000000000000fafafafafafafafafffffffff0f0f0f0ffffffff00000000faf0aa00faf0aa00faf0aa00faf0aa00
  | 2, 5 => 0xffffffffffffffffeeeeaaaaeeeeaaaa00000000000000000000555500005555aaa0aaa0aaa0aaa0aa00aa00aa00aa00fafaaaaaf0f00000fafaaaaaf0f00000ffccffccffccffccff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaaff00ff00ff00ffffff00ff00ff00ffffeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
  | 2, 6 => 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffff0505ffff0505ffff0505ffff0505ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000ffffffaaffffffaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaffaaffaaffaaffbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa000000000f0f0f0f0f0f0f0f0f0f0f0f
  | 2, 7 => 0xffffffff55555555ffffffff000000000000ffff0000ffff0000fffffffcfffcfffcfffcff00ff00ff00ff00ff000000ffff0000ff000000ffff0000ffffffffffffffffff000000ff00000055005500550055005500550055005500aaffaaffaaffaaffaaffaaffaaffaaff0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
  | 2, 8 => 0xffffffffffffffffc8c8c8c8c8c8c8c80000000000ff00ff00ff00ff00ff00ffffffffffaaaaaaaafafafafaaaaaaaaacccc0000cccc0000cccc0000cccc000000003333000033330000333300003333050f050f050f050f050f050f050f050f00000000555555555555555555555555fff0faf0fff0faf0fff0faf0fff0faf0
  | 2, 9 => 0xfffffaf0fffffaf0fffffaf0fffffaf0ffffffffffffffffcccc8888cccc8888fafafafafffffffffafafafafffffffffffffffffffffffffafafafaaaaaaaaafff0fff0fff0fff0f0f0f0f0f0f0f0f0fffffffffffffffffafafafaf0f0f0f0fffffafa00000000fffffafa00000000ffffffffffccffccff00ff00ff00ff00
  | 2, 10 => 0xaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbafafafafafafafafaaaaaaaaaaaaaaaaccffccffccccccccccffccffccccccccffffaa0000000000ffffaa0000000000fcfca8a8fcfca8a8fcfca8a8fcfca8a8fffffffffffffffffaf0faf0faf0faf000007777000077770000777700007777
  | 2, 11 => 0xf000f000f000f00ff00ff00ff00ff0000000000ffffff0000000000ffffffaaaaaaaaaa00aa00aa00aa00aa00aa00ffffffffffff0000aaaaaaaaaaaa0000000f000f000f000f0f0f0f0f0f0f0f0ffafafafafafafafafa00fa00fa00fa0000000000000000000505050505050505f0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfc
  | 2, 12 => 0xffffffffffffffffff00aa00ff00aa00ffffffffffaaffaaaaaaaaaaaaaaaaaaffffffffffffffff4444444444444444fff0fff0fff0fff0faf0faf0faf0faf0ffffffffffffffffffff8888ffff8888ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0fcfcfcfcfcfcfcfca8a8a8a8a8a8a8a800000000000000003333333333333333
  | 2, 13 => 0xccccccccccccccccddddddddddddddddff000000ff000000ffffffffffffffffffff4444ffff4444ffff4444ffff4444ffffeeeeffffeeeeffffaaaaffffaaaa0000000000000000ffffaaaaffffaaaaffff0000ffff0000ffffaaaaffffaaaa55555555555555554444444444444444fffffffffffffffff000f000f000f000
  | 2, 14 => 0xaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000ffffffffffffffffffffffffaaaaaaaaffffffffbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaa8a8a8a888888888a8a8a8a888888888ccccccccccccccccccffccffccffccffbbbbaaaabbbbaaaabbbbaaaabbbbaaaacc00cc00cccccccccc00cc00cccccccc
  | 2, 15 => 0xffffffffffffffffffaaaaaaffaaaaaaccccccccffffffff00000000fffffffffffffffffff0fff0ff00ff00ff00ff00ffffffffff00ff00fff0fff0ff00ff00aaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffffff5555555500000000ffffffffffffffffffffaa00ffffaa000000ffff0000ffff0000ff000000ff00
  | 3, 0 => 0xffccccccffccccccffccccccffcccccc333333333333333333003300330033000000fff00000fff00000fff00000fff0ffffccccffff0000ffffccccffff0000ffff00ffffff0000ffff00ffffff0000000033333333333300003333333333338888888888888888aaaaaaaaaaaaaaaa55555555555500005555555555550000
  | 3, 1 => 0x3030303030303030f0f0f0f0f0f0f0fffffffffff00ff000000000000000000000055550000ffff000055550000ffffff00ff00ff00aa00ff00ff00ff00aa00faf0faf0faf0faf0aa00aa00aa00aa00f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffffff00ffffff00ffffaa00ffffaa00ffffffffffffccccffff0000ffff0000
  | 3, 2 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffffffffff0505050505050505f8f8f8f8f8f8f8f88888888888888888fffff8f8fffff8f8fffff8f8fffff8f8ffffffffffffffff0a0a0a0a0a0a0a0affffffffffff0000fffff0f0ffff0000ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000
  | 3, 3 => 0xffffccccffffccccaaaa8888aaaa8888ffffffffccccccccfcfcfcfccccccccca8a88888a8a88888a8a88888a8a88888ffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaafaaffaaaaaaffaaaaaaffaaaaaaffaaaafafafafafafafafa0000000000000000ffffffff00000000ffffaaaa00000000
  | 3, 4 => 0xfff0aaa0fff0aaa0fff0aaa0fff0aaa0ffffffffff00ff00aaaaaaaaaa00aa00ccccccccccccccccffffffffffffffffffffffff00000000ff00ff0000000000ffffffffffffffff0000aaaa0000aaaaffffffffccccccccaaaaaaaa88888888aaaaaaaaaaaaaaaafafafafafafafafaffffffffffffffffcccccccc00000000
  | 3, 5 => 0xf0f00000f0f00000f0f0f0f0f0f0f0f0ffffaaaaffffaaaaff00aa00ff00aa00f0f0f0f0f0f0fffff0f0f0f0f0f0ffff0505050505050505555555555555555505050505000000000505050500000000000000000f0f0f0f000000000f0f0f0fa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaffffccccffffccccffff8888ffff8888
  | 3, 6 => 0xf000f00ff00ff000f000f00ff00ffffffaaaaffff0000aaaaaaaa00000000aaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaafcfcfcfcfcfcfcfcfcfcfcfc0000000000000000000000005555555500000000fcfcf8f8fcfcf8f8fcfcf8f8fcfcf8f80f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a
  | 3, 7 => 0xffffffff00000000888888880000000000000505000005050000050500000505ffff000fffff000fffff000fffff000f00000000333333330000000033333333fafafafafafafafac8c8c8c8c8c8c8c8ffffaa00aa00aa00ffffaa00aa00aa00f0f0f0f0fff0fff0f0f0f0f0fff0fff0000000000000000055ff55ff55ff55ff
  | 3, 8 => 0xf0f0f0f000000000fffffffffffffffffffffafaffff0000fffffafaffff0000faf0faf000000000faf0faf000000000fffffffffcfcfcfcf0f0f0f0f0f0f0f0aaaaaaaafafafafaaaaaaaaafafafafa000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000
  | 3, 9 => 0xffffffffffffffffeaeaeaeaeaeaeaeafafafafafa00fa00fafafafafa00fa00ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00aaaa888888888888aaaa88888888888803033333030333330303333303033333fafafafa00000000aaaaaaaa00000000ffffaaaaffffaaaaffffaaaa00000000
  | 3, 10 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb000f000f000f000f000f000f000f000fffffffffffff0000ffffffff00000000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0ffffffffffffffffeeeeeeeeeeeeeeee88888888aaaaaaaa88888888aaaaaaaaaa00aa00ff00ff00aa00aa00ff00ff00ffffffffccccccccffffcccccccccccc
  | 3, 11 => 0xffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc0000000000005555555555550000555555555555aaaaaaaaffffffffaaaaaaaaaaaaaaaaff00ff33ff00ff33ff00ff33ff00ff33ffffaaaaffffaaaacccc8888cccc8888ff000000ffffffffff000000ffffffff
  | 3, 12 => 0xf0f0f0f0f0f0f0f0f0f0f0f0fffffffff8f88888f8f88888f8f88888f8f8888855555555555555555555555500000000fafafa00fafafa00fafafa00fafafa0005055555050555550505555505055555000000000000000000ffffff00fffffffff0fff0fff0fff00000000000000000ccccccccffffffffccccccccffffffff
  | 3, 13 => 0xfafac8c8fafac8c8fafac8c8fafac8c855555555444444445555555544444444aaa0aaa0aa00aa00aaa0aaa0aa00aa00fffffffffcfcfcfc0000000000000000fafaaaaa00000000fafaaaaa00000000fffffffffffffffffffffafafffffafaffffffffffffffff5500550055005500fffffffffffffffffa00fa00fa00fa00
  | 3, 14 => 0xfffffffffffffffff8f8f8f8f8f8f8f8fffffa00fffffa00fffffa00fffffa00ffffffffffffaaaaaaaaaaaaaaaaaaaa00ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fffffffffffffffff0000555500005555f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4ffffffffaaaaaaaaffffaaaaaaaaaaaa
  | 3, 15 => 0xaaaaaaaa8888888888888888888888880000000000000000ccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaffffffff00ff000000ff000000ff000000ff00005454545454545454545454545454545433333333333333333333333300000000
  | 4, 0 => 0xfffafffafffafffafffafffafffafffa030303033333333303030303333333330000000033333333333333333333333300000000000000000000ffff0000ffffffffffffccccccccffffffff888888880000000000ff00ff0000000000ff00ffabababababababababababababababab00ff00cc00ff00cc00ff00cc00ff00cc
  | 4, 1 => 0xffffffffffffffffffffaaaaffff0000fffffffffffffffffafaaaaafafaaaaa00005555ffffffff00005555ffffffff33333333333333330000000000000000fefefefefefefefeaaaaaaaaaaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaffffffffffffffffffffaaaaaaaaaaaaffffffffffffcccc0000000000000000
  | 4, 2 => 0xaaaaaaaa00000000aaaaaaaaaaaaaaaaff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00aaaa0000aaaa0000aaaaaaaaaaaaaaaaffffffff00000000aa00aa0000000000ffffffffaaaaaaaa0000000000000000f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fff0fff000000000fff0fff000000000
  | 4, 3 => 0xffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff0000555500000000000055550000000055555500555555005555550055555500ffffffff00000000cccccccc00000000aafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaaff
  | 4, 4 => 0xfffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff0000000000ff00ff0000000000ff00ff00000000ffffffff888888888888888888888888ff000000ff000000ff00ff00ff00ff00f5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0ffffeeeeffffeeeeaaaaaaaaaaaaaaaaffffffff00000000ffffffffffffffff
  | 4, 5 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffffffffffc0c0c0c0c0c0c0c0333333330000000033333333000000000f0f0f0f000000000f0f0f0f0000000000000000555555550000000055555555ffaaffaaffaaffaaffaaffaaffaaffaaffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeee
  | 4, 6 => 0xffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff03333000033330000333300003333000000ff00ff00ff00ff0000000000000000ffffff00ffff0000ffffff00ffff0000fff0fff0f0f0f0f0fff0fff0f0f0f0f0aaaaaaaaaaaaaaaaffffffffffffffffffffccccffffcccccccccccccccccccc
  | 4, 7 => 0xf0f0f0f0f0f0f0f0000000000000000ffffffffffffccccffffffffffffccccffffff00ffffff00ff00ff00ff00ff00ffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffffffffffffffffff000000000000
  | 4, 8 => 0xfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000ffffffffffaaffaaffffffffffaaffaaffffff00ffffff000000000000000000ffffffffffffffffcccc0000cccc0000ffffffffff00ff00ffffffff00000000fffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff00
  | 4, 9 => 0xffff0000ffff0000000000000000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffffff00ffffff00ffff0000ffff0000fffffffff000f000fffffffff000f000ffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffccccffffcccc0000cccc0000cccc0000cccc0000cccc
  | 4, 10 => 0xffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ffffcc00ffffcc00ffffcc00ffffcc00fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00ffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0fcfcfcfcfcfcfcfccccccccccccccccc
  | 4, 11 => 0xffffffffc0c0c0c0ffffffffc0c0c0c0fff0ff00fff0ff00fff0ff00fff0ff000f000f000f000f000f000f000f000f00ffffffffcccc0000ffffffffcccc000000f000f000f000f000f000f000f000f0fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fffffffffffffffffff0fff0fff0fff0
  | 4, 12 => 0x30303030303030303030303030303030ffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x400c1f0780b07580001003044070700060001701403008100618000100206c1a04c006000040640201c130018000140300815060006000170140400c10029800010030580201c00600005010030540a0018000100201c1404c00600012010030441000180003c0400c0201c0060000e010030340c02d8000140400c0a0240060000400c02020070198000140400c02004006
  | 6, 0, 1 => 0x17010030081b04d8000142f008070c4006000050c00400c020018000142f00c02040006000050a40201c2e0018000142d0b00201c006000050ac030a81000180005c05010290080760000e010030082809d8000140400c260200760000400810068130018000142500c02040006000040900201c0b0018000100308c0201c0060000508803008070018000142100807080006
  | 6, 0, 2 => 0x50f40300810001800014040643c0280060000501003034100018000ec050e80201c0060000500c0201c0b0e58000140400c1f0400060000500c020d01800180005c0400c020401360000400c3803407001800014370a40201c366000050c80201c18001800010030083504c00600005010030d00a00180005c05010030083360000400c0205413001800014040c807028006
  | 6, 0, 3 => 0x171280400c020a18000104b0080704c0060004a01003124020018000140412002040006000040c80201c1300180011c050103a0080060000400c4601c0b001800010030580d01c006000170140400c021158000100305807110006000050100310c101098000382d1040201c0b60140400c4000807001c000143f00c0201c00600005064020f018001800014190f80201c006
  | 6, 0, 4 => 0x400c02148510018000140400c50020076000050102901c0a00180013c210080704c0060001701419008070618000101600807068006000170140400c0206d8000140400c4e0980060004d010030080702d800014041300702c0060000400c160083c0018000100305802040006000170140406407029800010030584301c4260000400c020d013001800014030400a060006
  | 6, 0, 5 => 0x17014040e80201d8000380400c020401d6000030081b060130018000140400c330280060000501003034071598000100306c0a04c00600005010031240801d8000140400c59040006000170140400c0204180001429008070600060000400c0216013001800010030085701c5660000400c5500807075800010190083c04c006000050100310c071518000140400c53008006
  | 6, 0, 6 => 0x40a40201c130018000140400c020206260004701003184020018000100300828180006000050101907c0700180005c040640201c1360000500c0217c0b0018000143700c020403660140400c0201c5e001c0000c020401804c00600005010030085d0018000140400c021705b60000500c020cc1800180005c0400c160080760000400c100281300180005c05010030085a6
  | 6, 0, 7 => 0x400c1f01c06001800014041040204000600005010030086809d8000142500c2601c0060000519c660080700180012803008280600060000400c380080c0018000140400c65040006000050106412407001800010030083304c0060004a010030a00a00180001403008450600060006300c0201c0b0018000140400c45028006000050b40300810001800014040640d01c006
  | 6, 0, 8 => 0x50103a01c0a001800010030084504c0060000400c160080801d80005c050106e0080760000500c02040180018000140400c10028006000170140400807051800010030086d04c0060000500c021a01816d800014030081b060006000051b06b00c020018000140400c02020106000050106a00807001800014041a40201c00600005010031a00a16d8000140400c1b028006
  | 6, 0, 9 => 0x501003008740018000101901c0a04c006000050100201c0b1cd80005c05010020401a60000e010190080707580000c16008070600060000500c0216818001800010031c81101c006000050640201c2e0018000143a0080706000600005010030080b1c580001003058070280060003b1c003008070018000140400c5a02800600005010031bc0b00180005c0501019008076
  | 6, 0, 10 => 0x400c02168130018000140400c7b008006000040e80201c130018000140400c0702c7a6000050b419008070018000140400c021e4006000170140400c020558000ec7800c02040006000050106400810001800010030081004c0060000400c0201c77001800010030087604c0060000400c021d40b001800010030086804c5b6000190080706013001800010030081b04c006
  | 6, 0, 11 => 0x500c0206084001800010030088304c00600005010190080c0018000140201c14060006000052080201c0b00180001003058020d000600005010070281400180012881010030080060004a010030086800180001421008072000060000400c0201c0b1fd800010030087e04c006000050dc03008150d9800014040647d01c006000041f00201c130018000140400c430d0426
  | 6, 0, 12 => 0x5c05010190083c600005008100681800180005c0513c210080760000400c6501c06001800014040400a068006000050f80201c31001800014030f8020400060000400c5015c0700180005c0501003008346000170140412c0201d80005c05010320080760000400c85008070018000382d00c0d01c0b6
  | 7, 0, 0 => 0x50109001c0b0288f7000052380400c022340070003b22c0400c0201c00700005010030080723000700005010030080c22000700005010410080702c0070000522c0400c020f0007000472280400c0202c0070000400c0201c0b180007000052240400c0201c00700005010030080801c887000050100310c0b0f042700005010030081000042700005010031840201c0070000400c870580201c007000170140400c0201c867
  | 7, 0, 1 => 0x140400c0216800600005010030080b2640070001201003044070a00070000522c0400807068007000050100303407260007000050100301c9702800700000014040e80201c006000050104301c0b068427000470140400c02234007000050100314007028007000050109601c0b028007000052540400c0201c00700005010032500204000700093010030e00201c007000052480400c0201c00700005010032440201c007
  | 7, 0, 2 => 0x10030580201c0060000400c0201ca404c007000050f40300807260007000170140400c1f01c0b7000050100307c0728c00700005010032880201c00700005010030e0020f000700005010030080c02c007000a1014040640201c0070000501003008a027c0070000400c0201c9e04c0070000400c0201c9d04c0070000400c9c0080704c007000050100326c0201c007000050dc0400c0205400700005010032680201c007
  | 7, 0, 3 => 0x500c0201c97060007000052b82d00c0201c0070000400c0201cad04c00700005010032b00227c0070000500c50008070600070000500c0b0f00a0600070000501003008072ac007000052580201c0b0600070000400c0201caa04c00700005010480080b0f00070000501003008072a40070000501003008a827c007000170140400c0229c3c7000050100300807298007000052400201c0b0608f7000052940400c0201c007
  | 7, 0, 4 => 0x5010b900c020400070000501003164072e0007000052bc0400c3c028007000052bc042580201c0070000501003008072dc007000052d8040640201c007000052d40301c0b0280070000501003008072d0007000052cc040640201c0070000501003008b202c007000052c4040640201c007000050103800807068007000051b00400c022200070000501003008072c0007000052bc042400201c8f70003b1e003008072b4007
  | 7, 0, 5 => 0x400c0201cc304c0070000501003008073080070000501019008c101c00700017014043000301c0b7000052fc0400c0201c00700017014be010030080770000501003008072f4007000052f00400c0201c00700047010032ec0202c007000170140400c87008077000170140400c0d01c0b70000501c0b0281a06000700005010b9008070c4007000170140400c070a00a700005010031240702800700005010032e80201c007
  | 7, 0, 6 => 0x4a0100301c0b02800700005010030080733000700005010900080727c8f7000050100310c072604270000501003008cb32800700000010190080704c006000c9010030080727c00700005010033200702c00700005010c71980201c007000170143d00c0201c0b7000050100310c0702cc670000e0100307c0702c1d700047010030082804c007000050100301cc5028007000052bc0401c0a0680070140400cc400807158008
  | 7, 0, 7 => 0x5010c700c0801c0b7000052bcb500c0201c0070000501003008073440070000400c0201cd004c0070000e01003008072e01d7000050100327c3c02800700005010030080733c00700005010960080727c0070003b0140400c020400070001701403008070a01870000500c4900807060007000170140400c0201cce70000400c4e0080b04c007000050100327c10028007000052bc030083c06000700005010033340230c007
  | 7, 0, 8 => 0x170140400c020780b7000170140400c022203c7000d6014040640201c0070000e0100321c0201c1d70000e010030340702c1d7000050100727c0a068007000053540201c0b0600070000400cd40080704c0070000400c072e00a04c0070004f010030080704c0070000500c0201cc5060007000052bc0201c1a060007000050100301cd3028007000050100301c0b3480070000500c3e0080727c00700017014af01019008077
  | 7, 0, 9 => 0x500c072600a0600070000400c0201cdc04c007000050100301cdb0280070004a2bc0400c0201c0070000400c8701c0a04c0070000501048008072600070000509403008070a00070000501003008071500070000500c0227c3c06000700004368030080704c007000170140400c0201cd97000050dc030080702cd870000400c020a03c04c0070000500c0227c10060007000050100335c0201c0070004a00c0201c0b060007
  | 7, 0, 10 => 0xe30380400c0201c0b7000050100310c0702ce2700005010033848701c00700003008072e01804c00700004008070a01a04c007000052cc0400c07028007000170140400c0202c10700005010e001c0b028007000052bc0437c0201c0070000500c0201cd3060007000050100201cde0680070004a01003008c102c0070001701404008072201a70000501003310dd27c007000170148b01003008077000052d4030080727c007
  | 7, 0, 11 => 0x501021008073b4007000ec014040640201c0070000501003008073ac0070000501003008073a80070000e010030085701c0b7000052bc040a40201c007000053a40400c0201c007000050100331002040007000470140400c023a00070000539c0400c02234007000170140400ce6008077000050080727c1a060007000170140400c0202c3c70000400c0201ca704c00700005010e53900b028007000050dc03008072e0367
  | 7, 0, 12 => 0x4a010030080727c00700017014040080702c1a7000170140400c38008077000050ac030a8070a00070000e010030081e02c1d70000500c0201cdb060007000052bc04008073d0007000170140431cf301c0b70000321c0201c1804c0070000400cac0080b04c0070000500cf201c0b0600070003b3c4030080702c00700005010031640b0f000700005010033c00201c007000053bc0400c0201c007000ee0140400c02040007
  | 7, 0, 13 => 0x50101900807000f87000052bc04394023900070000300807060ce04c00700005010290080727c00700005010030984301c007000052bc043800201c007000170140301c0b028187000050105901c0b06800700017014041200201c0b700047010033dc0b02800700005394023900b060007000050100321c023d8007000052bc0400cf201c007000052cc0300807060007000053800201c0b060007000053d40400c020f0007
  | 7, 0, 14 => 0x42400201c0b04c8f7000050100300807018007000170140400c020a05b70000501003124020005b7000050100301cfe0280070000501003008073f4007000052cc0400c02054007000fc0140400cfb01c0b7000050100301cfa02800700017014af0100301c0a70000e010030080b0f01d7000170140400c0201c8d7000051ac0400c020f0007000053d4040080706800700005010033e40702c00700012010030440727c007
  | 7, 0, 15 => 0x51ac04008070680070000501003008ed1140070000400c0201c9704c0070000400c500080704c0070003b1e0960080702c007000170140400c0201d0270000400c0b0f00a04c007000042580201c0b04c00700005010033c80727c0070004700c023dc0b0600070000e0140400c0d01c0b7000050100301d01028007000050100300807400007000052c4210080727c00700005010030083c3fc007000170140400c02040007
  | 7, 1, 0 => 0x500c0201cfe060007000050100300807410007000052bc0440c0201c0070000500c0201cfa06000700017014af00c0201c187000050100201c1a3fc00700005010e5008e427c0070003b1e00300807220007000050b403008072e0007000050106400807220007000030f80201c0b04c007000472bc0400c023dc00700005010e00080727c007000050100301c310280070000e0100201c0b0681d70003b0148100c0201c007
  | 7, 1, 1 => 0x50100316407260007000050b40321c0201c007000050b4030340702c007000050dc030080b0f03670000542c0400c0201c007000030080b0f01804c007000054280400c0201c0070000500c0201d01060007000054240400c0201c007000050100300807420007000050100341c0201c007000170140400c0727c0a70000401c0b0281a04c007000054180400c0201c00700005010033c0f201c007000050100300807414007
  | 7, 1, 2 => 0x4480501003008070a000800005010034440201c0070000400d100080704c0070004701003008f727c0070001701003008070a01370000400c490080704c007000050100310c020d0007000170150f010030080b7000af010030083c04c0070000500c0201c184380070000400cc43740b04c007000050100201c0b4348f70000400c0201c0b04c007000b500c0201c0b04c0070000500c0201c31060007000050100301d0c028007
  | 7, 1, 3 => 0x5010030080745c00700005010030080745800700005010031540201c007000050100307c070a00070000500c0201c0b4540070000500c0201d0c0600070000400c0201cc504c0070140400c0201c98000e28000af0100201c1a04c007000170140400c19008077000d60111401c0b02800700005010030080744c007000050dc0201c0b06836700017014030080727c18700005010030089f0cc0070000201c0b0681804c007
  | 7, 1, 4 => 0xd64500201c0b06000700000014040080705000600005094030080727c007000170140400c5901c0b700005010030080727cf8700005010030080702d1d70000400c0227c3c04c007000050100301d1c028007000050100346c0702800700005010031c80201c0070000400c0227c1004c0070000501003008074680070000e01003008072601d7000170140400c0201d197000050100300807460007000170140400c0201ca37
  | 7, 1, 5 => 0x501003008074940070000501003009240f0007000470140400c021a000700005010033740b48c007000170140400d22008077001210140400c4301c0b7000d62bc044500201c007000040080727c1a04c00700005010034800201c007000050dc030080702d1f700005010030080729000700017014f5010030080770000400c0201cd304c007000170140400d1e0080b7000ec01003008070180070000400c072600a04c007
  | 7, 1, 6 => 0x3008072601804c0070000400c024a00704c0070000400c0201cdb04c0070000501041008072e00070000501003009270f0007000170140400c0201ce870000400cf201c0b04c0070000501003008560f0007000050b4030080b0f0007000050100301c0b498007000b10840201c0b04c0070000500c0201d1c060007000050101921c0201c0070000500d1b008070600070004701481010030080070000501003034070a0007
  | 7, 1, 7 => 0x170140400c0201cff700004394023900b04c007000170140400c024303c7000050100313802220007000050ac030a80727c007000b3010030080704c00700005010034b00201c007000043800201c0b04c007000050112b21c0201c007000050dc0300807260367000050100301c0a218007000170146b010030080770012a014040640201c00700005011290080702c0070000e010030080728c1d7000050f403008070a0007
  | 7, 1, 8 => 0x400c0204407018007000050100300868040007000170100301c0b028137000d6011140080727c0070000501003009310f0007000050104121c0201c007000050100201d2706800700005010410340702c007000051c00400c0201c007000050100301c0b4c000700005010030092f01c0070000501003008074b80070000501048008074b4007000050100201c56068007000050b40201c0b0680070000e0140400c02040007
  | 7, 1, 9 => 0x400c024dc0704c007000054d80400c0201c0070000501003008ed0f0007000c9010900080702c0070000500c0201c860600070013500c0201c0b4d0007000050bc030080727c0070001701404008074301a700000014040640201c006000052040400c020f000700005010030080c2e0007000054cc0400c0201c0070000501003008100280070000501003008680f000700005010030080801cb870000501003008074c8007
  | 7, 1, 10 => 0x522c040640201c00700005010034ec0201c9f7000050100201ced068007000050100310c070a04270001700c0201c0b06013700005010870083c06800700005204040080706800700005010032880d01c007000050100329c3c028007000050100321c0203000700005010030340c02c007000170140400c0201d3a7000050100300856168007000050100201c68068007000170140400c0201d3970000400c0201d3804c007
  | 7, 1, 11 => 0x5204040e80201c0070000400c0201d0104c0070000500c025100b50c00700005010030082e04000700005010033100230c00700005010030080750800700005010030080750400700005011400640201c0070000501003008074fc0070000500c0201c0b4f80070000400c0201cfe04c0070000400c0201cfa04c007000172bc0400c0201c137000170140400c023d80b7000050113d0080702c007000034f00201c0b04c007
  | 7, 1, 12 => 0x501003008ca0f00070000501003530020200770000400c0201c3104c007000000140400810068006000050100321d4b01c007000050b403008072600070002500c0201c0b04c00700005010035280201c0070000500c0229c3c060007000055240400c0201c00700005011480080702c00700005010030080751c00700005010032b002220007000050100201c0b518007000051b00400c022e000700005010035140201c007
  | 7, 1, 13 => 0x40840201c8804c0070000400c020a01314400700005010035440201c0070000500c0d01c0b060007000050100201cca068007000050100300807540007000051ac7800c0201c0070000500c070a00a060007000170140400c6600807700047010030e00201c00700017010030080727c1370000501048008070a000700005010410080b0f00070000553c0400c0201c0070000501003008075380070000400d4d0080704c007
  | 7, 1, 14 => 0x50100301cd902800700005010030080755800700005010030780b02800700005010032203c028007000050100301d5502800700005010030080802c3c70002b00c2a01c0b04c007000050100307c0727c00700005010030095402c007000052bc0400c0d01c0070000554c0400c0201c007000052403e0080702c8f7000052bc040640702800700005010030340734400700005010035480201c0070000400c0201d0c04c007
  | 7, 1, 15 => 0x52bc190080706000700005010072200a068007000050100300807570007000050100301c0b56c007000050107800c02040007000170140400c022e03c70000522c0400c0702800700005010035680201c00700005010020200702c1a70000501003008075640070000400d5801c0b04c0070001701557010030080770000500c3e00807220007000170140400c0201d277000170140400c0201c567000170142d00c0201c0b7
  | 7, 2, 0 => 0x5010030981101c0070003b014040640201c0070000500c020780b06000700005010030080725c0070000500c022203c06000700005010030340727c007000050dc040a40201c007000050100302c3c0280070000400c0201d1c04c00700005010030080b5805b70000400d1b0080704c007000050100302c10028007000050100201c0b57c0070000400c0201c0b57800700005010410080757400700005010020300b068007
  | 7, 2, 1 => 0x170140400c0201ced70000400d3b0080702c1370000558c0400c0201c007000050f4030080727c007000052bc0400c02078007000055880400c0201c007000170140400c870083c70001701481010030080770001701404008072e01a7000050100300807584007000050100201cab06800700005010032b04302c007000170140400c0201c68700005010c000c0727c0070000500c0201cd9060007000470140400c02040007
  | 7, 2, 2 => 0x50ac0400c2601c007000050100300828000277000170140421c0201c1a70000501041008072600070000500c0202c3c0600070000501003008cc0f00070000e0b4030080702c1d70000500c0202c1006000700005008072201a060007000050100702c0a06800700005010030e0070280070000522c030080706000700005010030080759400700005010035900201c007000000140400c020540060000539c044ac0202c007
  | 7, 2, 3 => 0x501003008075a400700005010030a00a0005b7000050080702c1a0600070000500c380080706000700005010030081e27c00700005010c75a00702c00700017014040640201c0b7000050100359c0201c007000050100301c8d0280070000005c05010030081060000400c0201c8604c007000052bc0400c020f0007000050100300807598007000051b0040080b0680070000501003008d10f0007000052bc0400c02040007
  | 7, 2, 4 => 0x17014044ac0201c0b70016e0140400c0201c0b7000050100300807314007000052bc0400807068007000055b40400c0201c007000055b00400c0201c0070000400c0201c5204c00700005010030080c2600070000501003164070a0007000055b0b500c0201c007000050100201cd1068007000055ac0400c0201c00700005010031404301c00700005010030080801c98700005010193100201c007000170156a01003008077
  | 7, 2, 5 => 0x400c1f01c0b04c00700005010030097202c00700005010030089f0f000700017014041040201c0b70000500c0201c8d0600070000501003009710f00070000400c025c00b04c00700005010030089f040007000053d4040640201c00700005010030096f27c0070000501003098020f0007000050100346c020d000700005010d50080702c007000170140400c0201cca7000050100310c0727c427000120100304407220007
  | 7, 2, 6 => 0x501064008072e000700005010c73cc0727c0070000e01003008070a01d70000501090008070c40070000539c6b00c0201c0070000501026008070680070000400c0201d7704c0070000400c0201c0b5d81d70000400c0201d7504c007000050109000c020400070000400c0229c3c04c007000052d4033100202c0070000501003008075d00070000501003138025cc0070000500c020a0180005b700005010df0080702c007
  | 7, 2, 7 => 0x5010480080727c00700017014040640201c0070000400c070a00a04c007000051b00400c0226000700017014040080b0f01a7000170140400c020300b7000170140400c072200a70000501019008073fc007000050100201c0b3d000700005010031244301c0070000501003008075e8007000055e40400c0201c0070000500c0201c0b5e0007000050100321c023045b7000050100201c9f0680070003b1e003008072e0007
  | 7, 2, 8 => 0xe010410080702c1d7000050100300807170007000052cc0400c0201c0070000400c0201c0b5f8007000050117d0080702c007000043000301c0b04c00700005010030640702800700005010c700c4901c00700005010030f00a4e00070004a010033100202c007000be010030080704c0070000500c0727c0a0600070000400c870080704c0070000400c0d01c0b04c007000050117c0080702c0070000501003008075ec007
  | 7, 2, 9 => 0x3008070a01804c0070000501003008060f00070000501007029380680070000400c0201cce04c0070000400c0202c1b04c007000170140400c0201d817000050100300810000367000170140300807220187000170140400c0702c0a7000050100301d19028007000050100300806040007000050100301ca30280070000539c0400c02040007000050100300807600007000050117f00c0201c0070003d00c0201c0b04c007
  | 7, 2, 10 => 0x400c022203c04c0070000500c3e008074040070000400c023141b04c007000050100201c0606800700005010030080b618007000170146c010030080b70000e010030080c02c1d7000af010190080704c0070000500c0201c0b61400700005610af00c0201c0070000560c030080702c00700005010030080b6080070000500c1900807060007000050dc03008070a0367000170140400d4b01c0b70000400c160080727c007
  | 7, 2, 11 => 0x17014af0100300807700005010036280201c007000050100301ce8028007000170140400c022603c7000056240400c0201c007000170140400c0201cd17000050104b21c0201c00700005620030080702c007000052cc040a40201c0070000509403008072200070000400c0201cd904c007000170140461c030080b700017014030080702c1870000500c0201d190600070000500c0201ca30600070000400c020780b04c007
  | 7, 2, 12 => 0x400c0202c3c04c007000050100301c0b63c007000052b80400c0201c0070000400c0202c1004c00700005010900080702d8e7000050100321c020d000700005010030080763400700004008072201a04c0070000e0100301c0b0281d7000051ac0400c070280070008b010030080704c007000052bc046300201c00700005010030080762c00700012010030e00201c0070000400c4301c0b04c427000170140400c0201c107
  | 7, 2, 13 => 0x50ac030a8072200070000431cf301c0b04c007000ee01003008070180070000500c0201ce80600070000501003138022e000700000014040c80201c006000050100301c0a64c00700005648030080702c007000170140400c2600807700005010030080743800700005010035340201c007001910159000c0201c0b70001701404008072601a70003b1e0030080b0f000700005010640080b0f0007000050100301c0a3fc007
  | 7, 2, 14 => 0xe01003008073441d7000050b403008070a000700005010030081b04c007000056600400c0201c007000170140400c0201d9770000501003008076580070000400c023143c04c007000170140400c0201c9f70003b1e00201c0b068007000000140412c0201c0060000e00c0201c0b0601d7000040080702c1a04c0070000400c380080704c007000051ac0300807060007000050100300807654007000056500400c0201c007
  | 7, 2, 15 => 0x5670030080702c00700004008073141a04c00700005010030080766c00700005010033100801c0b7000120100315c0702c0070000301c0b0281804c00700005010031640727c007000050100201d9a068007000050100301d3a0280070000e2bc0400c0201c1d7000000140400c020d0006000050100301d39028007000041200201c0b04c0070000e010030080c02c00700005010030080727d9970000500c0201c183fc007
  | 7, 3, 0 => 0x170140400c070293870000501003008100600074840501003008070a0008000050b4410080702c007000470140400c0230c0070000e014040640201c0070000400c020a0130005b7000050100201d18068007000af0100301c0a04c00700005010033d80b0280070000400c0201c8d04c00700005010030080767c0070000501003270020f000700005010036780202c00700005010032b002674007000120140400c02040007
  | 7, 3, 1 => 0x5094c700c0702c007001a50140400c020a0007000000144f0840201c006000af00c0201c1804c0070000500c023d80b06000700005010030081004c007000d6011a40080702c0070000500c0201c1868c007000050100300807688007000170140400da1008077000050100346c0201c0070004701003009a002c0070000e010030080727c1d7000050109c008070680070000500c0201d3a0600070000500c0201d39060007
  | 7, 3, 2 => 0x5010c02400702c007000050b4030080c02c0070003b1e0030080726000700005010031980702800700005010640080726000700017014e700c025100b70000501003008076ac007000052cc0400c0201cf870000400c1101c0b6a8007000170140400c0201da97000056a00400c0201c0070000400c0727c0a04c00700005010032b0022e0007000170140400c0201c06700005011a700c0201c007000050100300807698007
  | 7, 3, 3 => 0x50dc030080727c367000050100301c56028007000050b40301c0b0280070000501003008070700070000501003008d00f0007000030080727c1804c007000470140400c02370007000050100301c0a6c0007000170100300807220137000170140400daf01c0b70000001404064020f000600005010036b80201c007000050f4900080702c00700005010036b40702c0070000501003008076b0007000052bc0400c023d8007
  | 7, 3, 4 => 0x400c0201ca304c0070000501003008072000070000501003350020f0007000170140400c074300a7000050104e0080b06800700005010032e03c0280070000513c0400c020f00070000501041008070a0007000050100307c072200070000501003008076c80070000501003008f627c00700005010036c40201c0070004701404008280680070000501003008072180070000400c190080704c0070000500c6600807060007
  | 7, 3, 5 => 0x500c0201c560600070000400c5901c0b04c007000050100301c680280070000500c3e008072e0007000050109021c0201c8f70000500c0201db406000700005010033102601c0070001701404008074e41a70140400db30080702c008000050100300807148007000170ec7800c0201c0b700017014041900201c0b7000050100201cd006800700017010030080702c1370000400c0201d1904c007000051ac3700c0201c007
  | 7, 3, 6 => 0x500c022e03c060007000052bc2d00c0201c00700005010030080c0a00070000501003008076d8007000f5010030080704c007000050100301ced028007000170100300807314137000050b403008073440070000400c0201db504c00700005010030080801c28700005010d400807068007000050100321c3c028007000052040400c0702800700005010072e00a0680070000513c0400807068007000050109621c0201c007
  | 7, 3, 7 => 0x170140400c9c0080770000500c870083c06000700005204030080706000700005008072e01a060007000050f403008072200070000500c0201c680600070000400c0201ce804c007000050dc0400c02040007000052bc0400807050007000050108701c0a0680070000e010030080702c277000050100201c0b6dc0070000501003008075d400700005010030340722000700005010031401101c007000170140300807430187
  | 7, 3, 8 => 0x50100310c02040007000050b4030080727c0070000400db901c0b04c0070000501003008076e00070000400c0201cff04c00700005010030340702c007000052d40321c0201c00700005010410080c02c007000050101901c0b0280070000500c0201ced06000700005238040640201c007000000140400c10028006000050117f00d3b008077000170140400c0201c9e7000170140400c0201c9d70006b010030080704c007
  | 7, 3, 9 => 0x501003164072b400700005010025500b0680070000501003008076ec00700005010031241101c007000051b00400c020a0007000050100301cca0280070000500c020f018338007000050112b01c0b028007000170140400c0201cad70000521c0201c1a060007000056e80400c0201c00700005010ac0080b0680070000e01003008070180070000400c38008070001d700005010031380226000700047014040640201c007
  | 7, 3, 10 => 0x500807068183380070000400c0201d3a04c0070000501003008076fc00700005010030081025c0070001201003044072e00070000400c0201d3904c00700005010030096f25c0070004a0100321c0201c0070000501003008076f8007000050640201c0b060007000050104101c0b028007000053d40412c0201c007000056f4030080702c0070000501003008286f000700000014030081006000600005010c700c02040007
  | 7, 3, 11 => 0x500c0201cca0600070000501003008c506c0070001711c0501003008287000054ac0201c0b060007000470140400c49008007000170140400c0201cc37000050840201c0b708007000051ac040c80201c00700005010035300201c0070000400c0201c0b705c07000052bc040640201c0070003700c0201c0b04c3670000501003008970f00070000501003140020f0007000050100310c0722042703805010031240201c008
  | 7, 3, 12 => 0x170140400c0201cd07000050100201c9706800700005010037140201c007000050105000807068007000050100b0f00a068007000051040201c0b06000700005010037100702c00700005010030300b028007000052bc044ac0201c0070004a0140400c020a0007000170140400c4e0080b70000400c0201dc304c0070000500c3e0080b0f00070000400c023d80b04c0070000005c0501019008076000050100300807554007
  | 7, 3, 13 => 0x170140400cd40080770000400c1610c0201c007000050114000c0201c007000170140400c072e00a700005010031940727c007000170144f01003008077001c70140400c0201c0b7000050100321cf201c00700005010030096f02c007000050f40310c0702c007000050f80201c0b068007000052bc041040201c0070000522c0400c0201c0070000501041008073440070000501003008100001d7000057180400c0201c007
  | 7, 3, 14 => 0x501003008680005b70000400c660080704c00700000014040a40201c00600005010e521c02390007000050080b0f01a0600070000500c020300b0600070000500c072200a06000700017014043680300807700005010032500201c007000170140400c020a03c70000501003124020f0007000057200400c0201c00700005010e021c0201c00700005010480080722000700005010032b00226000700005010190080727c007
  | 7, 3, 15 => 0x50104900807068007000052043700c0201c007000051b00400c0272c0070000501003008c50f0007000052bc040083c068007000052bc0400c0203000700005010030e00201c007000170140400c0201cdc700005010030080b72800700005010030080c344007000170140400c8701c0a7000050100300807724007000052040400c020005b7000050112b0080727c007000050f4030080736c00700005010900640201c007
  | 7, 4, 0 => 0x50100301cd10280070000501003009740f00070000500d4b01c0b0600070000400c0201d2704c007000050100201cc5068007000470100321c023dc00700047014043800202c0070000400c0201c5604c0070002d00c0201c0b04c007001cd014047300201c0b700005010030082a040007000170140400c0201ca7700012010030440736400700005010410080727c0070001701403008072e01870001701404008070a01a7
  | 7, 4, 1 => 0x539c040640201c00700005010030080c27c007000052bc0400d4b01c00700017010030080743013700005010030080801c9f70000400c022e03c04c00700012010030440b0f0007000050100227c1006800700005010030089f264007000050100301c100280070000501003009cf01c00700005010037380201c0070003b0142100807220007000170140321c0201c18700005010032603c028007000170140400cac0080b7
  | 7, 4, 2 => 0x400c870083c04c00700081010030080704c00700004008072e01a04c007000120101101c0b068007000170140300807060ce70000400c0201c6804c0070000400c0201dd204c0070000400c0201dd104c00700005010072600a0680070000400c160080702c0070000500cc801c0b060007000057400400c0202c0070000509403008072e000700000010030081b04c0060000500c3e00807260007000050100227c3c068007
  | 7, 4, 3 => 0x400dd80080702c007000173240400c0201c0b7000052cc0400c020f0007000470380400c020a000700005010030080775c0070000500c0201c100600070000400c0201ced04c007000052cc0400c020400070000500c022603c06000700005010f301c0b758007000050100309807028007000052c40400c020400070000500c0201cd10600077540501003008070a000800005010037500201c0070000501003009d3040007
  | 7, 4, 4 => 0x421c0201c1a04c007000170140400c0b0f00a70000477c030080702c00700017014042580201c0b70000501003008077780070000400ddd0080702c007000050100352c0727c007000050100300807770007000ec22c0400c0201c007000050104810c0702c007000050100301d970280070000400c0201ddb04c00700005011da0080702c007000000140400c020cc006000050100300807764007000050100301c9f028007
  | 7, 4, 5 => 0x10030081004c00600017014030f80201c0b7000051b00400c0227c00700005010961640702c0070000500c26008070600070003b014034ec0201c0b7000052bc0400c0205400700005010900080702de17000052cc04008070680070000501003008c1040007000050ac030a8072e00070000400c027800b144007000470140400c023e800700005008072601a060007000170140400c0201c977000170140400c50008077
  | 7, 4, 6 => 0x44ac0201c0b04c00700017014030080b0f018700005010037900201c0070004a39c0400c0202c007000050100316407220007000ec010030e00201c0070000500c0201d97060007000050118700c0227c0070000500c0201c9f060007000170140401c0b0281a700005010030080778c00700005010030080702de27000040640201c0b04c0070003b1e003008070a00070000501064008070a0007000050100300807378007
  | 7, 4, 7 => 0x5010037a00201c007000041040201c0b04c007000170140400c4900807700005010030081527c007000120100304407260007000d60140400c0204000700017014af010030083c7000170140400cc43740b7000170140400c0201c0b7000050100379c0702c00700005010037980201c00700017014b500c0201c0b70000501003008077940070000560c0201c0b0680070000400c0201cca04c007000d60111421c0201c007
  | 7, 4, 8 => 0x170140400c0201cc570000501064008077b400700005094030080b0f000700017014af0100201c1a700005010030080702dec70000e01003008072201d700005010037ac0201c007000057a80400c0201c007000170156b010030080770000501003008077a4007000050100346c0711000700005010030580201c007000050100301c06028007000170140201c0b068187000050100300807080007000170140400d10008077
  | 7, 4, 9 => 0xec0140400c020400070000500c0201c06060007000170140400c0227c3c7000040080b0f01a04c0070000400c020300b04c0070000400c072200a04c007000057c00400c0201c007000170140400c0227c1070000400c020200702c137000171280400c0201c0b700005010037bc0201c0070000501003008077b80070000501003008c102c27700005010034880201c00700012014040640201c0070000539c0400cf202c007
  | 7, 4, 10 => 0x50dc0400c0201ced70000400c0702c0a04c007000050ac030a80b0f000700005010190080704c0070000400c0201c1b04c00700017014040080727c1a70000501003008073fc0070001701003008072e0137000170480400c1101c0b7000170140400c0201cd370000e010030080702c1d7000050100310c0201c56700005010033040b0285b7000170140400c072600a700005010037c40201c007000050940201c0b068007
  | 7, 4, 11 => 0x5010037dc0201c007000170140400c0201cdb7000050100307c072e0007000057d80400c0201c007000170100321c0201c1370000501003008077d40070003b014c000c0702c007000170140400cf201c0b7000050100201c0b7d00070000400d4b01c0b04c00700005010074e40a068007000050dc030080722036700017014b10840201c0b7000050100301c0b7cc4270000501003008077c800700003008072201804c007
  | 7, 4, 12 => 0x400c073140a04c007000050100346c020400070006c010030080b04c007000050ac6b00c0201c00700017014b30100300807700017014043800201c0b7000050ac2a01c0b0680070000501003008440400070000501003008077e400700005010030080b7e000700005010034454b01c007000050100346c4301c4270000500c023040b0605b7000170140300807260187000170140400c024a00770000500c3e008f602c007
  | 7, 4, 13 => 0x1a50140400c027f80b7000000140400c0211400600005008074e41a0600070000400dfd01c0b7f000700005010df008073fc0070000461c030080b04c007000056a00400c020400070000539c030094427c007000030080702c1804c007000050100300811040007000050100346c020f00070000501003008077ec007000052bc0400c023045b70001701404394023900b7000050100201c887e80070000501003138020a0007
  | 7, 4, 14 => 0x3008073141804c007000050111b00807068007000050100301c9e028007000050100201c0b800007000050100301c9d028007000052cc03008070b80070000501003034072e00070000509403008072600070000400c0201c1004c0070000513c040640201c0070000501003008071581d7000af010030080704c0070000400c022603c04c00700005010030080c7fc0070000400c0201cd104c0070000400c023dc0b6f0007
  | 7, 4, 15 => 0x400c260080704c007000050100310c0702de17000050100321c0d01c007000050100301cad0280070000500c0201c0b8103670012a22c0400c0201c007002030140400c020400070000501003008c127c5b7000050ac0400c02040007000050f403008072e000700004008072601a04c007000044500201c0b8080070000501003008078040070001711c0400c023dc0b7000170140400c0201d387000170140400c024dc077
  | 7, 5, 0 => 0x170140400c0201d017000050b40300807220007000050100307c1e02c0070000400c0201d9704c00700005012071980201c0070003b1e0030080727c00700005010640080727c00700005010030080b8180070000400c0201c9f04c007000001280400c020a00060000500c0201c9e0600070000500c0201c9d06000700005010030080b814007000170140400c0201cfe7000170140400c0201cfa700005010030083c218007
  | 7, 5, 1 => 0x58240400c0201c00700000014040640702800600005010030080702e087000052bc0412c0201c0070000501003008076c0007000470140400c28028007000050100301cc30280070000500c0201cad060007000170140400c0201c317000050dc040640201c007000170142500c0201c0b7000050100201c8606800700005010032b0020a00070000400d1b0580201c00700017010030080b0f0137000050ac030a807260007
  | 7, 5, 2 => 0x50101f01c0b0680070000513c0400c070280070004701403008280600070000500c0201cc306000700017014040840201c8870000400c070293804c007000050101910c0201c007000050100321c02078007000052cc3700c0201c367000050100310c072e0427000050b4030080702c007000050100307c0b0f000700005010030080782c007000170100201c0b0681370000501003008076d00070000400c0201e0a04c007
  | 7, 5, 3 => 0x50100321c020f000700005010030340b0f0007000e700c025100b04c00700017358044500201c0b7000120140400c0801c0b700005010030080783400700005010030a03c0280070000400c0201c0604c007000050100321c020400070000501003008280020c7000000140400c021a05b60000501003008074c400700000014190080706000600005010c70640201c007000170142b00c2a01c0b7000000140400c0206c006
  | 7, 5, 4 => 0x5010030080784c0070000500c072e00a0600070000513c030080706000700005010070a00a06800700005010030080727e127000050f4030080b0f000700005010030080776c0070000501048008072e0007000050100301cdc0280070000500c3e008070a000700005010038440201c007000d6012100080702c00700005010030083427c0070000583c0400c0201c00700005010038380201c007000052f80400c020f0007
  | 7, 5, 5 => 0x50100346c0201d997000470100300a1a02c007000050100201e190680070000500c020a03c060007000050100300807860007000050109052c0702c007000170140400c0201e177001a505c0501003008287000052f80400807068007000050108700807068007000050100d01c0b068007000050100301ca7028007000170140400c0201d1c7000048580201c0b854007000170140400c0201e147000170140400d1b008077
  | 7, 5, 6 => 0x501003008078840070022087c0400c0201c0b70000501003008078780070007800c0201c0b874007000052bc04064020f00070000501041008072200070000500c0201cdc060007000050f40201c0b068007000050100300807870007000000140400c0204000600005010030080786c00700109010030080704c0070000400c0215c072600070000400c023040b04c5b70000501019008070001d7000170100300807260137
  | 7, 5, 7 => 0x50100300807890007000170140488c0201c0b7000050100307c0726000700005010038880201c00700004008074e41a04c00700005011872400202c0070000500c0201ca7060007000041900201c0b04c00700005008070a01a06000700005011670640201c00700005010031380227c007
  | 8, 0, 0 => 0x140400c020200702dc00014370100300807220008000050ac0400c0201c9f0020000140400c8701c0b028008000d6010030080702c130020000140400c0201c0b00212800005010030080702d4300200011c0501003008072e00080000501003009e001c0b00200000005010410080702c0070000501003008070a00010a0000140400cd40080702c00800005010030080702dc100200001003008073900b04c008000050107800c0201cb8002000014040080702c0a068008
  | 8, 0, 1 => 0x140400c0702c0a001c00010030080702c130005b80000500c0201c0b06226002000038050100300807260008000ec010030080702c130020000140321c0201c0b060008000050dc0400c0201c0b002000000170140400c0201cb870000400c0201c0b068130020000140400c430080722000800005010030080702e250020000140400da40080702c00800000014040080b0f01a001c0000005010030080c02c007000000140400c072200a001c0011c050100321c0201c008
  | 8, 0, 2 => 0x5010030080702e04002000000051b00400c0202c00700004394030080702c130020008a005010030080702c0080012a014af01003008070020000140400c430080702c0080000005c050100321c0201dc000140400c87008070f00080000501003008076800b002000000050100352c0702c0070000501003008072600a002000014af0100321c0201c00800000014030080722018001c0035805010030080727400800005010c700c0201c880020000140489c030080702c008
  | 8, 0, 3 => 0x1703805010030080702e0000140400c0201c0b25c008000000140400c0201cd1001c000140400c870080727c0080003b0140400c0201c2800200003805010030080728c008000170140400c0201d4402e000014048a80301c0b028008000050107800c0202c3c002000000050118700c0202c007000050109000c0201cb80020000000500c0201c0b060007000058a40400c0201c0b0020000140431c030080702c00800005010033c80201c0b00200069405010030080702c008
  | 8, 0, 4 => 0x140400c2600807001c0011c050100201c0b0680080000501003008c101cdc0020000162a00c0201c0b0600080000001404008072601a001c000140400c0201c0b000d8800005010780080702c1a002000014042400321c0201c008000170140400c0201c0b02a00011c05010030080b0f000800005010030080702daa00200000005010030080704000700005010030080722000076000000052bc0400c0201c0070000400c020440702c130020000000501003008980f0007
  | 8, 0, 5 => 0x5010900080702c0023e0000140400c0201c0b75800800005010030082a01c88002000000170140400c0202c3c700005010c700c4301c0b0020000140400c0201cb8000368000000140400c0201d97001c00014af010030080b0f0008000000140400c0201c9f001c00014af0122a00c0201c0080000539c0400c0201cb80020000ac0400c0201c0b04c008000052cc3701003008070020000140400c0201c0b0001d800005010030080702e2b002000014af22c0400c0201c008
  | 8, 0, 6 => 0xd6014042400201c0b0020000140400c0227c0b0f0008000050122a00c0201c9f0020000140400c0227c0b040008000c90140400c0201c0b0020000140400c0201c9f00042800005010030080702e2d0020003f005010030080702c0080000005c050100201c0b069c000140400c020300702c00800005010c700c0201cdb0020000140400c0201cc502c008000052bc040080702c1a0020000140400c0201c0b8b00080000539c0400c87008070020000140400cc4008070a0008
  | 8, 0, 7 => 0x50100300a3001c0b00200005c0501003008070a000800000014e700c025100b001c0005c050100300a2f01c0b8000000140400c0201c06001c00014040080727c0b0680080000501003008078b80b00200005c0587c0400c0201c0b800047014e7010030080b00200011c050100300807260008000052c40400c0201c8800200001404240030080b0f0008000052bc0400c0201c8d0020000ec050100301c0b028008000050107800c0201c98002000000050100301c0a4e0007
  | 8, 0, 8 => 0x3b014af010030080700200005c050107800c0201c0b8000052d80400c0201c0b002000644170140400c0201c0b800000010030080722013001c000140400c0201c0b6f0008000052cc0400c0201c0b002000014b1010030080702c008000050120700c87008070020000140400c0274c0702c008001d50140400c0201c0b0020000ec0500c0201c0b060008000051b00400c0201c0b0020000140400c02304072200080000400c870080702c13002000014042400201c0b068008
  | 8, 0, 9 => 0xec7800c0201c0b001c0012805010030080702c00800000014041900201c0b001c000000400c0201c0b04c0070000501003008c101c0b0020000480501003008072e00080001711c05010030080702e00001404394900080702c00800005010030080b0f0000da0000140400cc401c0b028008002200140400c0201c0b0020000000501003008c102c5b70000005c050100300807261c00014e7010030080b0f0008000050100310c2a01c0b002000014042e4030080727c008
  | 8, 0, 10 => 0x50109000c0201c9800200005c052bc0400c0201c0b80000501003008072e01300200004805010030440702c00800000010030080731413001c00014033100201c0b0600080023105c05010030080702e00005c050119000c0201c0b80003b0140400c0201c9f002000048050100321c0201c008000050100201c0b068000da000014af010030640201c0080000501003008072e018002000000050100201d390680070000539c040080702c1a002000358050100300807220008
  | 8, 0, 11 => 0x50100321c0201cf7002000000050100300807278007000053d4af010030080700200000005010032700201c007000050100346c4300807002000010030080702c134d0008000050123200c0201c0b0020000140400c870080704c008000170140400c0702c0a0020000122a00c0201c0b04c00800005010030080702df300200035805010030080702c0080000400c0201c0b04c0010a000014af010033100201c008000170140400c0201c0b0f200005c0501003008fb01c0b8
  | 8, 0, 12 => 0x5010030080b0f235002000014af01003008073fc0080003b0143700c0201c0b00200001404120030080702c008000050100300807260000da0003b805010030080727c0080001701404240030080702e0000140400c0201c0b00234800017014030080702c18002000014e7010030080726000800005010033100201c9f002000048050100300807364008000170140400c0201c9f02e0000140400c870080730c008000058cc0400c0201c0b0020000140400c0201c0b0011f8
  | 8, 0, 13 => 0x52c40400c0201cfe0020000140400c0202c3c060008000000000501019008070018000140400c0201c0b000f880000501003008070a00a002000000470140400c020a0007000000140400c0201cc3001c00014048e0030080702c0080000e0140400c0201c280020008dc05010030080702c00800005010030081101c8800200011c0501003008f702c008000120140400c0202c3c0020000140400c0201c0b5d800800017014af01003008070020008d805010030080702c008
  | 8, 0, 14 => 0x5010033100202c0016e0000ec0500c210080702c008000050dc0400c0201cb80020000140400c0202c3c04c008000170140400c0201c9f0020000140400c0201c0b87400800017014e7010030080702e0000140400c0702c0a8e4008000000140400c0201cd0001c00014b5010030080702c008000050100345087008070020000140400d1b0080702c008000000140400c4e0080b001c00048050100201c0b06800800005010030340201c0b00200011c0e010030080702c008
  | 8, 0, 15 => 0x5010030080702c86002000000050100321c0702800700005010033340201c0b0020000140400c43008072e000800000014043680300807001c00014370100321c0201c008000050100201c0b068130020000000501003008280f0007000000140400cd400807001c00000050100301cb8028007000000144f0100300807001c000ec0400c0201c0b04c008000050100201c0b0681800200073405010030080702c008000170140400c0201c0b0da0000142b0100300807220008
  | 8, 1, 0 => 0x5010c700c870080700200000005010032b00202c0070000e0140400c0702c0a002000010033100201c0b04c008000050109000c023d80b00200035805011140080702c008000120140400c0201c980020000140400e3c0080702c008000000140400c0201ca7001c008ec05010030080702c008000050100321c43008070020000000500c0201cb80600070000001404008070a01a001c000140431c03008072e00080023a0140400c0201c0b002000014e701003008073a0008
  | 8, 1, 1 => 0x5010030340702c00076000014041e003008070a000800000014042400201c0b23dc0001437010030080b0f0008000003240400c0201c0b001c000380500c0201c0b060008000050100300807260130020000000500c0201c183380070000501003008072e0000760000140400c0201c0b0018e80000531c3d00c0201c0b0020000ec0501003008072b400800005010034ec0201c0b0020000140400c0201c9806000800005010c700c1101c0b0020000000500c8700807060007
  | 8, 1, 2 => 0x50dc040080702c1a0020000140400c0201c0b48c008000470140400c0201c2800200005c0400c0201c0b04c00800005010030080702d600020000140400c0201c0b898008000050100201c0b06a25002000014be010030080702c008000000140400c0201c97001c0000005010031400201c007000000140400c0b0f00a001c0000005010960080702c007000050ac0431c0301c0b00200005c120140400c0201c0b80000e014af01003008070020000140400c87008070001d8
  | 8, 1, 3 => 0x14030080b0f018001c000140431c030080b0f000800005010030085701c0b0020000140400c0201d4427c008000170140400c0201c0b04e0008f805010030080702c008000e30140400c0201c0b002000000050100702c0a06800700005010030082a01cb80020000140400c4e0080702c008000d60140431c0201c0b002000014048f4030080702c0080012a0140400c0201c0b0020000000500c3e0080702c007000050100310c0202c3c00200005c05010030080702c188
  | 8, 1, 4 => 0x400c0201c0b04c00702000000050080702c1a06000700005010c70080702c1a00200000005010034400201c007000170140400c0201cdd02e000000170140400c0201c287000000140400c4900807001c000140400c0201c8800042800000014af010030083c001c000000501003310dd02c00700005010030080727c0a002000014af010190080702c00800000014b500c0201c0b001c0005c0501003008073dc0b800005010430080702c1a00200003805010030080727c008
  | 8, 1, 5 => 0x501003008c101cb8002000014b10100321c0201c008000000140400c0227c3c001c00014370100300807260008000059040400c0201c0b00200000005010030089f040007000001280400c0201c0b001c00014030080702c1890000800005010030080b0f0000760000140400c0702c0a0023f80000522c0400c0201c0b00200000005010030080731400700000014af0100201c1a001c00014b101003008072e000800005010030080702dc20020000140400e2f01c0b028008
  | 8, 1, 6 => 0x50121000c0201c0b0020000140400c430080726000800000014040080727c1a001c000140400c380080702c008000170140400d140080702e000014af0100300a2f01c0080000001003008072e013001c0011c050100301c0b028008002420140400c0201c0b00200000012010030440702c007000050100201c0b068000760000140424003008070a0008000000140400c072600a001c000140400c0201c9f0b800800005010032b00201c0b0020000140300a2f01c0b060008
  | 8, 1, 7 => 0x5238af010030080700200005c050dc0400c0201c0b800047014030080702c18002000000052cc0400c0201c00700000014043800201c0b001c000140400c0201e4302c008000050100321c0201c0023e0000000500c0201c98060007000000140400c024a007001c000140431c030080726000800005010030082a02c3c0020000000400c870080704c007000000140400cf201c0b001c000140400c0202c3c8b400800000014b10840201c0b001c000140400c87008c101c008
  | 8, 1, 8 => 0x3b0140400c0201c880020000140400c0201c0b00244800005010020a80702c1a00200011c052bc0400c0201c0080000005c050100301c0b029c00014042e4030080702c0080000539c0400c0201c280020000140400c0702c3c028008000050100300a2f01c9f0020000140400c870080739000800005010030080702c0083200000005010e5008e402c007000052bc0400c0702c0a0020000140400c4301c0b000428000d60140400c0201cb80020000ec05010960080702c008
  | 8, 1, 9 => 0x50107800c0201c9f00200000005010030093701c007000052c40400c0202c3c0020000140400c0201c980001d8000052bc030080702c1800200091405010030080702c0080000400c0201c0b028130020000140400c0201e1a02c008000170140400c0201dfe02e00005c050100310c0201c0b8000d60140400c87008070020000380400c0201c0b04c008000470140400c023040b00200024c05010030080702c0080000400c0201d4402c130020000140400c0201c28000368
  | 8, 1, 10 => 0x52c4040080702c1a0020000140400c029180702c0080000005c052bc0400c0201dc00014042400301c0b028008000052bc0400c0201c3c00200011c05010030080727c008000470140400c023900b0020000ec05010030080702c008000170140400c210080702e00000017014030080702c18700005010033840201c0b00200005c05010c700c0201c0b80000500c0201c0b0f0180020000140400c0727c0b028008001a505c05010030080702e0000004701003008f702c007
  | 8, 1, 11 => 0x5010030082a01c980020000ec050ac030080702c00800005010023040702c1a0020000000501003008070c4007000000142500c0201c0b001c00014030080702c189200080000500c0201c9f02c180020000140400cc40080722000800000010030080b0f013001c000148a010030080702c008000050100321c0201c0016e0000121600c0201c0b04c008000ec0140400c87008070020000140400c023040b0f0008000050100321c0201c1a0020000140400e470080702c008
  | 8, 1, 12 => 0x50104100c0201c0b0020000140400d1b21c0201c008000059240400c0201c0b00200035805010030080b0f00080000539c0400c0702c0a0020000140400cc40080702c008000052bc042400300807002000000170140400c0201c9f700005010030081101cb80020000140400c0201c9f0f0008000000100201c0b06813001c00014043940321c0201c00800005240030080702c180020000140400c0201c9f040008000170140400c0201c0b076000014af010030080727c008
  | 8, 1, 13 => 0x170140400c020a80702e000000d6011140080702c0070000400c028bc0702c13002000014b10100300807260008000170140400c0201c880020000142b01003008072e0008000d6014040080702c1a0020003f0170140400c0201c0b8000120140400c0201c28002000014f5010030080702c008000000142b00c2a01c0b001c0005c05010037300201c0b80024a0140400c0201c0b0020000ecd6010030080702c008000ee0140400c0201c0b002000000050102100807220007
  | 8, 1, 14 => 0x170140400c0201c0b0020000140400c0201c0b808008000041e0030080702c130020000140400c87008072180080000501003008070a0130020000140400c0201c0b3fc0080000501003008c101c98002000000050100300807470007000000140400d1b00807001c00014e72bc0400c0201c008000ec0140400c0202c3c0020000140400cbb0080702c0080000501003334870080700200001404240030080727c0080000501003008070a018002000014e700c0201c0b060008
  | 8, 1, 15 => 0xd60140400c0201c980020000140400c020440b0f000800005010030080727c000da0000140400c0201c9f0180080000539c0400c0201c9f00200005c052c40400c0201c0b80000e0140400c430080702e00000005010034ec0201c0b700047010030080702c130020000140400c0201c0b001998000050100201c0b068008d20003b0050100201c0b068008000059300400c0201c0b0020000000400c0201c9804c0070024b0140400c0201c0b0020000140400cc410c0702c008
  | 8, 2, 0 => 0x500c0201c0b0600093e00005c05010030080702c8f800005010020440702c1a00200044805010030080702c008000120140400c0702c0a00200000017010030080702c137000050124e00c0201c0b002000010030080702c3c04c00800005010030080702c007020000380400c0201c0b0001d8000af010030080702c1300200005c0501003008c101c0b8000170140400c023cc0702e0000000501003008072180070022005c05010030080702e00093405010030080702c008
  | 8, 2, 1 => 0x539c3700c0201c0b0020000142b0100201c0b068008000050100301c0b0281300200005cd60140400c0201c0b800005010033100201cfa0020000480500c0201c0b060008000000140400c0229c3c001c00014e7010030080b0005b80000400c0201c9f02c130020000140400c0201c0b001e18000000140400c1f01c0b001c000140400c029400702c008000170140400c0201ce402e000010030080702c137f00080000e0140400c0201c0b0760000142b010030080b0f0008
  | 8, 2, 2 => 0x500c0201c0b0601300200000005010c000c0702c0070000501003008079480b002000000052f80400c0201c0070000e0140400c0201c88002000000050100321c0201c007000000140400c0d01c0b001c000142d00c0201c0b0001d8000000140400c070a00a001c00014e7010e500c0202c008000059440400c0201c0b0020000143700c0201c0b00036800012014af01003008070020000143701003008070a000800004240030080702c130020000140400c073dc0b028008
  | 8, 2, 3 => 0x52bc0400c0201cf70020000000500c0201c2806000700005010c700c0201c2800200004805010030080727c008000170140400c0201c0b16e000014af010030080704c00800005010030081101c9800200001403008073dc0b060008000000143d00c0201c0b001c00010037f40201c0b04c008000173b005010030080702e0000140400c0201c880280080000501003008072e00010a00005c05010030080702c1a8000050100310c0201c280020000140400c0201d2702c008
  | 8, 2, 4 => 0x5010030080727c1300200000005010030081e02c007000000140400c022203c001c000140400d4b0080702c008000050ac0400c0201c980020000140400d1401c0b0280080001701404394030080702e000000052bc040640201c00700005010030080727c180020000140400c870080b0f0008000050122a00c87008070020000140400c0201c0b4340080000400c0201c0b04c000da00001584010030080702c008000e7010030080702c1300200003805010030080702c008
  | 8, 2, 5 => 0x500d140080702c1800200001653010030080702c0080000501003008073749f002000014370100301c0b028008000000140400c0202c10001c0001404858030080702c0080000001404008072201a001c00734170140400c0201c0b8000000148b0100300807001c000140400c0201c280001d800005010f100c0201c0b002000000050100310c0702c4270000501003008073dc9f00200005c05010030081101c0b800005010870080702c1a0020000140400c870e00201c008
  | 8, 2, 6 => 0x3b0140400c0201cb8002000014370109000c0201c0b8000050dc030080702c1800200024c050100321c0201c008000059500400c0201c0b002000000050100201c0b068007000000140400c3800807001c00014041040201c0b0001d8000050100310c0702c0a00200005c050ac0400c0201c0b8000000140431cf301c0b001c0001404190030080702c008000052bc0400d140080700200005c05010030080743000800135010030080702c1300200000005010030080b0f0007
  | 8, 2, 7 => 0x140400c020a00016dc00014040080702c1a00042800005010030080c02c000760000ec050100321c0201c0080000500c430080702c18002000000052bc0400c070280070000587c0400c0201c0b00200000005010030080723400700005010034500201c9f002000014040080702c1a7e8008000052bc3701003008070020000000500c0702c0a06000700005010c700c0702c0a0020000140400c020a8070a000800000014041200201c0b001c000140400c0202c3c000428
  | 8, 2, 8 => 0x52380400c0201c0b0020000140400cc4008072e000800000014af00c0201c18001c00014af010c700c0201c008000050100301c0b02800076000014b101003008070a0008001910140400c0201c0b00200001437010030080727c0080000400c0201c0b060130020000140400c0201c0b0023f80000531c030080702c1800200011c050100300807220008000052bc0400c43008070020000480400c0201c0b04c008000059540400c0201c0b002000014041e00300807220008
  | 8, 2, 9 => 0x400c0201cdd02c130020000000400c0201c2804c0070000500c0201c0b06000076000000170140400c0201c887000050100301c0b02a2c00200001657010030080702c008000050100331087008070020000140400c02304070a00080000400c0201cf702c130020000140400c430080727c008000170140400c870080702e00011c05010030080702c00800005010030080b0f00083200095805010030080702c008000000140400c0727c0a001c00010030080702c13854008
  | 8, 2, 10 => 0x3b0140400c0202c3c0020000140400c0201c9f25c0080000501003008073440b0020008c405010030080702c008000050125800c0201c0b002000014af01003008070001d8000000140400c1900807001c00014f50100321c0201c0080000501003008072600010a0000140400c210080727c008000050100300807344000760000000500c0201c9f06000700005010030080801c0b0020000140431c030080727c00800005010030080702c0031a0000140400cc40440702c008
  | 8, 2, 11 => 0x14f50100300807001c0005c050100321c0201c008000050b40400c0201c0b0020000140400c0201c9f0001d800005240030f80201c0b002000014042400300807220008000000140400c5901c0b001c000ec050100201c0b068008000470140400c0201cd300200001003009e001c0b04c008000d60140400c0201c2800200011c05010033100202c0080000400c0201c0b7041300200005c0501003008072e00080000005c05010030080702dc0e0140400cc40080702c009
  | 8, 2, 12 => 0x140400c0201cff001c000140400cc101c0b02800800037010030080702c1300200096805010030080702c008000000380400c0201c0b075c00000051ac0400c0201c00700005010033100202c3c002000010030080702c13144008000050109000c0201c0b0020000140400c0201c0b000e2800005010039640201c0b00200005c050122a00c0201c0b8000050100321c0201c00666000014b10100301c0b028008000170140400c0201c0b10a000010034500201c0b04c008
  | 8, 2, 13 => 0x50100301ce402c0a0020000ec050100300807260008000052d8af01003008070020000100310c0201c0b04c008000052ccaf0100300807002000014b12bc0400c0201c0080025c0140400c0201c0b0020000140400dfd0080702c008000050100301c0b0280023e0000140400c020a80727c00800005010c40080702c1a0020000140400c0201c88000368000000100301c0b02813001c00014b100c0201c0b060008000050100201c0b06a5b002000014e70100300807220008
  | 8, 2, 14 => 0x140400c023d80b001c0005c05010030080b0f00080000500c0201c0b0600023e000014af01003008c101c008000000143700c0201c0b0d9c00010030840201c0b04c008000d60140400c0702c0a0020000140400c02044070a00080000000c0201c0b06013001c00010c700c0201c0b04c008000000140400c0201d3a001c000140400c0201c0b018008000000140400c0201d39001c00014e7010030080702c00800005010030096801c0b00200001403008c101c0b060008
  | 8, 2, 15 => 0x50100301c0b0281a00200005c3b0140400c0201c0b8000050ac0400c0201c28002000038050100307c0702c008000d6014030080702c18002000014af0100300807390008000050100301c0b02a5d0020000140400c0201c0b00027800017014040080702c1a00200001403008073900b060008000052bc0400c0201c0023e000014b3010030080727c008000052c40400c0201c9f0020000140400c0274c0727c008000002bc0400c0201c13001c000140400c871980201c008
  | 8, 3, 0 => 0x501003008072e00a0020000140481c030080702c00800005010030080727c0023e00000005010031980201c00700000010030080727c13001c000380501003008072e00080003b0140400c5901c0b0020000140400c0702c0a0005b8000d6014af010030080700200001535010030080702c0080000400c0201c0b04c00076000014e7010033100202c0080000501003008c101c9f0020003b0050100301c0b02800800005010033100201c980020000140400c023cc0727c008
  | 8, 3, 1 => 0x50125e00c0201c0b002000000050100300807158007000ec014af0100300807002000000050b4030080702c00700005010030080702c0093e00035805010030080727c008000052bc0400c0201c1a002000014e7010e00080702c0080000500c0201c0b0600016e0000480501003008072200080000400c0201cc502c130020003b00500c0201c0b06000800005010e500c0702c0a002000038050100321c0201c0080000501003008073909f002000014030080702c1a060008
  | 8, 3, 2 => 0x501003008072201300200004805010030080702c008000050109000c0201d01002000014e500c0201c0b06000800005010032700201c0b002000000170140400c0201d0c70000501003008c102c0016e0000000501003008b80f000700005010030080727c3100200005c050100300807260008000052bc0400c0201c0016e00097c05010030080702c00800005010030080722018002000010030082a01c0b04c008000170140400cc40080702e00000005010030080749c007
  | 8, 3, 3 => 0x5010030080702c130020002c40400c0201c0b04c00800005010030080727c0016e0000000501003008073b4007000059840400c0201c0b0020003b005010030080727c008000052bc0400c0201c003e200003805010030081e02c008000000140400c870083c001c00000052040400c0201c0070000001404008072e01a001c000140400c0201c9f068008001210140400c0201c0b0020000000501003008071a0007000052bc04394030080700200098005010030080702c008
  | 8, 3, 4 => 0x5010030080b0f2630020000140431c900080702c008000050100346c0201c9f00200098805010030080702c008000120140400c4301c0b0020000140400c0201c9f11000800005010030080b0f00a0020000140400c0201cc504c00800000014040640201c0b001c0001003008c101c0b04c0080000400c023cc0702c13002000000000140400c0204000600005010e500c0201c9f00200003805010030080b0f0008000000140421c0201c1a001c000ec051e0030080702c008
  | 8, 3, 5 => 0x140400c0201cca001c000140400c8700a2f01c00800000014044ac0201c0b001c000140400c020440727c0080000400c0201c0b04c0023e00001404240210080702c0080000e014040080702c1a0020000140400c0201cd002c008
  | 9, 0, 0 => 0x140400c0201c0b0008f80000400c0201c0b04c0070140400c023040702c0080140400c023cc0702c008014b1010030080702c0080140400c020a80702c00800005010030080727c0070140400c0201c0b0001d8000052bc0400c0201c0070140400c210080702c0080000500c0201c0b0600070140431c030080702c0080140400c430080702c008000050100301c0b02800701437010030080702c0080140400d140080702c008
  | 9, 0, 1 => 0x5c05010030080702c0080140400cc40080702c0080ec05010030080702c008014048a8030080702c0080140400c0201c0b00042800005010030080702c0070000501003008072200070140400c870080702c0080142b010030080702c0080140400c020440702c00801404394030080702c0080140400c0201c0b0005b83b005010030080702c0080140400c0201c0b06800835805010030080702c0080140400c0201ce402c008
  | 9, 0, 2 => 0x1404240030080702c0080140400c0201c9f02c008000170140400c0201c0b70140400c0201c0b0f0008014af010030080702c00811c05010030080702c008000050100300807260007014041e0030080702c0080140400c028bc0702c008000050100201c0b06800700005010030080b0f00070140400c0201c0b02800803805010030080702c0080140400c0201d4402c008000050100321c0201c0070000501003008072e0007
  | 9, 0, 3 => 0x140400c0201cdd02c0080000501003008070a00070140400c0201cf702c0080140400c0201c0b04c0080140400c0201c0b06000804805010030080702c0080140400c0201c0b000368014e7010030080702c008
  | 10, 0, 0 => 0x5010030080702c007
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x3f03c07c3f03cfc3e7980000001c701e398000000000000000000ffffffff00000000001fe000007ff800007fffe00000000fff000003ff8000000ffff80007e07e000000001ffe07fe03f00000000e00001c0e00c380e185fffffff8000000000000000000
  | 0, 1 => 0x3ffc3c73000000000007ffffffffffffffe0000000000003f03f000000000fff03ff01f800000007e0780f87e079f87cf3f0e38e338e03c7338e32e339657f81f81ffffffffe001f801fc0c0000000e00001c0000c000e005fffffff8000000000000000000
  | 0, 2 => 0x3ffffffffffffffffff80000001c701e398000000000000000000fc0001c0fc0f380e185fe38fffffff87ffffffe398dfffffffffc00000003ffffffffff807e07e1ffffffffffe07fe03f0000000000000000000000000000000000700000e070061c070c2
  | 0, 3 => 0xfc0fc000000000000000000000000001f81e03e0000000000000000000000000000000000000001f81f871c078e671c01c600c80000000380000703f03cfc3e79ff8007ffffe003ffffff80003fc038e0000000f000000038ce40001fffff8007ffff80001ffffff
  | 0, 4 => 0x7fc7e00001e001ffe07ffcbf3fc00000fff00000ffffc000001fe001ff8007ff007fffe0000ff000000038000070000000000007f800001ffe00381ffff800000000000000000000000000000001ffffe0071c0780071c65c67200
  | 0, 5 => 0xff0000038e0000038e320000007f800001c7000001c7190000003fc00000fff00000ffffc00000001c70000000780000001c67200fffc0fc3ffc00003ffffffc07e0000000000000001ffe0000000003ffc000000f000000038ce4000000000700000e070061c070c2
  | 0, 6 => 0xffffffffffc00003ffff0000007f80000000000000000000000000000000e00001c0e00c380e1840000000700000e07e061f870f2fffffffc7ffff8fc7fcf1fc79e800000000001e0000000000000003ffc000000f000000038ce40000000007ff800e070061c070c2
  | 0, 7 => 0xff000003ffc00703ffff0000007f8000000000000000000000000000000000000000fff00000001fffffff81f87f0781f8607830cff000003ffffffffffff00000000000000000000000000701c003fc00000000fffff00003fffffe000000071c078e600000000000
  | 0, 8 => 0x3fffffffff03cfc3e79ff81f81e00000000001f801fc0c0000000000000000000380e00001f81f80000000071c01c600c8fffffffc00000003ffc0ffc07e007e07e0000000000000000000003ffc00000ffe0000003fffe0001f81f8700000e000000000000
  | 0, 9 => 0xffe38003ffc3c003ffffe3390000000001f81e03e1f81e7e1f3cffffffffffffffff00000000001fff8007fff800ff8007fff800300ff80000003c0000000fff90000000001fffffffe0000000000003f03f0e00001c0fffc3ffe1fc01ffff80007ff0000001ffff00
  | 0, 10 => 0x7fffffffc701e39800000000003fffffffe380f1cc0000000000001f81f871c078e6000000000000000000380000703fff0e038617fffffffc0000381ffffffffffc000000000000000fc0f3f0f9e601f81f871c078e67ff81ff80fc
  | 0, 11 => 0xfffffff003f83ff03c03c186007e07e1c0000380000000000000000000e00001c0e00c380e18400000000fffff1f8ff9e3f8f3d0000000000000000000000000000000001c000038000000000000000000000000000fff000000000000000700000e07e079f87cf3
  | 0, 12 => 0xf00000038e000003fff2000000007fc0000001e00000007ffc80003f03f000000000e38038c019001ffe000007ff0000001ffff0000ffffffffc000000000ffffff80000001c0000381c018701c3080000000e00001c000000000001fffffff800000007ffffffffff
  | 0, 13 => 0xff03f03c0fc3f83ff003fc01f8000000000001e0000000719c800000000000000000fc0f3f0f9e600000007fff80f87e079f87cf3ff000003ffc3c733ffff0000000071c0000001e0000000719c800038e0000000f000000038ce401ffffffff00000e070061c070c2
  | 0, 14 => 0xfffffffc71fc38cffffffffffffffffffe3ffffc7e07e181e0c33ffffffffc0f01f003f0c0f06180000000700000e071c61c070c200fff003ffc007ffffff00007f807e07e1c701e399ffe07fe03f0000000003f0fe0f03f0c0f061800000007ff800e000000000000
  | 0, 15 => 0x3ffffffffff80000001c0000381f81e7e1f3cc038038000000000fff038c019001ffe000000780000001ffff0000000003800007038030e03861007e07e1fffffffe001f801fc0c0000000e38001c0e00c380e18400000007ff8000000000000000
  | 1, 0 => 0xf0ff8ff38e03c733fff2fff97f0780380638fe1c660006800340400000000000f000000000000000000000000000e000001c070c200000003f0000703f03cfc3e79800007fe000003fe000000003fffc00000fff001c0fffff80e1840038fff800787ff80000398dff
  | 1, 1 => 0xfff0000000000000000000007ff1c719ffffe3f9ffffff9fbec0000000fc0001c0fc0f380e185fe00000700000e070061c070c200000003ffc3c730000000000000000001fffe03e00000000000003f03f0fff0f1ccfff03ff01f801c70000000780000001c67200
  | 1, 2 => 0x71fc38cc71cd1cc69a80000000001ffc0000000000003fc00000fff001c0ffffff0e1e401f81f8700000e07ffe1fff0fef0ff8ff3fffffffffff2fff97f00000001ffe1e399f81e701c308038e0000000f000000038ce401fffffff8007ff0000001ffff00
  | 1, 3 => 0xffffffff8e03c7338e32e3396500000000381e006038060e030c4038e000e380f1cc000038ce401e1c71c671c078e67ffe5c672ca000000038e03c733f030fc387900000001c0000381c018701c30bfffffff0380f00c038080c0410000000071c078e600000000000
  | 1, 4 => 0xffffffff8fc3ff3f8ff3e3f9e77ff1ff1fc701e399c71ff19ff2ffc00000ffff0e33ffffc000001fffffff800078007fffffffffff0e38e338e03c7300000000000787fc7f9c701e399fff97ffcbf8038e000ffffffff000038ce4000000000700780e070061f87cc2
  | 1, 5 => 0xffe38e33ffc3c733ffffe339657ff1c719ffe1e399fffff19cb2bc000000e380f1cce38c800000000000007e0780f87fff9f87cf300000003ffc3c7fc0000000000787fff19c701e399c7197ffff2bc3ffffce380f1cce38cb8ce59400000007e0780f870061c070c2
  | 1, 6 => 0xe380000003c0000000e339007fffff19ffffff99fffffffff2bfc00000fff00000ffffc0000000038e38000787000e380398d34ffffffffffc3c733ffffe3396500000001f81e03e1fffffffffffffffc00fffffe00ffffffffe00000000071c078e600000000000
  | 1, 7 => 0x3ffc007038030e038617871c719ffe1e399c719719cb2bff8e0000000f000000038ce401fff81f87ff878e67ffffff80fc00000003f03c07c00000000000787fc7f9c701e39800000000003fffffffe38fffcce38cbffff941e38e398e3f87198e39a398d35
  | 1, 8 => 0xffffc0003ff803ffc0fffffe007e07e00000000000000000003fffffffe380f1ccffffffffffe01f81f87e0780f87fff9fffcff0000000380000703f030fc38797fffff19c701e399c719719cb2bffffffffc0f01f0fc0f3f0f9e601f81f8000000007ff81ff80fc
  | 1, 9 => 0xffffc00003c0038e00e339640071c7180001e3980000719cb2bc3fe3fcff8ff1fcffffbfffdfe000000071f87fe78000000000000000003f1fc3fcff03cfc3e798000000038fe1c66000000000000000000ffffffff0000000000001fffff800000007ff81ff80fc
  | 1, 10 => 0xf00000038e03c733fff2000000007ff801fffffffe00007fffc0003fffff000ffe0000003fffe01e1c71c671c078e671c65c672ca000000038e03c7338030e038617f81f81ffffffffe00000000003c38e38ce380f1cce38cb8ce595ffc71c671c078e671c65c672ca
  | 1, 11 => 0xfff1cc003ff8cc0000ffff9afff1c7ffc701e399c719719cb28000000000000000fc003f001e1e1c71c6700000e070061c070c200e38e000003c0038e00e339647871c719c701e399c719719cb280380380e380f1cce38038c0191fe000000000000000000000000
  | 1, 12 => 0xff000003fffc07c3fffffc3e79807e07e1c701e399fff97ffcbf803ffc00fc0ffff0fc0f3ffffe600000000007800000001f87c00ffffffffffffffffffffffffff807e07e0000000000000000000003f03f0000f0000fff03fff9f800000000007800000001f87c00
  | 1, 13 => 0xff1c7003fffc3803ffff1cc6807fffffffffffffffc719719cb2bfffffff0000f000000038ce401e1c71c67ffffffff1c65c672ca0000000071fc38cffffffffffffffffffe38fe1c67ffffffffffffc00000fff0f1ccffffc000001e00000071c000e071c65c070c2
  | 1, 14 => 0x3f03c07c0000000000000000000001e000000007e1f003fffe3fcfff0f1ccfffffffe5fdfe001c67ff800e67fffe0000ca00fc0000000000000000ffc000007e07e000000001ffe07fe03f00000000fff0000000000000001e1ff1fe71c078e67ffe5fff2fe
  | 1, 15 => 0x1c71cc003c38cc00001cc69af871c001c701e001c719719c8003c000001c7f00301c73470186201f81f87ffffffffffffffffff0000000000000003ffc0ffc07e00700701c0000381c718719c32803ffff000000000fff03ff01f9ffc71c60000000000000000000
  | 2, 0 => 0xffffffff8e03c7338e32fff9657f800001fffe1c67ffff8e634d43c71c731c7f0e331c734731a6bfe07e078fffff1f8001e000f0100e38000003fc0000000ff3f000071c001c701e399c719719cb2bc38e38c0000f000000038ce401fe07e078e3f87198007e007f03
  | 2, 1 => 0x3fffc07c3fffffc3e79807ffffe0001e3980000719cb280000000fff001ffffffc0001fe000000071c078e671c65c672ca00e38003ffc3c7300000e339007fffffffffe1e39800000000003ffffffffff0f1ccffffffffffe00380380e3f87198e380398034
  | 2, 2 => 0x1c700071fc38cc00001cc6807871c719c701e399c719719cb2803fffff000fffff00003fffffe00000000007ff0000000000000f0ff8ff38e03c7338e32e3396500000001ffffffffffe00000003c3ffffce380f1ccfffcbffe5fde1ff1c671c078e671c65fff2ca
  | 2, 3 => 0xff00000000000000000000000000000001f81e03e1fffe7fff3fc0000000fffffffffffffffffffe1c71c671c078e671c65c672caffffffff8e03c733fff2fff97f078e38e6001e1c0000000e63400038e000e000f1c0e00c38ce585e1c71c67ff878fff1c65c672ca
  | 2, 4 => 0xf0ff8ff38e03c7338e32e339657f800001fffffffe001f80000000071c731c7f0e331c734731a6be1ff1fe71c078e671fe5c7f2ceff03f03c0fc3f83c000300018000000001c701e399fff97ffcbf803f03f0ffffffff0000000000001c7000000078007ff81c67200
  | 2, 5 => 0xfffffffffe03c733fe3ee3396500000000001e1c6600000e634d4038e3800000f000000038ce400000000071c078e67ff8000000000fff000003ff8000000ffff807ff1c719fffffffffffff19cb2803fffff000ffe0000003ffffffe1c71c671c078e67fc65fe72fa
  | 2, 6 => 0xf0e38e33fe03c733fe3ee339657f803807fffe1c67ffff8003407ffffffffff00000ffffffffffffe00000000000007fffe000000fffffe33ffc3c733ffffe339657871c719ffe1e3fffffff19cbfffffffffe380f1cce38cb8ce595fe07e07ffffffff8007e007f03
  | 2, 7 => 0xfffffffc71fc38cfffffffffff807ffffe001ffffe00007fffffc03ffff0000ffe0000003fffe01fe00000000000007fffe000000fffffffc000000000000000000000e3800001e1c0000000e63403ff8e3fffff0f1fffffff8ce5ffe00700671c078e600064007202
  | 2, 8 => 0xffffffff80000703f030fc38797f8007ffffe003ffffff80003ffc38e38ce380f1cce38cb8ce59400000007e0000007e07800000000fffffc0003f83c000003c1867f80381ffffe1ffe001f800340c3c71c731c7f0e331c734731a6a01ff1f8000078007ff81fff2fc
  | 2, 9 => 0xffff8fc3ffc3c003fffffff97e7ffffffff8000381f81e701c30bfffffffe380f1ccfffffffffffffffffff1c078e671c65c672ca00ffffc000000003ffc0ffc07e7fffffffc701e399ffe07fe03f00000000fff0f1cc0000000000001ffe000007ff0000001ffff00
  | 2, 10 => 0xf0e38e33ffc3c733ffffe339657fffffffc701e399c7f9f1fcf3bff8ff8fe380f1cce38cb8ce59400000007fff80fffe079f87cf300000003ffc3c000000000000000700701f8000381fffe719c32bfffffff0000f000fff03ffe5f801fffff8007ff1f800003f8f3d
  | 2, 11 => 0xff00003fffc007ffffff00007ffffffffe00000001ffffffffffc038e0000000f000000038ce401fe0000071c078e671c64000000ff00003ffffffffc003f003f81f87fc7f80001e00000007ffc80000000001c7f0e3300034001a0201f81f8000000007fff9fffcff
  | 2, 12 => 0xfffffffc0003c0000000e33900787fff19c701e399c719719cb2bfffffff1c0f00301c03070186201ffff8000078007ff81fff2fcffffffffffc00703ffffe0386100700701ffe1e399ffe0718032003f03f0e00001c0e38c38ce194000000001f87f0781f8607830c
  | 2, 13 => 0x3f1fc3fcff1fdfcfefb80000001ffffffffffffffffffffc00000ffff0030ffffc701863ffc71c67ff878e67ffffc672ca00000003ffc3c733ffffe339657f800001ffe1e399fffff19cb283c71c731c0f00301c030701863fffffff8000000000001ff8000
  | 2, 14 => 0xf0e38e338e03c733fe3eff3f7d8000000000000001ffffffffffffffffffe380f1ccfffffffffffe1c71c671f87fe7f1c65c672ca00000003800007038030e0386100000001fffe03fffffffe1f3ffff8e38ce3f0f1cce3fcf8ce5940000000000780007e079f87cf3
  | 2, 15 => 0xffffffff8e03c7338e32e339657ffffffe00000001ffffffffffc03ffff0000ffe0000003fffe0001ffe000007ff0000001ffff00f0e38fff8e03c7ff8e32e3397ffffffffe38fe1c6600000000003ffffffffff0f000fffff8ce40001fffff8007ff0000001ffff00
  | 3, 0 => 0x3f03c07c3f03cfc3e79fffffffe0001fc00000001e0c0003ffff0000ffe0000003fffff9fe000007fff80f87fffe000000ff000003ffc007ffffff0000007ffffffe0001fc1e07e181e0c300000000e380f1cce38cb8ce5941e000000e3f87198e39a000000
  | 3, 1 => 0xff03f03ffffffffc003f003f81807ff800000000000000000000003fffff000f0e3300003fffffe01c70000007ff0000001c6720000ff8fc00003c0000000e33900007e07e038fe1c67ffe6ffe37f7ffffc00fff0f000fffff8ce401fe000007ff800007fffe000000
  | 3, 2 => 0xf0fffe338e03c7338e32e339657ffffffe38fe1c660006800340403f03f0e00001c0e00c380e185fff81f87ff800e07fffffff0feffffffff8e03c73000320039017f800001ffe00001ffff8000003fc00000ffffffffffffffffffe00000007ff800007fffe000000
  | 3, 3 => 0xff0000038e0007038e32e0386100000001f81e03e1f81e7e1f3cc0000000e00001c0e38c380e185fe000007ff800ffffffe0000ffffe38e3fffc3c7ff8e3fe33965fff1c719ffe1e399fffff19cb2bc3fe3fc000000000000000000000000007ff878e600000000000
  | 3, 4 => 0xe38e000003c003ffc0e33964007ff801c701e3980000719c8000000000ffffffffffffffffffe00000000007ff0000000000000fffffffc0003c7300000e3396500000001c701e399c018701c30bc38e38ce380f1ccfffcbffe5fdffffffffe0780f800000000000
  | 3, 5 => 0x3ffc0ffc07e7ff1c7180001e0000000719c80003fffff00000000fff03fffffe1e00e018e3f87198e39a398d350000000071fc38cc00000000007f81f81e00000000001f801fc0c0380380e380f1cce38cb8ce595fe000007ff800e07ffffc070c2
  | 3, 6 => 0xff000fffffc007ffffff00007fff800001c701e39800000000003ff8e38ce380f1ccfffff8ce595e1ffffff1c078e671c65c672ca00fc0fc3f03c07c000000000000000000038fe1c660000000000003f03f0fc0001c0ffff3ffe1fdfe07e07f1c078e600064007202
  | 3, 7 => 0x380000700000000000000003806001e1c6600000003407fc0000ffff001ffffffc000007fffffff8000000001f8607830cf0ff8ff380000703f030fc38790071c001ffe1e0000000719c80003ffff000000000fff03fffff800000007fff87ffffffe398dff
  | 3, 8 => 0x3ffffffffffffffffffff800001ffe1e399ffff800000000000000000f0000000000000001f81f8000000007ff81ff80fcf0ff8ff38e03c733fff2fff97f000007fe000003fe000000003fffffffff00000000ffffffffffffffffff8000000000000000000
  | 3, 9 => 0xffffffff8e03c733fe32ff397d007fc001c701e39800007ffc80003ffc00ffffffffffffffffffe00000000007ff0000001ffff00000000038e0007038030e038617ffffffe07e1fc1e000181e0c300000000e380f1cc00000000001ffc71c67ff878e600000000000
  | 3, 10 => 0xf0e38e338fc3ff3f8ff3e3f9e77f80001fffe003fe001f800000ffc00000ffffffff0000000000001f8ff8000787007ff81ff8dfcfffffffffe3fc7f3fe3eff3f7df871c719c0000381c719719cb2803ffc000000f00000003fffe0000000007fff80f87e079f87cf3
  | 3, 11 => 0x3ff8000000000000787fffffc701e399c7197fffffc0000000fc0f01f0000000000001e38e39800787198e39a398d35ffffffff8e03c7338e32e33965007ffffe001ffc1e00007fffc33ff8e38cfc0001c0fc0f380e185fffffff800000007ffffffffff
  | 3, 12 => 0xfc0fc000000003ffffffffff80000001c0000381fff8701c3083c71c731c7f0e3300000000001e1ff00071c078007ffe5fff2000f1c71cc71fc38cc000d1cc69a80000001ffffffffffffffffffc03ffff00000000000000000001ffffffffe0780f87ffffffffff
  | 3, 13 => 0xf00000038e000703fff2fc38790000000038fe1c6638060e030c4038e0000000f000000038ce40001f81f80000000000000000000000000038e03c73000000000007fffffffffe1e399fffffffcbfbfffffff000f0e0000000731a01fffffff8000780000001fff200
  | 3, 14 => 0xffffffff80000703fff0fff87f7fffc001ffe1e001fffffffc803ff8e38ce380f1cce38cb8ce595fe000007ff800ffffffe00000000000003fffffffc003f003f81fffffffe001e1c6600000e634d403f03f01c0f0030fff33ff19fbe1c71c67ff878e671c65c672ca
  | 3, 15 => 0x3800007038030e0386100000001f81e03e1f81e7e1f3cffffffff00000000ffffffffffe01f81f8000000007ff81ff80fcf0e38e338e03c733ffffffffffff800001ffe00001ffff800000000700701c0f00301c73073186bfffffff81f87f0780000000000
  | 4, 0 => 0xf0fffff38e3fff33fff2ffffff7ffffffe07e1fc1e07e181e0c33fffffff03f0fe0f03f0c0f061800000000007ffff80001ffffff00000003ffffffff8030e038617f8007fe00000001ffff80003ffff8ff8fe3f0ffcfe38cf8ce795fe000007ff800f87fffe0000f3
  | 4, 1 => 0xffffffffffc3c733ffff0000007fffffffc701e399fff9719cb2bfffffff000f0e33ffffffffffffffffff8000000000000000000f0ff8ff38e03c7338e32e339657871c7180001e001c719719cb2bffffffffff0f1cce38cb8ce595fe000000000000000000000000
  | 4, 2 => 0x38e03c7338e32e339657ffffffe001ffc01ffffffffffc03ffc000000000000003fffe01e00000071c078e671c65c672ca000000000003c00000000000007871c718000000000000000000003f1ff3000f0e33fff03ff1bfa00000000007ff0000000000000
  | 4, 3 => 0x3fffffffc0000000000787fffffc701ff9fc71971fcf3803fffff0000000000003fffffe000000000078719800000000000f1c700071fc380071cd1cc68000000001f81e03e000000000003c38e3fce380f1ccfffcb8ce5fdffc71fff1c078e67ffffc672ff
  | 4, 4 => 0xffffc3f03fffc3fffcffffff80000000001ffffe000000000000000000fff001ff000000000000000000700000e070061c070c200000000003ff8000000ffff80007e07e038fe1c67ffe07fe03f3ff8e38ce380f1cce38cb8ce59400000007ffffffffffffffffff
  | 4, 5 => 0xf0e38e33fe3fc7f3fe3eff3f7dfffffffe00000001f8007e003c0000000003f0fe0f0000000000000000007fffffff800000000000f1c71cc0000000071cd1cc69af87fff19c71fff99c7197ffff2bffffc00fffffff0fffffffffe7e1c71c67fffffffffc7dfe7efb
  | 4, 6 => 0xfff003fffffffff03cfffff9807fffe1ffffffffffe07fffff3fc0000003f0000003f0c000001fe001ff8000000000000000000ff000003fffff803ffff000000007e07e0001ffc01ffe07fe03f3c38e38cffffffffffffffffffffe000007e0780f87e079f87cf3
  | 4, 7 => 0xff03f03c0000000000000000007f800001fffffffffffffe1f3cfffffc00000ffe0000003fffe01fffffff8007ff0000000000000ffffffffffffffffffc0ffc07e7ffffffffffffffe00007fffc000000000fc0f01f0000f000f807ffffffffff8000000000000000
  | 4, 8 => 0xfffffffff03c07c3fffcfffe7ffffffffe00000001ffe00000003c3fff8cffffffffe38cbffff95ffffe000000000000000000000fffffffff0000003f03c000000007ff801fffffffe00000000003fff03f0ffff01f0ffffffff9fe01ffe000007ff0000001ffff00
  | 4, 9 => 0xfffffc0000000000000000007ffffffff81fffe1f81e7ffffcfffffc00ffffffffffffffffe01ffffe007ff800007fffe00000000fc0003fffffffc0000ffc00000000001fffffffe00007e1f003fffffffffff01f0ffffff0f9e60000000000780f800001f87cf3
  | 4, 10 => 0x3fffff80000000000007fffffffffffffffffff8000003fc00000ffff0000ffffff0f801ffffffffff800007ffffff80fc00fff003fffff8000000ffff807ffffffe001e000000007e1f003ffffff0fffffe00ffffffffff801f81f87e0780f87e079f87cf3
  | 4, 11 => 0x3fffffffff000fc0078007ff800001ffc01ffe07fffc00000fc00000ffe000000000fe0000000007ffffffffe07800000000000fc000000003ffc000007e007e07e1fffffffffffe7fff3fc03f03f0fc0f01f0fff03ff01f9fffffff8007ff007ff81fffffc
  | 4, 12 => 0xfc0fc0000000000fc003c0067ffffffffffffffff81e7e1f3cfffffffffffffe00ffffffffe01fff81f87ffffffffffffff80fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x11249257f03c47c3f03cfc3e79c4492495e793f3dc82002108122224924affffffff492012a40b9fe924907ffa22007fffe4a970044fff00124bffa009257ffff80117e07e0492444abffe07fe03f046d26d5f08931e4f10e3c8f1d7fffffffc9244495492512048a3
  | 0, 1 => 0x8892492bfffffffd24804a902e7fffffffffffffffb6d46d5a3feabf93fab6daab7ffff03ff01f9336db6fff27ccfd7e079f87cf3f0e38e338e07c7338e32e339656e81f81fb6dbbb54001f801fc0c4492495d00911a0900e240f147fffffffdb6d55bfedb51b548ff
  | 0, 2 => 0x1b6dddb55b6d76fdbae44492495efb7f7fe924025481704492495fc0d11e0fc0f3d0f9c77628bffdb6d05bfedb503108ff776db6d400000002db7fb56fd1d57f27f5ffffffffffe07fe83f0024024024922255492012a00b8224924af80488f078071e078e3
  | 0, 3 => 0x22fc0fc0924889576d80da807e0892492bf81e23e1b0146c1a3ce224924a9248892a0000000000155fc9fd79e4fcf779e01e620e81124925780044703d03cf43e71dd8007ff6da002ffb6d400003fd13ae8004925f4802495f9dee00016db6f8005ddff80001b568ff
  | 0, 4 => 0x99b6db7e492224aa4028902451b17fc7e0cb27e5abffe97ffcbf3ff64b60fff66655ffffdbf2eb867248daa497ff40492509520a38892492bdb6eeffd24804a902e7fec96c1ffeeefabffffb7edd711124800492444002495c952e01ffffe9079e4fc4079e75e67a00
  | 0, 5 => 0xff492483ef911003df7f254b807fa49241e7808001e79d1084803ff6db6afffccd2affffc952e0089f7c002496fe40124afcef700fffd2fc3ffd99957ffffffcbfe1124024049200001ffe012a000113ffc00492dfc802495fddfe002041042700088e070061c070c2
  | 0, 6 => 0xfffffffffff334abffffb56fd1ffa4924124800001249400000004492495e00111c0f00e3c0f1c6224924afa0588f87e071f878f3eedb6da83fdbb87c3fc70fc38e22659000924be900492bb3adc0113ffc004109f8802084bccf401324924afffeaaf07c971e078e3
  | 0, 7 => 0xffdb6dabfff777abffff655ba07fa49241b6c888016dbf92a5c0199249206db44400fff5c952e01ddb6db501f8770781f8607830cffdb6dabffffffffffff6fdbae2234d000924aa900492bf2bdc03fd24920924332d5924a12a40b9012412473c9f9eea490095205c
  | 0, 8 => 0x99b6db7ffffffffff4bcfebe7faac8dc8a492444aa925fa557d7c4492495d00911a0b00e3c0f14645f81f81040102279e01e600e8fffffffedb6aadffffe8ffe47f917e07e0000000012480480028333ffe4adb6fffaa2495ffffe0065f91fa724999eaedb41b560fe
  | 0, 9 => 0xffeba483ffd7d203ffffe77b8008da4dabf93e67ebfa5e7f5f3fdddb6db56db776d5db6a36ad1ff33f8007c9211195124d1ff800344ffa001249fda009257fffb804cdb6dbfffffffffb2546d5a3fccbf23f4e49333d5fffc3ffe1fccdffff82497ff405b6afffffa0
  | 0, 10 => 0x8892492adb6aadfd24804a802e7fffffffe793f3dda694691a3afffffffff7dbfbffdb6a36ad1ff45fc1fc71c0f8e669a01a420e8336c96d7d2644783fff8f57c71bbb6db6bc0022381edbffabff8c449249500000000b40f2d0b94745fc1fc73c9f9eefff81ffa0fc
  | 0, 11 => 0x1192492bf012a83ff03c268a0619fe4febe11263c9a694691a3ae66db6dff24999eaf00e3c0f1c6000000006db330a86d8e1f871c112492564020048240289024518892492be01223c1a014681a38c8b6036024922255fff01bf00b8224924af80488f07a079e87ce3
  | 0, 12 => 0xf6492483bed11003fff7254b80207fc0008207e50049297ffc8008bf03f024922255fbe03ee01f889fff2036dfff6ab6dafffff5c88249257ffd1100124809024518892492be81623e1f01c7c1e3cc0240240e49333d5492012a40b8cc9249000000000136ae4a9700
  | 0, 13 => 0xcc2762689d8b316bf003fc01f822249000924ae900492bb3adc00449249540011080b40f3d0f947324924affffaaf87e979f87cf3ffcb2ca3ffd7d733ffff675ba4667df495b6dbfb54492bf3bdc0333aea08db65f5882495f9dee01ffffffff924ccf579271e078e3
  | 0, 14 => 0x776db6d420901002db7fb56fd1f76db6d43ffddc7e17e185e0c719924920fc0f11f04ad0d2546a066d92daf84488f079e71e278e344fff00092622155248090242e557f27f5efb7f7ffffe07fe83f0449249591b8672591bae4f975f10000007ffaaae024900802040
  | 0, 15 => 0x8892492a492224a89257254b800892492bc80623a1f81e7e1f3cc8be03e024922255fff03bf01b889df6002492fa40124afeeff0011b49b57d26ccfd7e4b8fabc7f917e07e0924aa901248bc80de826492495f3c951e0f10e3c0f1c710000007ffa220024900000000
  | 1, 0 => 0xf2ff8ff39e4fcf77fff2fff97f0680380630d8184400068003406224924af7dbfbff492012a40b8224924ac80488f048051a068e311249257f0144703f03cf43e71a22495be92488afe492b92a5ffffda69a4fff555c0fffff95ef840028b6f800505bf800003108ff
  | 1, 1 => 0x44fff0000022200000009024007ff7df7bffffebf9ffffffbffec4482084fc0511c0fc0f390e985fed34d2792088e079271c070c288820823ffd7d731248042102444000001fffeabe092402408142abf83f8fff7f7ddfff03ff41f881c70002080f84010425c67200
  | 1, 2 => 0x30d8184430c50cc28a226db000925ffd00492bb7edc03fdb69b4fff755d0ffffff5efe467f93fafa4d99faffff1fff8fffaffcffbfffffffffff2fff97f4cd14519ffebeb99fa5e731d32903ce2406593f2d569a4baee4b9fffffffedb7ffd55b6ffffffa3
  | 1, 3 => 0xffffffffcf27e7bbcf3af33d7580820822381c006038060e030c7038e208e381f1cc6184b8ce491e5d71d673c8f8e67ffe5cef2ca90b68b739e4fcf77f4b0feb87f08584589c92667abd258755c37bbb6db6a03c0e80e03c080c0411010410471c0f8e620800842048
  | 1, 4 => 0xfefbefbb8fc7ff3f8ff3e3f9e77af1df1bc703e399c71ff19ff2ffd65962fffe4e33ffffcb72e28efdf6daa080f8405b6ffeeffa3f0e38e338e07c7330c20c230657d7fe7fdefb7f7fffff97ffcbfb33efa4affffffff6db5fbfeeb8224924afc0788f07a079f87ce3
  | 1, 5 => 0xffebaeb3ffd7d733ffffe77be57ffdf7ddfffbfbddfffff3bdf2bc30c308e381f1cce38c98c649066d92dafe4f88f87fff9fafcf38882092bdf47c7fd248042102e7a77df19c703e399cf3bfbbff2bdbffffce389f9ccf3ccbccf5d4224924afe0788f87c071f078f3
  | 1, 6 => 0xc8f3c92b4d27e6a88212e339007fffff59ffffff99fffffffff2bfdb6db5fffc4520ffffed5bf460c38e38061f07088e38a398d34fffffffffff7f7bbfffff77ff58892492bf81e23e1f93ffebffcfffffd20fffffe80ffffffffe01110410479e0f8e620800842048
  | 1, 7 => 0x98208213ffd55703a4b0e038617c71c719ffebeb99d759719cb2bffae920d341f080b2ceb8ce401fffe5fc7ffbfbeefffffffb7fc00900903f27ccfd524804a902e797fc7f9cf27e7bbb6d06d583fbffffffffbefffeef7dffffffd61e38e398e3f07198e39a398d35
  | 1, 8 => 0x66ffffc1b6fffb57ffd7fffffe557f27f52491125524804800283dfbefbde381f1ccf7dffddffd667f93fafe4f99faffff9fffcff10248253900c4743f030fc38797fffff59e793f399e79d799eb2bffffffffe4f99fafe4f3f0f9e6cdfa5f836db332afffafff97fc
  | 1, 9 => 0x66ffffc18627e313cf12f33d7400514518000363980000611832bcffe7fdff9ff3fdffffbfffdff112492571f8ffe7a090085204c1934d35ff1fc7fcff0bcfcbe7b8408208438fc1c6610400440053336da4affffffff6db5dbf6eb845fdbff924d55bffff81ffc8ff
  | 1, 10 => 0xf2db0da39e4fcf77fff26fd92e667ffc95fffffffedb6bffffd7113ffedf492fffaa2495fffff47e1e71e673c9f9eef5d65d772de90a28a338e07c7338430e238656e81f81fb6dbbb540014001a00fe3cf3cef3c9f9eee38cb8ce595ffd75d679e0f8e679e75c672ca
  | 1, 11 => 0x44fff14d24bffacc9257ffff9afdf1c7ffe783e3dde79d719cbac009009024020050fc003f001e1e1c71c67100c8e471061c070c260e38e018607c3138e12e339647a75d719d74beb99cf3bf3bdf2a8388388e381f1cce38038c4191ffb6db54924449549250000000
  | 1, 12 => 0xff6db6d7fffd57c3fffffd7ff9917e07e0cb26e5abffe97fecbf157ffc95fd2ffff0fc9ffffffe600492002407884012029f87c00776db6d5b6dddb57ffffffffff99fe4feb201002412494481228c8bf27f06c9f32d5fff53fff9f888db6002497aa40124affaff00
  | 1, 13 => 0xff5d7483fff93803ffff3dcf807ffffffffffffffff7dd7ddebfffffffffd349f9aab2cebccf547f1e79e77ffffffff5d65d772de0000000030d81844b2d72dcb8a3fb6fb6e30d818456dbfdab7e8fff6db6afffdfdeeffffd9d6e91e0c30c271c0a8e071c65c272c2
  | 1, 14 => 0x3f03c47c120004810280892492bb01e2341681e7e1f28ffffebfcfff7f7ddfffffffeffd76001d65b6800a66db500000ca00fc0000000888009240ffc00019fe4feb693446ebfff47ff23fe224924afffccd2a49200000001e7ff3fefbcdf9feffff5fffaff
  | 1, 15 => 0x14514c002828cc000018841af871c201c703e101c719719c8003c30c311c7e04301c734711a6245f81f836dbbb6afffafffb7fc0000000092488955b6c06fc02e18704709c1026389c718719c32bbbffffab6daab7ffff03ff91f9ffd75d64920408449251004082
  | 2, 0 => 0xffffffffcf2fefbbdf7afffd75ffa49241ffec8c23ffff96e5c503c31c33186c0c2214534511a439a06e058db666150001e000f0144efb00124bfd2009257ff7f802071c000c303e188c309719c923c38e38cc301f188a28cb8ce504ba03e038c3606110007e005f03
  | 2, 1 => 0x11249257f6fd57c3f6fffd7ff9805b6dbe001373dc0000691a3ac000000024900055492000000b8000000030c0b86230c24c63248cceba823ffd7d731b6d7e77ba47ffffffffffbfbddb6d4691a3afffbefbdfff5f5ccfffffddffd614388390e3f07198e380398034
  | 2, 2 => 0xc1c710871f838cc30c51cc68a7cfbefbfe793f3dde71d799ebac024924a0003badf000012a40b801248002497ff4000000952000faffcffbcf27e7bbcf32f33975556d26d5ffffffffffe037e8173dbffffce79bfbddfffcbfff5fde1ff1c671c1f9e673ce5fff2ca
  | 2, 3 => 0xff6db6d64920048249289024518892492bf93e67ebfb7e7fff3fc0000000492554802495c956e01e3cf3cef9c4f8f679c75e67aebffffffffdf6feffffffafffd7f878e38e630dc1c4428a68e63485438e084e101f1c0e08cb8ce585f1c71e77be8f8fff5d65c672de
  | 2, 4 => 0xf2ff8ff38e07c733cf32f339756e81b015b6dbbb54001f800dc0000514530c3e0e330c314731a6be5f71f671c8f9e6f1fe5c7f2cecc0360280d833028000300018000000000cb26e5aadb6937ec972abf93faffffffffdb6036a41f8c5d709032c8f8407ffa5cef200
  | 2, 5 => 0xffffffffff37e7bbff3ef73f75800000000004042200000440051838e3804101f080a284b8ce501459419473c8f8e67ff80cea04855fff25764bffe82d27fffffd1fffdf7ddfffffffffffff7fdf7913ffc95492ffe802495fffff47e1cf1ce73c1f8ee7fc65fe72fa
  | 2, 6 => 0xf1e38e33fe17c733fe3ee73b657fa4ba47fff89845ffff92a7c07fdb6db5fff44400ffffed5bf46ee92490000000005b6fe4a9700fffffeb3fff7f733fffff77fe57871c719cf23e3bbd759719cb7bfbefbeee3c1f9cee3ccb8ce594aa03602a492aa400007e007f03
  | 2, 7 => 0x776db6d430d81846fbffbdefdb8012492a000665aa00006d5a3fddfffff5d92fffa0b6dffffff46ee92490249222005b6fe4a9700ffffffff6db334aadb7fb56fd1820e3800105c1c0008228e63403ef8e3fff7d1f1fffbeeb8ce5ffa0070066180e8c400064007202
  | 2, 8 => 0xffffffffd92e67ebf938fc3c799980036a492000abb6d400003ffe3cf3cef7dbfbffebacbaee5bc22000007e0200007e078481400009249280002a83c00000280064e80381f34d81a540016800340c1c30c310c3606111c734731a6acdff5f836dbfb6afffaffff7fc
  | 2, 9 => 0xffffafc3ffdfdb57fffffffbfe7ffffffffc9b33d5fc9e7a1f38fdffeffde793f3ddfffffffffffffffffffbedfdfffdf75f77aff66ffffc0926aa957ffc0ffe47e7fffffffefb7f7fffff47ffa3fe2248248fff7f7dd492012a40b9bbfff6fedb7ffd55a4ffffffa3
  | 2, 10 => 0xf0e38e33bed7d733bef7e77be57b75d759c703e399c7b9f1bcf2bf78ff8ff3c9f9eee38eb8cf597324936fff6f88fffe979f87cff88820003ffd7d201248042100019f44749f92a6389fffe73bd32bffffffff7dbfbfffffebfff5fe012cb2d8005551f8000035083d
  | 2, 11 => 0x9900003edb4005fd24a800002f99924b6a000000012494481228f038e208c301f1882084b8ce401ffb6db579e4fcf779e74c632489900003f6d9556a8003f001b81f97fc7f98607e7116db97ffca8800000000824040000014000a0067f93fa9249112affff9ffdcff
  | 2, 12 => 0xffffffff6db7f6aadb7ff77fd1fe7fff9de793f3ddc719799eb2bfffffff9e4e893a9e4b2709966cdffff832cdfd6afffa5fffafcfffffffffff777abfffff57ff1d5750751ffebeb99ffe073a8320cff27f5f08931e4f3ce3ccf1d6000000000d8330280d8607830c
  | 2, 13 => 0x11249257f0fc5fc7f0fdfcfefba2249000db6eedaadb6bb7edd73fd34d31fffe4430ffffcf53e63ffdf7defffefaf67ffffeeffeb00000001b6d5d311b6d7675ba47fa49241ffeae989ffffb3add203c71c731c4e08321c430701863fffffffc92555955b6d1ffc8a3
  | 2, 14 => 0xf1e79e778e07c733de3ef73f758000000000000000492b92a5c03ffffffff3c9f9eef7dffddffd7f1e79e771f8ffe7f1d65c772ce10a08a138204c7138430e238650892492bf93e23ebfa5e7e1f3fffbaebace3f1f5cce3fcf8de794224924aa40788405a079f87ca3
  | 2, 15 => 0xffffffffefb7f7bbdf7ff77ff5bbb6db6b201002416dbfdab7e8fbbffffadb6fffaab6d5fffff4199fff257fffffffb6dafffff5cf0e38f7f8e07c7ff8e32e3397fffffffff3cfd1e7734d44c522dfffffffffffdfdaafffffddff46016db6f8005ddd500001b568a3
  | 3, 0 => 0x556db257f4bd57c3f27ffd7ff9f76db6d406c1dc1405a181e0c0002db6d0000bbad5000036ad1f9fe924907fffaaf87fffedab750ff492dabffd115ffffff254bae336db6d40001541e05a181e0c304082084e18171c4e18cb8ce5941e30c310e3f07198e39a198514
  | 3, 1 => 0xcc0360292d9772280017001b80667ffc95249112540000481200000d34d7000a0a330000262916e89f7c002497ff40124afdff70062ff8fc10407c202cb12f33950117e07e0596c4cabffe2ffe17f3ffffd20fffdfc80fffffddfe01ffffffffffe66957ffff6adfa3
  | 3, 2 => 0xf4fffe338e27e7338e32f33d657fffffff34d91a552496c81368ccbf23f4e00111c0f24c3c0e1c5fffb5fa7ffbbbeaffffffff7feffffffff4d2766aa493a903d51ffedb6d5fffddeffffffb7e5d73fd24920fff776d5ffffdbf6eb8000000036da220036dae4a9700
  | 3, 3 => 0xff6db6d7cf254783cf3af13d71ccdb6dbffdbf77fffa5e7f5f3fcc182184e08111c0e38c384e185fe924907ffa222affffe4a975cf9e38e3fcf07c7bb8e3ae33965fdf1c759efa3e399f7dd719cb2bcbfe3fc820081089248240814511249257ffefef724900842048
  | 3, 4 => 0x66ebae81b6d7d313ffd7e77be4667ffc95e793f3dcc309799e9204492495fdbf77f5fdbffffffff11249256db7ffd500000952000fffffffe4926e7ba4928d23475ccdb6dbfe793f3dde21c791e3afc38e38ce793f3ddefbcbbfe5bdfffffffff27ccfd6d251b068f3
  | 3, 5 => 0x2248048092488957ffc06fc02e7ff5d759b6cbeb116dbff3bde088bf27f524922255fff03ff91fe1a00e018e3f07198619a198d150800400861b0308800000000002a80d80a00000000001f8017c0c8380380618170c4e384b8c6591fedb6dafffeaaf07ffffeaffe3
  | 3, 6 => 0xbb0006fe490004aa4928000051ffe59651e783e399a6942108123dfaebace381f1ccf7dff9def95e1efbeff1c4fcf771c65e67aeb33fc9fd7f27ccfd76da8dab47f80000000186c0c2210400440050cff23f4fc9733d5ffff3ffe9fdba07e07e9a4ecd500074007a03
  | 3, 7 => 0x8892492bc92667a90000401020000028060010104400000002007fd2492ffff4452affffc952e06cc924900000000001686028300f2ff8ff3980e4763f930fc38796471c001ffebe900d349719c8019bf6ff024922255fff5fffbff80000000165b032aa698a19855c
  | 3, 8 => 0x900901b6dddb55b6d76fdbae7fed96d1ffefefbbffffb7edd7002482406593f2d5492012a40b977fdbffdb6d55bffffd1ffc8fff2ef8ef38e07c733df72f77975000005be000002fe000000003fffffffff9248892ab6dfed5bf46eedb6da80000000492512048a3
  | 3, 9 => 0xffffffffdf2fe7fbff3aff3d7de07fc491cf27e7badb697ffc97113ffc006dbffed56db5ffffeb800000002493bb40124aedfb700902082138e0547038430e038616649b49406c1dc1e00018140c320248248e381f1cc41001084091ffd75d67ffafae66db518460ca
  | 3, 10 => 0xf0e38e338ec7df378ef3e3f9e74c80001f248002540014000000fff6db6affffffffdb6a12a40b84df8ff8165f172afff8bff8dfcffffffffff3fe7fbff3eff3f7db830c309c0022381c519709cb0913bec004101f0802495fddfe01336db6fffffeefd7e979f87cf3
  | 3, 11 => 0x8892492bfffffffd24804a902e7873cf3bc703e399c719799ebae224924afedfbbff492012a40b80e38e39800505198a29a398d35f7efbef78e07c733cf3af33d75a27ffc94925ffd1e492bffffc33ffaebacfe4591c8fe4f390e984eedb6daa49222005b6ff6adfa3
  | 3, 12 => 0x22fc0fc092488957ffd7ffcbfe19344349c9222381fff872bc3083c71c731c7e0e331862062106be5ff09073c9f9407ffe5fff2000d14714c61b838cc000d18869a80000000492665aa924025481719bffff00008880092402409140eedb6dafe0788f87f6fffafff3
  | 3, 13 => 0xf26d86d39e4d4743fff2fd7979048a28a638fc1c6638460e430d5038e2006181f0c46184b8ce49177fdbffc9244495492512048a3808208239e47c73124804210247fffffffffffffffffffffffffffffffff9a6e8f2a965b6739b47fffffffe9a5fdd55b6f5fffaa3
  | 3, 14 => 0xffffffffdb6eeffffff8fffc7fffffd241ffefed01fffffffdc03ffefbeef3c9f9eef3ceb8ce59576001b55b6800bfedb5000005c00000001249552000017001b807fffffff2495167724944c522dc8ff07f13c9e2275fff33ff19fbf1e79e77ffefef775d65c672ca
  | 3, 15 => 0x90a28a33880647238030e0386100000000d80e21a0d80a360d141dff6ff524922255fffffffbffe44d80d8000000005b6816a80a0f0e38e338e07c7339e77e77be55d8002416da00001b6d400000000c704711c1e02311c73073186bddb6db501f8770781b0005000c
  | 4, 0 => 0xf6fffff3beffff77fff7ffffff7725b25406c1981405a180a0c01992492001b0660503f0c0f061800000000001996a8000095205c99b6db7fffffffffe4b8fabc7f9980036a000000012494000028ff38fb8ee3e1fdcee38cf8ce79576000dadb6800b86db500000f3
  | 4, 1 => 0xfffffffffff7f7bbfffff77ff5ffffffffefb3f3ddfffd7bbebadddf7df7000a0a33b6dfef7bf6fddb6db50120440501200000000f3ff9ff7ce27c7b3cf3af33d75b871c3088203e1014519719ca0bffffffffffdfdeefbeebccf5d7fffffffc9244495492512048a3
  | 4, 2 => 0x808208238e07c73186126319243bfffb6a925ffd016dbfffffe8d11b6c00000000002495ed5be01e08208071c0b86271c64c632488892492b4d27e6a800004210007c79e79d24911255041040102088bf17f3249a2a77fff03ff11fa012492036dfff6aa490095205c
  | 4, 3 => 0x1b6dddb5524804a902e7879e79dc703f79fc71971dcb3800924950000000000002409146002082100050519800001100140f1c708071f8380071cd1cc68044492495fc9f33f490002408143cb8e3fce791f1ddfbecb8ce5fde7c71def1c0f8e679e75c672eb
  | 4, 4 => 0x77ffffd7f6ffffd7ffffffffff80492494001777fe00002548172200024ab6d0017f492000000b931659677924ccf570061c070c244492001249dda0092576fdb80157e27e479fc5cefffe07fe03f3ffbefbdf3c9f1ecf3cebccf5d711249257fffffffb6daedfb75c
  | 4, 5 => 0xf1e79e77fe3fc7f3fe3eff3f7dffffffff6c9512f5fc947e123ce224924a03f0ee0f012000a001910048056db6eed500000002000070c30c400000000514d144690fa7fff19d75fff99cf3bfffff2bffffdb5fffffff0fffffffffe7f3efbefffffffffffd7dff7eff
  | 4, 6 => 0xddfffb7ffffffffff6fffffffff77ffff5ffffffffffebffffff3b92492003f0440003f0c05060176001ffc9200095492500000a3ffdb6483fffffa03ffff6fdb80117f27e0db7ffdabffe07fe83f3c38e38cefb7f7ddefbdfbfefbdfedb6daff2788f87f279f87cf3
  | 4, 7 => 0xdd03f03e492224a80028002401fffffffffffffffffffffffffffffffd20db6ffe80b6dfffffe01fffffffedb7ffd549251b568a3ffffffffffffffffffe8fff47fffffffffffffffffffffffffffc4402405d80d11a0000f000f807ffffffffffe66956db512048a3
  | 4, 8 => 0xfffffffffb7eeffffffcfffe7fffffffff6db11255fff45ab228ff3fffceffffffffefbdfffffbdffffe904924440049251204800fffffffff93224abf93cb42e51e67ffc95fffffffe92406d5a173fff6ff5ffff77f5ffffffffffe016da000005dd4000001b56800
  | 4, 9 => 0xb6db7c002224a80000902451fffffffffedffff5fdbffffffcffffff6affffffffffffffffeb9ffffe907ffe66007ffff6adf0088fe492bfffffffdb6c0ffd02e445b6c95fffffffeda4a7f5f173fffffffffffddfaffffff5ffe6004924a800588f800001b068f3
  | 4, 10 => 0x88924003fffffa0124804a90007fffffffffffffffffffffffffffdb6d20ffff5480ffffff5fe01fffffffffff77bffffffffdfffccfff003fffffa01b6d7ffff807fffffffb49f33556c9e7e1f28fffffff0fffffed5ffffffffff867f93fafe0788f87f279f87cf3
  | 4, 11 => 0x88b64b6bfffffffff480fe907e337ffa40db7ffd01ffebffffc01100fc00492ddc800005c00fe0133249257ffffffffe978dd345c22000fc0924001576d8000007e5dff6ffffffffffffffe7fff3fc8bf03f0fc9f33f5fff03ff41f9ffffffffffffffffffffffffff
  | 4, 12 => 0x22d80d80024088140fc003c0067ffffffffffffffffede7f5f3fffffffffffffffaafffffffff47fffedfd7ffffffffffffffb7fc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 612 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 612 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 612 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 612 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 194
  | 7 => 1094
  | 8 => 631
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf13eff0f
  | 6, 0 => 0x459642d444adf7ea4483c76c4442e2b34328f20c4130bf063e28a6163d3c634d3d0110483c344e353ba46e773a52e64d393cb7cb38d8359637e2bb073795f5c533782c8a3365e26a32ae2ad82ff3888f2d29348e2cf30c832c168bb82aa3186729b05f14299d8bed292095b925f2f32723eb25be227dd52f21327d251e4349791c9378fc1bf062291ba21d3019f3dacc18f2d02617a4ec2915996ad7158f4c80119b943110f35785103b75410f6d5c600ef5cb580e65cc8d0db6a65d0cf5cb980c6f66500bbfae0f0ab296ec09d4778d08bbad3608b57c68085a0a3d07dc9dab0715c12b05da0f78054f4b3c04c94855043f70d202c9d85f01130f3200579e56
  | 6, 1 => 0xa6cbf093a4f8ed1ca433303da3e31daca2e9a8eb9d9e4d359cc9ddf19b21124d97566709968010aa9627278c95fcfd8c943b8237943396279396773f932ba7cd92e7006e91ce773f91a0aabc8f71a4c18ee5be638dc9497a88f472968846341f86ab8a5a85870dd78481f63d82e46cf4817a4e9f7f3bcd787ba217f97adaf94f79670ed5794b31f978f9d60a7786dd426f0828046a55453c68a0861a68909014685fa161672a17756301468f5fdbb7ae5f7e8fdd5f3dab245b203e1a5970f9a457d69f4757c4d9b7556c207454810320546f6d42520bd3394fdd63bb4f475d944ec45ac74e6c99324e0507784c91e4904c725a354a696603486fb81c46667cb5
  | 6, 2 => 0xfc8b59b2fb2d709bfaec8be2fa1bb99bf8b53120f7aeac9ff77cc70ff6c1b562f3365544f2cf9289f2affc07f28eadd0f1ff58a8f1dbaab7f1b23549f142d9b1ee4f43edecf4ddb2ea4bf5e1ea3761ebe9fb9a9be80d844be407abc3e3a3e0c7e385dc4ee10e99b1dfe1425edf514411df295f8cdc4085addb30ca76daab8f54da8f6e14da427486d5a79551d439b108d29c27bfd1c12442d1809773d019cb6dcc255f67caea0bfbc8519a10c69907c6c62537ddc40e01fdc32d2159c1bdee8fc170b670c043bb34c02136febfd0497bbde1c013b9fc9295b9653da6b7475a27b5979071b38049aab3157a09b047b826a9d7c4a1a9170181a9102c3ba906cc3e
  | 6, 3 => 0xfff204f2fd8ca2af
  | 7, 0 => 0xb6f40850b4507a70b1cf3e20a7cc24e0a6e173a0a6cb8d80a4c4fb20a448bfe0a27a3d70a106d0709f56c9e098867910975d7d209380fd4091fd95e08d2564308c240fe08aec6690846faa10845c53908227854072f7f9a06ec477606eb86ba06eb5efe06a5887306702c4b0653c13a0648ba3e061fa530060df97305f4b6be0562d82e054d91460508f76c04f27c6e04f161ca04bc78390488472a0469870f04423e6404311bd203d63cb303ab2eb50393a40503864bf0031c44c00313303702f837d302bc342702af43b60285c8da026759ff0230888001f2ab5901d9bbc601c8edaf01c0a2e7017d6c28012c01f600ddacaa00c659e600a4a32e002483ea
  | 7, 1 => 0x175808f017115e6916db87d516d9da46165ad6cc153bfe3614e84c7414e04d8314c20e4a14c07eb1149d5878149189b6146ac20b1467593813f42cec13f1825713870ab212f79db512e1a7ed12a19c301297dbf8126d91141268610c124f981e12373fbc12344f221234443f12210860120d0f3e11ed677b11baf47f11ae482d10fe772e10cb24df10b7f35f105fae6e103c930010315fad10215d4f101631ce0fd0eae90facef040f63c4990f51ff090f00ef090eda3acc0e9bbe830dcbec5d0dac57240d69f8b30d314a0d0cebf57e0cd2b54b0cbe7aec0ca67d530c7697f70c52304c0c51f0e90c3f7a660c2733d30bffd62a0bbd3af40bb538790b9cd77b
  | 7, 2 => 0x2829122c2814a9932800a8b127b71d74276fbca327658a0526cf67d326bde4b6269218732690bff9254d36b024b2ba8124add54223f4142323e6a35b23cbd7ca22e8322522e2f89f22bed46022508b89221d024921b8a3e12116864820e5525020cdd00120b3177420917237208e2214208cfc252086e9f0202c095d1fc36eba1f60509a1f49f7551f4709081ec7629f1e6421681e502afe1e4bb9171de50b0d1dd37b561d63285b1d5ce7251cadccc41bf5e1041bcfc3bf1bcad3701b69c1021b37b0251ad303bf1a74c3591a1cd7b01a1c587a1a05dbac19f6988819a37236196f8b13193520121931313f19011df918fa93691806a6f717d0b1b817bf34b4
  | 7, 3 => 0x391876fc390fc926388b9820384608913798d139376dbe9a373c43c536e9b4de360bb4e535a094a83582d5673580e82b3535c06535179ab534fe19b334b1ebf2349c32e3347febe2341521d833a87e5b3347b6d532607e9c320b3f6d3202a67731fa49f931ddb2e431b1172130f8a76830e2f8b830cc821c30bb4465306c487630096b342fc5c9d62f547a8d2f3b37e52e8bd2fe2e2e78a52e2c100c2e1b1a982dd1e7c02dc2dfc42d964cd22d81fb0b2d3c4e342cd3970b2c25ca3b2ba14e5f2b6264c42b57d14a2b03ffa72ae907422a9d14172a5c92ff2a23497e2a1f19042a07e8e329a144a8296f7d68296063cd2891e9e22879f2b5285c4dd928370b72
  | 7, 4 => 0x49dd75b749d14abc4982a83a497468f2494aa0a148eba98648d1af4748a7e7ea48a08456483e998a47d0da874766e93c46a7880d45f9c48845d30e8d449cab7f446036eb43ff596443f0fb0443b590c3437dd1d542d7748a42d148494249f5eb4238d4a8420c42fc41e1cfe04173eeaf41665d3f41642d7140fe280f40ca57f640b572d7407d2a904062af313faf4df33e64f3fa3e2400eb3e06d4c33da6c0433da1925e3d7fd1de3d79f0be3c6ac7813c56b9103c3132a73c0b48e53bdd40a63bd8a15b3b8770e43b61e9e63b5279633b4aeb913acbca7e3ac20c3b3a98b8af3a6769953a67503839c157c739b5888339a231d3393e2975393070e13926d0fb
  | 7, 5 => 0x58024fba57e3f66c57b36da4577cac4657542c315705487256832d6156764bea566cd1dc564a25305560122954ff0d665498acb354907275548fb1ce5476faa3543b8d5a541c01f053f4d42853d69f4a53ba1c8253ab03fa536a91e25320374052ffcd5b521abe4551ff286251faa84251d1fa4751b27c0b5172d67050f773b7508cb81250705f925025c54b50145d9c4ff417044fc893494fbbe0534f794c924f3dc68f4f2eb7bd4eddeff44e924c5f4e6f646e4deb8f024ddd2f934dcababa4daf738d4d6518eb4d5c95d24c83a5fa4c76b6584c22658c4c1f5fb94bb054c54b96cca04b49022a4af492384add0e754a3fadf24a35a3c04a1e2fb049ff5948
  | 7, 6 => 0x67fe6ecb67cdcc3e67a26e0d67886c8367506bad673ef0156713386466a570c9664e8db9662ec62465a550f9655ad61764f452d764e7d4c564e74fd264e4a61b64c9200f645fe74f64551343640b0b2163e67dd563e0daa363abe7b7639ff5ea63902cd5638adff96334090363336e26631001db627501436212ade96200f11861f528b461b2090b614341506105ed17602d75d85fd8f5d75fc444005f57bf115f337e7d5ec9c80b5ea479365e7a70745e7a48b85e3963ff5d81b6995d6411ef5d2738d75c7888225c37febe5c240b335be9bf4c5b9a116a5b5bdba75a659f5159f643b959a76ea15991bd9f58e63e3958909817586143f3585f81d55829c5eb
  | 7, 7 => 0x79f6d08478ee77ba78ea442b78d1f4b4784311967827639378273e6277c7038b774daf85769cb79f768628ac763e52c0762e75cc758df98c7516bf6673d834ca73c3aba07378819a736600f47318b35072f8aabc72f0c8e172d5e80772c5d439728c1df77265fc277261ed7972562a0c724ed3ca722f1a60720bcf6a71f620ba7168e670709007b3706e7105705096566f61bd9c6f14064c6e05440d6dff6f096df22b9e6def1a866dc9ac696d9071996d0f56f16cf6ca2c6cf2dada6caaddd26c0254856bc734426b956cd36b828e3b6b7f01cc6b606f4e6b2975c86b04a4196af397156a5d6d8d6a58b33e6a28163869cebe9e69c6793a68ca4576683442a4
  | 7, 8 => 0x87ef607b87e64047879cb8be878099b386e6368f86e56b8786d79ddc86c239008698f625868e9052862eae2a85caad4c85966c7e85820d0485325e8684c8a2318492fcc7846045eb84408b86842ce84783f37ebe83bda70983b60a8a83a36f53837e504a82f8317e82af60f1823e0c4581fd568a81f9df8781eee4a581ae02be8168d1ec816145a28159c9f0809a2239802b49f2800163fe7fee75a57f7740317f6653577f22958b7f16c98d7ed72b9e7e6a34f27e36f1407e1a41d17e09bf007ddf8e827ddc08ac7dd0fff87d6a1ca67d0061bb7cd8d37e7c14b8b77b92d5907b694c667b4e07a07b2cdee67b286e4b7a7d51517a71e2597a4dbe1a7a335750
  | 7, 9 => 0x95ec4d45957ed42b955aa24e9412f55d939604c393358ca092fd1237928f37499250f5f591607a009126458f9117501e9110daea90f27a0090d4b8d690c31ddf904f95f39041c92b9004c8ca8ff34ee78fe4f7088faa386b8f97414e8f0439188eec82708e1e958b8e1bccad8e112fb38da15e9c8d5841f38d4c72af8d44168d8d3346fe8d31ab898cea8bc68cea640a8cd57b3f8cc75b0d8ca089dc8c692abc8c6299ca8c5bedf68b96d4848b41cc588b313f378b09f57a8b02c9b08adf24788ac96ee18aba84428ab5742a8a93a1ca8a6c67b38a11c34589aeb17089a8159289791292896d434e896c9c9e8955c375893e637788e82bac88816c4988100a5d
  | 7, 10 => 0xa5b70c88a5634a12a53e5d47a51e3323a4fdc4b4a4f402a5a4d55030a48c7509a46037bda408e3d7a39b1c5ea38b0130a28cf627a20951b7a1f05e96a1e9765ba17419bfa13bc272a13492f3a11191f4a0d0ad3ba0893b6aa04414b2a01b72379fabd1cf9f8d98769f68ceb49f473ef19f0023059ef1634f9ee8402f9ee672889eb668fa9e6d2d9b9e57715f9dede79d9d94ea5e9d693aad9d2c109c9d12b76f9cbc98229c8f7fe39c542b6c9b6c60a19b680f909b534a2b9b096bbb9a9a9c9d9a3a2cdd99e8769b9966806a991a769d98d1428798a1d40c97acbdb1979656a29787e5309757991a97332a149726fb0a9714bc0196cabf2796918482963e4554
  | 7, 11 => 0xb725aa10b6da3fcfb6b87180b5f12616b5c4cee2b5a4d64fb51290e2b47ff5d5b4287031b39f40f0b398956eb357b0b5b3467aafb2de4f3db29efa65b2547671b253f4acb1a32fb5b17be717b151df95b14e9730b14d27d4b12b8a76b096b845b03607c1af18598aaf12edf9aedcd46baec5fbf8aec4d780ae999dc1ae42d19aae320383adc0bf04adab6a14ad8d2de5ad3ce00bad222919ac52b293aba17a17ab658904ab51ddd3aad7c162aac1d3c5aaab4b85aa85986baa7b3ef3aa1d5a1ca9d234e8a9c4022ca9adfe84a9873909a95aa311a8dc3fafa8dbced6a8d1e28da7c9973aa7a34756a6f7308ba6a4e888a681b100a668c145a6076445a5efcd55
  | 7, 12 => 0xc3cfae4fc34d2b99c31e5a8dc31dbbbfc2c12ac0c2a9caabc2938dd3c28dedf6c244f79fc219a844c1e6d52bc1a882d3c153693cc1275bc5c120a13bc0e62d03c0c41093c07bc497c0705731c047c27ec03691f8c033dd35bf9eb5febf6e1062bf6c937fbf071140bebb03bdbe8be309bdb64b1ebd860946bd5d6366bd482c64bd3a3532bd343ab3bd26a849bd0f724abcd86f7ebcbe8b6abc9a7581bc42ac35bbed647ebbacd4a2bb8d5eefbb08f23ebae5d9d9babe8c3aba98be81ba7e2584ba4f30a2b9c83264b9a197a3b99d2edcb97e3405b8f93c85b8f1c043b8d0c4b4b89c9b0fb8326cf4b822591eb7ae08a2b7a1f54db777c4cfb7599c14b736e016
  | 7, 13 => 0xd3984e2ad3641df7d3407cefd2a1eb78d1c2410ad1c1d359d1b51155d1b12bfdd17678aed10f2d3ad0e8f49cd0a536ebd02833bad0070b00cfb91ec9cfa4cb5dcf81ad46cf8088dccf40c71fce860bb7ce183ed9ce143b7dce08cc85cde4a846cdd53e1bcdd1fc9ccdb430fbcd97494dcd88a925cd1e72efccf611f9cceb452acbc0b069cb89f6b2caef98cfca4e20e1ca299d24ca1f6623ca0578e5c963a642c952a32ec9173a43c8bc96b5c8a1fef6c8755623c861f688c8024131c7d6cdfec6b66a53c660c04bc62dc337c5fba838c5f8d7a5c5f7f547c5c6048cc579d2b2c506b13dc4ffd09cc463f80ac45af3f8c439c78cc412c2bac403ad38c3f8e2d3
  | 7, 14 => 0xe17f25fde169774de123dac1e11b01c6e059d6cae0316550e0277a65dfcc4edcdf7e4a35df6a9961df0f2d53dedfcd84debbf3e3de635fcdde1a2cf5ddac1979dd8c6fafdd7de9dadd777b33dd0386cadc536908dc1e7956dbf4f892dbb46fdbdb57c61adb38df51db33a2eadb126aabdae8fa02dad63e3adac1a11dda7580f9da2b0fa7da208f12d97dce5fd969bdaed9540efed9245769d8465216d83d9c09d79fc674d7547389d73a597fd7377236d7227789d70c6e5bd6724d8dd670a0d3d66d17e9d65b3f0fd621e117d5dce761d5c22955d59440b6d58d2b10d54c0da9d4faffb6d4c3fe82d4a41cafd4a27a0dd48eb43cd46a395dd3beedddd39c51fe
  | 7, 15 => 0xf21c923ff1ad36a7f10f8f43f0f93e04f0efa983f0ec4dbef0dd1ef9f0c94cbff0980234f0934123f040f900f01e2c64efb97255efb7bd87ef189e53eefdf988eee682d4ee5db8d9ee587d50ee4424d3edaa811feda1b045ed71f378ed1e88abec3446d8ebf66933eb8a2c20eb7388ebeb5b6847eae1bf4fead7139aeab87239ea86bbdde9b23a08e8d3dd55e8b66f58e892bc86e807e96de804970ae7da129de7ce666ee75ca57ce668c321e5fdd998e5e7e021e5e5d6b4e5cf861ae5ca9898e575d4bfe51bf545e4fa7372e4cb9d88e4802607e44924d3e406020be3d1af63e3ae8bf7e32084a6e2bad37ce2a5312be29b2344e2134819e208b0c0e1a18727
  | 7, 16 => 0xfe7a9e70fd9c6aa0fd7a852bfd5d2f32fd3b8b21fd1e2335fcef2995fce00f9cfcd4e632fbc1fe0ffb97cd91fb914d86fb7b65c8fb762a92fb70e3a1fb56e8d8fb1d43cffacbcf63fab4bfa5faa106b5fa82cad5fa7ade33fa72eb9afa479e7df9ff19d6f9dc8960f986b781f9512a3bf93ef3d4f905cab7f8230059f7fd7f57f7cb9982f7c7322ff72cb833f71e18f8f6e9d742f6787feaf6598d22f5e3b212f5aa601df5a78820f510cbeff50fd292f4d3bca8f4a8c1edf4a87c20f4737d4cf4216b0bf4182a96f406f4ecf3ff4328f3e928d1f3cf99bdf3ba0ee0f3b2c976f3a0b23af342bbfbf3288bb9f2d47587f2c921e4f2a9e2def2426102f23eb278
  | 7, 17 => 0xffd52eb8ff8e117aff6babe3fefc7330feda9194fed01455
  | 8, 0 => 0x15837862145fd9fd13d5d671137c4e3813753dcd12dcf80212859ef01203cd3d11f56dd811aa665d11984aaf1133706110fb98ac0fccaf800fc3b1df0f3fa5900f3808bd0f1efb710f0eb80d0ebc67fb0e0815b50dd52f760dcb36fc0d82bce40d1f0d050c773f860c0d30c80a944c7d0a7c280e0a7084620a39349c0a332f510a318f1509de22d109d68ccf09b19a3508f35af2089b0806089092cb0833f08107db97c807c4f17b074f616d069910f8068a02260611f02b05dedabf0542e9eb053879fc04f0cf2c04d926380455b2390449746d040b579703b7b653030b9f2e02aad2c5025d084f02364b0c0225911701dbcf0800e490f200e34df100ddf2a3
  | 8, 1 => 0x32f7a62632ebe77731e4c1ee31cd2cc231caa44b31a908833157935130290db42ed6cecf2eaf12402e4d59812e1d54c32dbc729b2d8692982d616a342d4e2c012c6412602c1b908a2c07c3d52b6edaf12aa02e0c2a709c1529c1469029bd37e2299e18fb298a64c9294fefd2294880552946da2728c93b4a281f54352795f4ba263c19f4254a64ef24ebbc022406283b23c8f7f12337f35b22a83ace227957f7209f67771fdcceb81f233dd11e6c691a1dedaf2f1cca14431cb620801c4f9d401b5837d81b23c1681aea0a4d1ac0a6871a8a871e1a19358c19cec221194af0fa191da0511884162217beeb921795e89716bebe4f165c071915d5932115c9f8f4
  | 8, 2 => 0x462e36a1455186bb451890474506208844fac76444bce07c43baff444328eb014319324343007ac442a966054273a13c426ce24241ce8a6741bedf3841579f7d4127055141082a1641063c8740fbaa5140f5ba42404f1c0b3ff68f7c3f3c68383f2081f13ef803273edf9d383eaffdf93e95daab3dd5d1c13dc259163d79f0be3d5b38783d4653de3d421e443cecc7523cc3a4413caadeff3c82caf53c5a87423c1a0eb13b7a38d33acd677c3ac240543a93fdb63a909cad3a5d6d8d39b9f00639b588833958a0f3393070e138e13390386f3fd637db8c59379bce51378e462f375cae6736b8da2f3674907335fd664935d682b235758c3a353ad8eb343d60ba
  | 8, 3 => 0x63e0daa3638ebfe4638c7ff96379968f632cf898628e8b8f623d59bb61ea5a3f615fcb71611f4c9560e283725f0070025e7a48b85dfdfb1f5d9313835d17cb925d16d8ca5c4f4d0e5c0969285b642e405abc8ed05ab1743c5a9e160e5a718fc259e10fc758d9d417586cdc5d5843cc1457071c3856f6dacc56e8bb2356cab36255ca6f1f54faa4b6549491a2548865cf547a381d53af9a6d53a138d55398c6f2536d36bc52d9dbb35288adbf51e8ca485169f3c25146eedb4fb656414f47666b4ddd2f934d8b8bdc4d654bd94d1f0d0a4ca88dbe4c976bcf4b8bd0864b68370a4a3e12424979bcf2493fdda948729a87475dbbe84732c7a146710d20465f8381
  | 8, 4 => 0x7b71e4607b42f7367b0689127a73dcc57a72d5957a71e25978684b4e775fe21d769239d875835276757c98e97506df3b74c2d76b74b531aa741b9d7c73f5bfea73d8428573c806ee737eae2a72de8bd9722f1a60716e180b712eded37124643070c409cc701cc08b6ff842d26fe334a96fdeeb236fc23a426f7703606efb5b9c6db13d6a6d9071996ce1db266ccba2d86c7230226c21c35c6be59fe46bdfc9916ba28d866b6945db6aa615616a49ed7c6a43e0666992b6f7696c7d4d68cac957687be4eb686b79bd67fd978d670c27f96673a3f3661c891c65b7cff065a9e554659bd6d4658d4dec657e3cb1653f8376652ae40364fe0ced64bf7039648b31c7
  | 8, 5 => 0x988a940b96d0746a96bfd52d95f6170295cf9faa95a5e4029575775e94964da393ed392e936e5d7d93676f2d92e93b1e92e0a5cc92b76c1d925f47ca922391349222e770913f15cc90bdf7528f50254b8f07ff298ed83cbc8e9eb3de8e6174548dbb17a38cf9d90f8cf5db518ca08ee28c564a1f8bfe1f158bbd1c568b44b64e8a80765f896c9c9e8870e3ea87d44ae6879cb8be878bfb77873abcfc86ca8c4985618e7785096e7584a4eb09847d64f584515c6283f51b858245fc6c81a96b4a81825f168059a252800163fe7fd0a08c7f3218677e66cd0b7e1a41d17df89e587ddf8e827d7af2fe7cd1c3137c5139427bf5a68f7be06ce07ba151157b9511f5
  | 8, 6 => 0xba5dd02cb91bb9acb91526ddb8d96746b8acea46b87c35b6b873dd03b77b7096b5f3d32ab54ee1f2b3f98d29b359fd8cb2f317fab1c03c6dafb0ccd5af18598aaec60e88ae13f666ad2b887facd12ef0ac905a35ac6a2aeaac36fad4ac03c689ab8343f3ab658904aaa5def9aa913bfaaa8f5ebaaa3c91deaa179779a9dcb0daa9950cc8a9873909a9167427a854886da8249728a7d86a90a7d6ccb2a787170ba58c2264a570bcdca54897d8a4b1058ea4219285a3bc95ada390573ea381d7eaa31aba40a11191f4a0cdf1f5a02f27be9f796eda9f665d639ea809f79e6b37349e2ebeaa9d9b0b2d9d88b8ae9d5b548d9cf9dcd99c2db8489a6fb1559980045f
  | 8, 7 => 0xcd2c68a3cd221a8ccd087d4bccf611f9ccaea0ebcbf8a2e1cbf453a8cbc2a3a1cb644391cb56f0a8cb4cccc0caff024acaea6e3dcad798a1cacc134fca247a61c9819739c8d4d1d4c7b2b977c7a1eb60c749d4ecc6961c3bc666052ec65c11b6c5d12534c57106b6c439c78cc401c7bcc3fbbc62c3c94e1ec32161ebc319c056c30c1d85c2f82f95c28895cfc2838668c25b793ec23db30dc1c961a3c1a17268c1905420c13ca045c0b1d38bc0847af0bffa6377bf932072bf5373f7bf203be4bf043721beaa9bedbe46a967be3cff8dbe137c31bd343ab3bcb47917bca839f7bc493651bbec2fc5bbe65413bb73ec4ebb6cf243bb57e24fbaf6b536bac7e909
  | 8, 8 => 0xeb2abf7bea52f08fe9d0a27fe9b49d18e9b0e5b2e98d012ee90c618ae7a23e5ee7484ecae682d354e60659a2e5b9d19ce548998ee4f1973be42de242e3d8d44fe39c45fae2b31bb3e1daa23be1b418c1e052c65fe02ff8c6dfdc66f4df752a01df3590d5df3041e7dec9a6b6de745541dd4e61d9dcdb46dbdccf8335db9620ccdb22e5a3dadfddefda3e4308da1a38e2d9ce1a0cd98aad38d8a178c2d85ec19bd7202886d70629ebd6d9413cd6d774dfd58cc4afd5785759d4faffb6d4f91132d3803890d33ae6d7d3360f72d3261dd9d2ffd68cd2ef6187d2e7ae7fd2cc32a8d292fa8ed170931fd12c9509d0a58c92d0a04b2cd037d80ccf2bfc21ce88a557
  | 8, 9 => 0xffdc5800ff4ee851ff42f187ff1600c5fe120a71fdae81a5fbb7c077fbb07c3ffba678c4fba4bd59fb97cd91fb7f6cb6fb7dff07fb692170fb443382fb10db2cfaea3f8cfad91c3efa8ae9a3fa551912fa15893bf9cf5244f98822def9305a69f83aaf27f7e43a7df6ba45b7f6b1a46cf65a6128f649ea54f6288c93f60d202bf5fca222f589f083f50052a3f4ea3e47f4d53b27f4985f28f42190f3f4063ffcf3f7ad9df3b5d1abf3481209f2d2750bf2721ab8f1585dc2f110d2ecf0cb414af09436ceefced22eee40ed3bedd61869eda38237ed407379eb937f53
  | 9, 0 => 0xb2f317faa31aba409222e7707b9511f5586cdc5d15d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1011050002820a00008414000b0828000a1050000c20a00048414000708280000006000000080000000c0064082800c01040000000a0002040e320a102800801030001820800000008000000080000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x842008021190820804410402004600840200821
  | 6, 1 => 0x184010500108011208101cc109822100a110041
  | 6, 2 => 0x3144108440004200840010820400210180108040
  | 6, 3 => 0x2002208046104220050009809004060a04241001
  | 6, 4 => 0x802000502094200844009c62404c01080650022
  | 6, 5 => 0x1042108000005010880011042504410882100441
  | 6, 6 => 0xa1
  | 7, 0 => 0x6042711c271094212c6210441508000082b3884a
  | 7, 1 => 0x844b8ac503a80e6382c488425818a7a80c101cd
  | 7, 2 => 0x418b601ab384425882c1305211da10b0277b047
  | 7, 3 => 0x8981588228882a11c3251e62588e251c27585a2
  | 7, 4 => 0x4056b028223ace15044f3b0271016c3bd8a60601
  | 7, 5 => 0x128cb61cf2a45e16302013d41109673854a108e0
  | 7, 6 => 0x922139a4000621088218b98b82c0c11e6012c27
  | 7, 7 => 0x3a4006a8074284801c205b4213860713c4b6050e
  | 7, 8 => 0x2e2102c2271ce24b022084410b14114ce7608e7
  | 7, 9 => 0x5b1e75c62132e2c58587008540ac443ae614844c
  | 7, 10 => 0xa44a089816c141108e75304a3854b0082299841
  | 7, 11 => 0x89b21084b9b82202c4212cef6296a6044b10542
  | 7, 12 => 0x3a842530ea0b02b3858038527152025ada10856b
  | 7, 13 => 0x3a8405aa0b689ec884ea5042c09c210864242d81
  | 7, 14 => 0xac2c104426398739c4f0b0405b44a0ad4a10540
  | 7, 15 => 0x84217318790851688205304a388296358b41d4c
  | 7, 16 => 0x80251d4f12c270b0e1385485c4220820209d6a
  | 7, 17 => 0x53ce763c2a1418291db451c21025e262e4a11dec
  | 7, 18 => 0x305623c1a992d871058210d823b8e7084e73c801
  | 7, 19 => 0x5882c4842c59cee144271416261c213d0226804b
  | 7, 20 => 0x218009c2a5022a0054e39ce209ce2131620042c
  | 7, 21 => 0x8896c09d6c0bc608b1821044708a610a8a25a8e0
  | 7, 22 => 0x908025cdc03b85362820034070844112c2152e2b
  | 7, 23 => 0x8298d4080a08821939670a82239d8279cec0b021
  | 7, 24 => 0x9c275282279c2a0894a105870844a730e1008e0
  | 7, 25 => 0x605606056f5842d5082b5c840380e11898b3a801
  | 7, 26 => 0x384220842860021708f1084e001c411003039c41
  | 7, 27 => 0x12847504021284053c2c1082b58040104e1604f1
  | 7, 28 => 0x44ea6494b0044160182080e16887339c2e02c4b
  | 7, 29 => 0x5a9a1704475b14c09c410857031c411044700420
  | 7, 30 => 0x6ac4a104e15b561109815bc4f108271084b0300f
  | 7, 31 => 0x10971382321290799d4c61c4c10581384413a9a1
  | 7, 32 => 0x6082a525470802759e0e524ea11c42101028898c
  | 7, 33 => 0x9ac21088ec384ea61d819058a8a84162c410b02a
  | 7, 34 => 0x1cb3c021
  | 8, 0 => 0x601813ac2161c2d81d823882b6298291d6759cef
  | 8, 1 => 0x3b16739d6c08181130e139dab61c2c1442b58421
  | 8, 2 => 0x538ef1058c0284761c51630e0129625a9413b0e0
  | 8, 3 => 0x39d671044c0b0e239c2c11c0b3b9a159d8262ce7
  | 8, 4 => 0x6044161c47131407ad81388e13894b384ea51ce1
  | 8, 5 => 0x530e161ce03b0e25856b09cec5b58b09c2961c07
  | 8, 6 => 0x3816782cea5894b634403a9600a9e101c2e60421
  | 8, 7 => 0x39d8791c010b4ee388e251c2f50967088eb0b0eb
  | 8, 8 => 0x9c40589625a8e70b20b3b190389821484761c2a
  | 8, 9 => 0x59cec11d6209d82984213a9623856b39dcc3b162
  | 8, 10 => 0x59d82385471300738442000ee880e73862100967
  | 8, 11 => 0x61c023844108027001423864b105470816a3ace1
  | 8, 12 => 0x1d7191cec3ac4162c2039c020b02c3882a10447
  | 8, 13 => 0x44c3858262ce239c273b0ec6015011d8b5896a
  | 8, 14 => 0x5ad875862d5ad6b6058761de239d4762de250542
  | 8, 15 => 0x39c27604273ae4761ceb11c2159c4761ced3b187
  | 8, 16 => 0x1e139cec61ce13b0e209ce259d613ad8b61e02
  | 8, 17 => 0x51d825884a08550544e113a4270847501670a8e2
  | 8, 18 => 0x13142808270a94059d8139ce191c4762d8b3b021
  | 8, 19 => 0x9626280a628e789ce7a2c2158821
  | 9, 0 => 0x1ce739ce7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_116 roots_116 5 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 2 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 3 => checkCutEntry dom_107 roots_107 6 s ws hint
  | 4 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 5 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 6 => checkCutEntry dom_123 roots_123 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 205 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 205 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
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
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1403 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 1392 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1403 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336))))) (range_split (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416))) (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512)))) (range_split (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592))) (range_split (range_split z7_608 (range_split z7_624 z7_640)) (range_split z7_656 (range_split z7_672 z7_688)))))) (range_split (range_split (range_split (range_split (range_split z7_704 z7_720) (range_split z7_736 (range_split z7_752 z7_768))) (range_split (range_split z7_784 (range_split z7_800 z7_816)) (range_split z7_832 (range_split z7_848 z7_864)))) (range_split (range_split (range_split z7_880 z7_896) (range_split z7_912 (range_split z7_928 z7_944))) (range_split (range_split z7_960 (range_split z7_976 z7_992)) (range_split z7_1008 (range_split z7_1024 z7_1040))))) (range_split (range_split (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 (range_split z7_1104 z7_1120))) (range_split (range_split z7_1136 (range_split z7_1152 z7_1168)) (range_split z7_1184 (range_split z7_1200 z7_1216)))) (range_split (range_split (range_split z7_1232 z7_1248) (range_split z7_1264 (range_split z7_1280 z7_1296))) (range_split (range_split z7_1312 (range_split z7_1328 z7_1344)) (range_split z7_1360 (range_split z7_1376 z7_1392)))))))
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
private theorem z8_848 : ∀ i, 848 ≤ i → i < 856 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 848 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 856 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416))))) (range_split (range_split (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split z8_480 (range_split z8_496 z8_512))) (range_split (range_split z8_528 (range_split z8_544 z8_560)) (range_split (range_split z8_576 z8_592) (range_split z8_608 z8_624)))) (range_split (range_split (range_split z8_640 (range_split z8_656 z8_672)) (range_split (range_split z8_688 z8_704) (range_split z8_720 z8_736))) (range_split (range_split z8_752 (range_split z8_768 z8_784)) (range_split (range_split z8_800 z8_816) (range_split z8_832 z8_848))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 56 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 56 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920934594904436959547477721088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [6, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_99774__k11_aux

theorem PEqualNP.Outside.V_meta_99774__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920934594904436959547477721088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920934594904436959547477721088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_99774__k11_aux.upper, PEqualNP.Outside.V_meta_99774__k11_aux.lower⟩
