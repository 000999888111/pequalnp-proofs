import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109898__k11_aux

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

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xfcc00000fcc00000f0000000f0000000fcc00000fcc00000f0000000f0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffcc000000ff00000000000000ffffffffcc000000ff00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfce00000fce00000f0000000f0000000fce00000fce00000f0000000f0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffff0a00000ff000000f0000000fffffffff0a00000ff000000f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffcc00000ff000000f0000000fffffffffcc00000ff000000f0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffce00000ff000000f0000000fffffffffce00000ff000000f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_94
def pairsG : List (Nat × Nat) := [(12, 28), (14, 30), (20, 28), (22, 30), (22, 86), (24, 28), (26, 30), (26, 90), (70, 86), (74, 90), (76, 92), (78, 94), (82, 86), (82, 90), (84, 86), (84, 92), (88, 90), (88, 92)]
def r1sG : List Nat := [12, 14, 20, 22, 22, 24, 26, 26, 70, 74, 76, 78, 82, 82, 84, 84, 88, 88]
def r2sG : List Nat := [28, 30, 28, 30, 86, 28, 30, 90, 86, 90, 92, 94, 86, 90, 86, 92, 90, 92]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [28683173254684]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x106bde61
  | 5, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x222222220000000022222222555555550000000000000000aaaa000000000000aaaa000154015400000000015401540282828280000000028282828444444440000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x346c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 95 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xef6bff00fc3f30ee33347c3b00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5ef6bff90fffffaeefb75fd7b90
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 18 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 18 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_94 == dom_94) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_94 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_94 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_94 roots_94 goal_94 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_94 goal_94 := by
    have h0 : isConstB dom_94 goal_94 = false := by decide +kernel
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

end S_94

theorem low_94 : Lower dom_94 roots_94 goal_94 6 := S_94.noCircuit

namespace S_122
def pairsG : List (Nat × Nat) := [(24, 56), (26, 58), (26, 90), (32, 96), (34, 98), (40, 56), (40, 104), (42, 58), (42, 106), (48, 56), (48, 112), (50, 58), (50, 114), (64, 96), (66, 98), (72, 104), (74, 90), (74, 106), (80, 112), (82, 90), (82, 114), (88, 90), (88, 120)]
def r1sG : List Nat := [24, 26, 26, 32, 34, 40, 40, 42, 42, 48, 48, 50, 50, 64, 66, 72, 74, 74, 80, 82, 82, 88, 88]
def r2sG : List Nat := [56, 58, 90, 96, 98, 56, 104, 58, 106, 56, 112, 58, 114, 96, 98, 104, 90, 106, 112, 90, 114, 90, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [81544691202144, 46292404953144]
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
  | 0, 0 => 0x3e0f03e381e7003ff180001cdaccb7fe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8f53eb8be7adfff7a42a9ddaccb7ff55c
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
def pairsG : List (Nat × Nat) := [(12, 28), (13, 29), (14, 30), (15, 31), (20, 28), (21, 29), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 28), (25, 29), (26, 30), (26, 90), (27, 31), (27, 91), (69, 85), (70, 86), (71, 87), (74, 90), (75, 91), (76, 92), (77, 93), (78, 94), (79, 95), (81, 85), (82, 86), (82, 90), (83, 87), (83, 91), (84, 85), (84, 86), (84, 92), (88, 90), (88, 92), (89, 91), (89, 93)]
def r1sG : List Nat := [12, 13, 14, 15, 20, 21, 21, 22, 22, 23, 23, 24, 25, 26, 26, 27, 27, 69, 70, 71, 74, 75, 76, 77, 78, 79, 81, 82, 82, 83, 83, 84, 84, 84, 88, 88, 89, 89]
def r2sG : List Nat := [28, 29, 30, 31, 28, 29, 85, 30, 86, 31, 87, 28, 29, 30, 90, 31, 91, 85, 86, 87, 90, 91, 92, 93, 94, 95, 85, 86, 90, 87, 91, 85, 86, 92, 90, 92, 91, 93]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [23473394701852, 91358708243541, 98214432087130, 92716958111062, 91375820676186, 28683190097180, 97955778010197]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 5
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdadd1014beca9581800d019e49db359a368efc50
  | 6, 0 => 0xfe90c564f614cee4ecc79d57b6d73b30b695d15383d52acc77d83d70755dd770321c2a842e5a38222c88a3222045feb6
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccffff00000000000000000000ff00ff0000000000ff00ff00f0f0000000000000f0f00000cccc000000000000cccc0000aaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | 0, 1 => 0xffffffff00ff00ff0000000000ff00ffcccccccc0000000000000000eeeeeeee00000000eeeeeeee0f0f0f0f000000000f0f0f0fffff000000000000ffff0000eeeeeeee0000000000000000ff00000000000000ff000000
  | 0, 2 => 0x333333330000000033333333ffaaffaa00000000ffaaffaa0000ffff000000000000ffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xa21cc9520cc12aa066081507304aa4188205
  | 6, 0, 0 => 0x510e190195121cc0651066081887306006510e60959ea21cc16520e6081947305c06510e1035944388206510ec301944305606
  | 7, 0, 0 => 0x144398206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0f381ffc07b3de78cfff0000003c03f1f80f0e00001fc007801e780c19aae59abffffe0000
  | 0, 1 => 0x7fffc3fc0e07f001ecf0000307fbff7eef1f0c7e003ffc01fff0c1fef80003c0001f800
  | 0, 2 => 0x3f84c21873f19feff9bc003fe000f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaebf3afffd57b3de78cfffffd1503e53f1fabfaebf3afffd57b3de78cc39aae59abfffff4540
  | 0, 1 => 0x2eafc1ac0e054055ecf514035ffbff7ee5140c50003fffffffffd7fefd1503e53f1fabf
  | 0, 2 => 0x2a84c21873fbdfeffbfc000000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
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
  | 5 => 1
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x296311db
  | 6, 0 => 0xf9cd726adc0183aa981c673a37a98d6508bdcc87
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 17 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 28), (13, 29), (20, 28), (21, 29), (21, 85), (24, 28), (24, 56), (25, 29), (25, 57), (32, 96), (33, 97), (36, 100), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 56), (48, 112), (49, 57), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (64, 96), (65, 97), (68, 100), (69, 85), (69, 101), (72, 104), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 112), (81, 85), (81, 113), (84, 85), (84, 92), (84, 116), (88, 92), (88, 120), (89, 93), (89, 121)]
def r1sG : List Nat := [12, 13, 20, 21, 21, 24, 24, 25, 25, 32, 33, 36, 37, 40, 40, 41, 41, 44, 44, 45, 45, 48, 48, 49, 49, 52, 52, 53, 53, 64, 65, 68, 69, 69, 72, 73, 76, 76, 77, 77, 80, 81, 81, 84, 84, 84, 88, 88, 89, 89]
def r2sG : List Nat := [28, 29, 28, 29, 85, 28, 56, 29, 57, 96, 97, 100, 101, 56, 104, 57, 105, 60, 108, 61, 109, 56, 112, 57, 113, 60, 116, 61, 117, 96, 97, 100, 85, 101, 104, 105, 92, 108, 93, 109, 112, 85, 113, 85, 92, 116, 92, 120, 93, 121]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [98051102105656, 98085579284536, 84890785439829]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ffff803ff001fe001fcf03f0007f878c38f39e1e181fc1b2d6666566bffffe0000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa96bbfffffd03ff511feaa1fff43f02aff87bd7af39e1e18bfc3b2d6666566bfffff5555e10
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(12, 28), (14, 30), (20, 28), (22, 30), (22, 86), (24, 28), (24, 56), (26, 30), (26, 58), (26, 90), (32, 96), (34, 98), (36, 100), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (64, 96), (66, 98), (68, 100), (70, 86), (70, 102), (72, 104), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [12, 14, 20, 22, 22, 24, 24, 26, 26, 26, 32, 34, 36, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 48, 50, 50, 52, 52, 54, 54, 64, 66, 68, 70, 70, 72, 74, 74, 76, 76, 78, 78, 80, 82, 82, 82, 84, 84, 84, 88, 88, 88]
def r2sG : List Nat := [28, 30, 28, 30, 86, 28, 56, 30, 58, 90, 96, 98, 100, 102, 56, 104, 58, 106, 60, 108, 62, 110, 56, 112, 58, 114, 60, 116, 62, 118, 96, 98, 100, 86, 102, 104, 90, 106, 92, 108, 94, 110, 112, 86, 90, 114, 86, 92, 116, 90, 92, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [28820612208156, 85959917582432, 92712646351958, 97110625492058, 28786181300280, 85994608812118, 44358864353888]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 3 => 3
  | 4 => 8
  | 5 => 37
  | 6 => 117
  | 7 => 38
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x732f51cf4e6b1049081f3f75
  | 4, 0 => 0xc0065ade98580cea6b0ca9496472b23555cf76923fae70af24c0d8751b33fbb0
  | 5, 0 => 0xf520bc9ef4ed73b0e8d99a97e2b0428ae242ee45db784c42c3ac09e0b8fd33bbb3084a2ba2d820ca8f4e7cec8b8075338b72d563899b6d5088f019a875a116a4741175aa72710f926ede34e369b40fc9680b04bf65ec214062f994895c5009af5239686351965d234712d6f84527048f446d4340405cb6cb3ff120033db8c5e63799f9d634eaa3c50c775c160a3ef76208a71ec3
  | 6, 0 => 0x7cb635c97cb03c9e7a337a0e78a8109f74fd958272d87951721a0e6b71ceef966be170976554d61063b46ff862e1810160b214fe5de9309559c88df7576f6dfb572f81a6556cd20e5204903b4f3ab7d24b8d86624b190a204900c2cb47d0e34d4683e52e4541cdfd437cc8c9427ffe9d3ff120033a9f44d437c11af0365b989035b0a3a63391c02731a0173131349e7b3134806930d29d682f2285752d59dd0c2cc3c1982c8154962c0bc92f29f9e92f28dd5a3c2863fb7d262e042b233de51b20b6c2f51ef64d291e7f40b41c041e2e17bcb8091756431315f839c6149880960e0255b20b71c0cb0b71a2b90794ed70055a1b15052925b20474f488029042ac
  | 6, 1 => 0xfdfd1678fb8257c8fb022fcef8bc6304f8b87f5ff14685faef1d8f74eed5a2e6edf4cfaeec173d00e6641d04e630d416e20582fbe0379701d935c62ed7e49649d6936ff5d53f521ed3864eabd37497c9d2f2f7e6d13923f7cd2ce790ccbbaca8c07f4ae2b9965a73b4ef6a46b07a5041affe837baefcf9f6adb1ba19ad722658abe7c392a91deb29a7c69533a757f69ba419e321a2731a4e97485f959482782b941b81309406effe9151a8c790e8d0e18eac80a888bc72398894dcf88870eb7688224fa486a2d2a28091dd527ebd19ab7cc3d599
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66d37497c9ce5d6c26c9dcc0d1c4b9451abe7047f6ade52d54a6db6515a2731a4e9f0900429eb586be9ea5623e989b57019629d1cc8ed5037677c76deb74fd9582743552236b3ea21163fab46e635d6ed160b05f56606222844900c2cb45cf79b544996c48407e18383b20f4e134e3af23313480692faee1db2cdfff61183a16db17d70c3014e06d24112cbf77
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a00000a0a00000a0a00000a0a0000155555555414000015555555541400002aaaaaaaa2222222000000000000000055555555505050505555555550505050aa000000aa000000aa000000aa00000155540001414000015554000141400002a802a802a802a802a802a802a802a8055555555444400000000000000000000
  | 0, 1 => 0x22222222aaaaaaaaaaaaaaab55540001111000015554000111100002aaaaaaaa22222222aaaaaaaa222222250505050505050505050505050505050aaaa0000aaaa0000aaaa0000aaaa000155555555111000015555555511100002aaaaaaaaaaaaaaa800000000000000055555555000000005555555500000000
  | 0, 2 => 0xaaaa0000aaaa0000aaaa0000aaaa015555540155555401555554015555562220000222200002222000022220000050505050505050505050505050505058888888888880000888888888888000111111111111111100000000000000002222222222222222222222222222222200000000555555550000000055555555
  | 0, 3 => 0xaaaaaaaaaaaa000000000000000000011110000111100000000000000000000282828282828000028282828282800000000000000000000555555555555555500aa00aa00aa00aa00aa00aa00aa00ab55100001551000015510000155100002200220022002200220022002200220011111111111111111111111111111111
  | 0, 4 => 0x88888888888888888888000088880001540155555401555554015555540155568282aaaa8282aaaa8282aaaa8282aaa800000000505050500000000050505052222aaaa2222aaaa2222aaaa2222aaab54011001540110015401100154011002222220022222200222222002222220050505000505050005050500050505000
  | 0, 5 => 0x8888888888888888aaaaaaaaaaaaaaab555555551111111155555554000000000000000088888888000000008888888c4404440444044404440444044404440aaa00000aaa00000aaa00000aaa0000155555555555555555554000155540002aaa80002aaa8000000000000000000044445555444455554444555544445555
  | 0, 6 => 0xaaaa8888aaaa8888aaaa8888aaaa888955115511551155115511551155115510888888888888888aaaaaaaaaaaaaaaa91111111111111110000000000000000aaaaaaaaaaaaaaaaaa00aa00aa00aa0154015401540154000000000000000002aaaaaaa88888888aaaaaaaa88888888c4444040444440404444404044444040
  | 0, 7 => 0xaa00aa00aa000000aa00aa00aa000000141400001414000014140000141400022222222222222222020202020202020111100001111000011110000111100008888888888888888880088008800880111111111111111111111111000000002aaaaa802aaaaa802aaaaa802aaaaa8055005000550050005500500055005000
  | 0, 8 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a955555555555555555555555400000002aaaaaaaaaaaaaaaa82828282828282855005500550055005500000055000000aaaaaaaaaaaa0000aaaaaaaaaaaa000155555555555555551111111111111112aaa80002aaa80002a8000002a80000000550000005500000055000000550000
  | 0, 9 => 0x155555555540154015555555554015402aa82aa82aa82aa82aa82aa82aa82aa855555050555550505555505055555050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x60614c203006080803
  | 4, 0, 0 => 0xc3808940c341894082818940c2c0854100c6004082c080414080894100c3854
  | 5, 0, 0 => 0x100c39812a2008c2e15420a16044a86100c88951030a9612a205811801440202544a881c0c60951a2018712a2018c2a25440b02502a8806309895100c38924a205810e15418722404a8f102c08c5
  | 5, 0, 1 => 0x382018722a201872a25440722584a88068088950630a9012a2018c227d44031824f284100ca8950c3458112a20103222544033a444a9c100c6155142018c12a2058c3615441a18644a881c043895
  | 5, 0, 2 => 0x806311895100ca9412a205831815442218544a8806310895
  | 6, 0, 0 => 0x10a808c22a582081604c096102c08c5025840b02313896102d10c2225840b1854d896102c08c2215840b4c3088961a20583182584014a44b89610046152e258e081604618616046101249840b02452096102c08c1215840b06304926
  | 6, 0, 1 => 0x102c7011825840b0630c0961a205810e25840b02948896102c08c2a25970816046096382058c226d840b0231689616048942025841a02308896102c08c5825840b0644a096102c08c2625842b02308896102c08712498e0802308976
  | 6, 0, 2 => 0x102c0873025840b6c30c8960230897202584031844b8966a205811825840b02304b4638205811845840b66308b26082059136259888160460960c205812225840b02318096002018c2a2542080244b8965e205811825858118608096
  | 6, 0, 3 => 0x8205812a258401185c4926102c1012225840b0231d096102c18c222584010e44b89610e418c222584010630a8965e7040b02318e08160461561420581182586881604a096102dc0c2225858c226c809610dc08c2a25840b02504926
  | 6, 0, 4 => 0x102c08c1249840b0231e896381040b02458581185480961a2058c3625840b0630a896102c08c7825840b0231d89600205811815440b186c4926102c098282586880230b896102c6112c25840b023089f6102c3913625840b023049e6
  | 6, 0, 5 => 0x102c611802584031844a89638205810e458208160c8896102c6183625840b021ca896102df8c2225840b2250d8961a20581181584011860b896100c61112a58e0b0230890638205831845840b0245f0960020187222544012250b896
  | 6, 0, 6 => 0x102e20c222584011844b89610986112e25820816044926862018c2225840b02311896102c09528258e0d102c08c6102c08c84498401061c8896160c61120258e0816046126103089b2e25840b02310896102c08c3025840182308896
  | 6, 0, 7 => 0xe081604894616043912025840b1844d89610046282e25840b061c8896
  | 7, 0, 0 => 0x10e458118444b8816046113025c004102c09112c00e0816046116112058118444b88160638c2225c40b023089712e3440b023088978c2058118444b80102c08c2a25840b023088924e205811844d897102db0118444b88160628c2225c008160461112c205811844c897
  | 7, 0, 1 => 0x382058118444b8816046112a25c00d102c08c12c205810630889700205811824930816cc08c2225c40b023088952f2840b0230889700205810e444b04102c08c2225c437160461112e0058118448096002058318444b08172408c2225c40b023088964e2150b02308897
  | 7, 0, 2 => 0x8163089b12c004011844b896862058118444b80102c08c3025840b023211112e0040b0244a096
  | 8, 0, 0 => 0x40b02308896
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c0003c00001c1c0003ffffc1c03b36800000001c3c73ffffc1fe0000000003e01c0003fc0001ce03f8003fc3e30380000000000
  | 0, 1 => 0xfc4c97fffffff038003fc0039803b36bfffff9a1c3c73c3c301fffc003fc003fc038003fffff98fffffc0000000000003ffffc00
  | 0, 2 => 0x3ffc03ffc031fffffffffc1f0380033000398e3c38c3c3cfe00380033332b9803b368000000003b36b3332b9afffffc00003ff
  | 0, 3 => 0xffc000000000003800000000001c0003c3c301c000003fffffff1fc07ffc03c1ce3800330003f80033000330382fc4c94cccd465
  | 0, 4 => 0x3b36b3000398e03ffc03fffe31c3fffc3ffc1fe3c38c00003e0fc7ffccfffc67e0330003303e203b303333039a1c3c03c3c001f
  | 0, 5 => 0x3b36bfffffff03b36bffffc00fc4c940000065003363033239afc0003c0003fcfffffffc003fcffc000000000003bfff33fff9b
  | 0, 6 => 0xfff36bff32bfee3bfeb33febfbfc4c97ffffffffc4c940000000fffffc03fc3e3e03f800000000fc4c97ffffc6503b063330239a
  | 0, 7 => 0xe0000003fc3e0e3c0003c003e003b36b030201afc4000cc0006403b368033038203b36b3332800ffff83fffc3ffe03c0003c03e3
  | 0, 8 => 0x1fbf7bf3f3b9fffffffffffc00ffffffc3c301fe03f8000003e0ffc003ffffffcffffff3332b9affc00000003e01fc003fc0001c
  | 0, 9 => 0xe03f83fffffe3fc3ff3c3ff3fffffc73ffc33ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5c9423c1400bfdefeffffffdffb7fbfeaaabe10defeffffffdffe9150155543efded423fd541ffe93f8157fc3efb7fbfeaaabe10
  | 0, 1 => 0x48040155541efb7d123fd543dab7fbfffffffda5cbc73c3c30bfffd523fd543ffb7fbfffffffdafffffeaaabe10926adfffffd40
  | 0, 2 => 0x2adc02abc0016eafeaaabc10279123311039aa3438c3c3cf4027b36b3332b9a27b36a2222a1027b36b3332b9a6d952000002bf
  | 0, 3 => 0xfffffeaaabe1027912220002105cbc73c3c30bf00000155541ef16c07ea803c10ef952375543ff213301133038ad84c94cccd465
  | 0, 4 => 0x27b36b3332b9ae93fdd57fffef5cbeffc3ebcbf2101000000200d86edcceefc65e9370157743ef27b323333039a5cbc23c3c00bf
  | 0, 5 => 0x27b36b7776bffb7fbfffffff50480400000002525b363133239afd9523d5543fffffffffffffffffd522a80021027bbff33bbf9a
  | 0, 6 => 0xfff76bff76bffefbfeb77febffd84c95dddd5efd84c948889400fffffffffffffe93f8002a8200da6edfffffd6527b163331239a
  | 0, 7 => 0xe93f8157fc3efa341003c1434027b36b2322a9ad84400cc4406527b36b3332b9a27b36b3332b10ffffa3fffc3ffe93d0157d43ef
  | 0, 8 => 0x7fbf7bf3f3bbffffffffffff50ffffffebebebfe93f8157fc3effffffffffffffffffffbbbbf9affd523fd543ff16c022a800010
  | 0, 9 => 0xfb7fdffffffeffdbff3d7ff3fffffd73ffd73ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 75 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 75 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 75 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 75 then wireAt i else 0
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
  | 5 => 9
  | 6 => 33
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfd03cc84eba37300d43e2799d3661617ba25fecaa757f69b930c761788bc72390a5dbef5
  | 6, 0 => 0xfba11f5bf966e2b4e399ed5fdd1fa5e3cf097fc5cbfa0de6c9dcc0d1c349234bc18a6513c0e5ddb8b8444e32b6213bcdae5a0ed7ade52d54a84bd3efa44baa91989b57018d5c9d228329b9df7829dace77c76deb74da41bc66e4770a6062228451a432013f58c65f3238b51c24ddc6891f376cbd154a00fa14e06d2410cc2e1b0114de3f
  | 7, 0 => 0xffa47019ce630649caad8994afb03a38a95904f991edaff88a8e20287d9312505f4485972ebb9d3527880699
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x101011010110101841001010184100841001010184100
  | 6, 0 => 0x100000841000000000000000000000110101000010000000001000010000100001000000000000000000000000000001000010000000001000000000100000000010000000001000000000100001
  | 6, 1 => 0x0
  | 7, 0 => 0x10000100001000010000000000000000000100000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_94 roots_94 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 37 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 37 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 117 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 117 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 38 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 38 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(12, 28), (13, 29), (14, 30), (15, 31), (20, 28), (21, 29), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 28), (24, 56), (25, 29), (25, 57), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 102), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (64, 96), (65, 97), (66, 98), (67, 99), (68, 100), (69, 85), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (72, 104), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 112), (81, 85), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 85), (84, 86), (84, 92), (84, 116), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121)]
def r1sG : List Nat := [12, 13, 14, 15, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 26, 27, 27, 27, 32, 33, 34, 35, 36, 37, 38, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 64, 65, 66, 67, 68, 69, 69, 70, 70, 71, 71, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 84, 88, 88, 88, 89, 89, 89]
def r2sG : List Nat := [28, 29, 30, 31, 28, 29, 85, 30, 86, 31, 87, 28, 56, 29, 57, 30, 58, 90, 31, 59, 91, 96, 97, 98, 99, 100, 101, 102, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 112, 57, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 96, 97, 98, 99, 100, 85, 101, 86, 102, 87, 103, 104, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 112, 85, 113, 86, 90, 114, 87, 91, 115, 85, 86, 92, 116, 90, 92, 120, 91, 93, 121]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [29924435580188, 87063740954720, 92716958096470, 87098432250197, 29924448297016, 98214432087130, 92716958111062, 98093216963669, 91375820676186, 29890008737848, 83752321235808, 30026908590170, 92476339279132, 28820629050652, 47396296596536, 98085566567964, 98058857232488, 29924435583032, 87063741020256, 96981759972636, 91376844086362]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 10
  | 5 => 83
  | 6 => 568
  | 7 => 2057
  | 8 => 857
  | 9 => 45
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbe35e617b72492ab78ffd2d76ed56c21601e3d0d58ee28f352f592ad152501f509d7f1c50653a949
  | 5, 0 => 0xbdb1b43cbc9d7ea8b77c1b83b6150affaf47d79baefa8528ae0e641aa9491fb3a4be157ca3b28db39357edaf88cedbc387c30c5385eff0eb81f29bbe8032bae37f4ce1047d925295796558be7838aa4877cdb466708e0fc56df747cd6ae036666450fcb661559f706009bfdc5dc54e855c0e8e0c58927a3a552ff16452d5d3414e483a74489f5347467f7b65455c1fe9416e5fac3e142a8538829f5a3455a5832cfa2dd82c89a22c2b9b695e2ad62ad72ac2274229d500cd28219201272af464270d6ebd2126e2fa1e96cdd71bd788201a21013e19ca7bbb1856ac82163a7fb5126a32f010e395e60dc620060d122e320cf856de080c4ced0552145a02f19a5c
  | 5, 1 => 0xfb5898a5ee0a4689ecac5455ec2868b3ebad49dfea1ddc68e4f7cb36e2883670e082a8c1dff30b08dc79de17d80a81f7d71b3182ccd2bf8ec94c9208c8bc640dc8507e15c61f7967c0566d7a
  | 6, 0 => 0x1a06bcc719b30c6519aa6e4d196429e2194644c4192c96da18885c94182ff273180a07a117d72e3717c812b61798ac28177d525a172cc63016cbddbb167f8a511641fefc1478d0e61476ceed14761274129a2171125e738510e6851f0f9181cd0f32b5950f2ab7210e80d39c0e6cbb740e5294d80e387ba30dffe04f0daa05f30cd897720c30fb7e0c04c1040b6be2ea0b3d17500b2d35510ad19bb1099d46b0094476090937657f08842f72082f575506bf438a06589d080658639e05be174f04ff16db04f1531a04aa236104a61d850441d1c0042487e00406617203eb20ac03d2b80b0370393602af00bf0254368f020a774900b9ef3700ab9fdb00823f96
  | 6, 1 => 0x3a6b58ee3a602f7f38ff251338fa2483385faf293840bbbc37ed0a3137760a9c3701c3713699e03435a29d8b34e0d3183484efd7336e7ac0332e1c7032fdac7b3268e9ca32554d2231d0789730f0c62130a2fbab302bd0f72f0e42ba2ecf53232ebbce772e52a9282e344c082df728ae2dcfa2bb2cdf41102bdd051c2b41f71a2b22720429fb686929a89e5d2972f8c42956ce882917edf728dc724e2853f14027fa0bfe2706883e26e6ca1225f7799d25970248254d054e2432568e21fc1fd921bfe88921ad1d0020c68e732095f6771f62e1ca1e53c0e71df326e81baff0c91baf07a91b8895391b77dd1e1b5863a11aad42d81a9ad2151a90d5fc1a3c22a3
  | 6, 2 => 0x591270ca5881c2f8579051b056e712f656e5727d5689f06056654e8f56500f765521e0c154d7bdf454bc23b5546cde84542e5c7553833e10531b6d5d52fa30af529e7f4c51cde27751967a6651689f8d512bf4a15016a4144fc08e324f9d9c274f7313a14eb2152b4e133ed94cf8cddd4ce7c78c4cc88b5f4c3d25df4b6013fd4a95909c4a722e714a36504b49b97dc2482c0a1547762f414766e5744743ff06469366564572519d446f8bb9446a63e04468efc843fb3d23436b5046431af2724305c2944268dc254149f1783e7c43e13dedfaa33d6c03733d2ad4bf3ce68ea43c33f8603ba304733b7b9ec83b690aea3b5c9d623ac814093a8991fa3a7a4993
  | 6, 3 => 0x7585b80075518fd87416b20b73a879cd739bd0b7737da02972c6593572bea3ba71d7640d719ebb4f7126395e71013b767017cf306f54b3406f1daafc6f0268e76ef2c47c6d7315f26d6d0d9f6d4b4c176d44ceb86ce433bb6c5ee05e6bbe70c56ac2994c6a8a9dcc69d84019690205e368fd4959678764be6759d59a6726051765872bce6559c1f7650bf78164fd97ac640fa34563ca26cc632a24f561b80edd601bba915fdbfdd25fcdf01b5fc202345fbfde015fa77c955efedfc45e5b84b95db551e45d6f3ba95cacd2435c799b9d5c646bbf5c5929d45c1c41855bff24855b4f39a65ad7167b5a9784d55a8e0c685a2e745759e5f9d659a3cff5596e3571
  | 6, 4 => 0x903c31e98fee67738f65ad3c8ec7f8698de7b0638cf978fa8b8913788b4c57578b3a1f988afd911c8ae3716c8a9f9c2b8a7e81888a3b499b89142f9c890e09fe88cf98a98862de58883e616c882dbbd887fb71e287d42f4c87b359da8732e83887171e7a870dc88b86573c92860bbdd585f2e32f852a1e7a851300d78410627b83b2dc1082e3e51682bf283e826426708234cf3d814c6a8b80fea015808a3503802c4cb780222347801222e57efe8c727ed2be1d7d70b6087ce52d2e7c1d93cf7bd675f37af845837a75647d7a008d9d79c0850c79b272f2797fe9ee792f912b7906935b789afcba77d61bf577a9adeb76b2c35676434fab76073c7f75e9b6d8
  | 6, 5 => 0xb207a2b5b1c02771b153d689b04220fbb031e78bb00169feae1693e8ae044ff3adf4fb33acec96c2ace018afacd1c239aca196a0ac5b931eabdfaf9cab2cf01fab14314fa9e0fc64a98f3d71a8bade5ba76ec255a633f4e5a5b00e10a456d49aa420a099a3f63a9ba342d45aa308cac7a1b21b5ca0441ca29f04d6289edda0ae9e6590489e3a1f7d9dec5c3a9c8afaa19c2076fd9bf7d30e9bf58f149bd2ac879b9f7c389b4750fd9abcd2dd9aa9dc2c99f5cf399949b7d397ec637e97d6569897387d5796384ee295d35e0f95ce396d94867f649476ea139438680492df2afe92de9319921a2f9b920d462891d891609188b33a9150a607911df5b390edbfd4
  | 6, 6 => 0xca85c018ca39d1b5c953f450c9439cb4c93cede5c9088578c856e95ac841a0d9c7c8e437c7868c8cc770b125c75b8147c714f263c6e7206dc6a9fc81c69955f7c5d9cd30c578c6cbc3844704c20f111ec1dc8805c18e893ec179a591c179a1d2c156761ac11ed75ac108aba4c02e5174bfec9f3dbfe663bdbf949d5cbf5b3aeebf5600d8bf54d88bbf089801bea358e8bd8d5a2ebcd38fe8bb431585bac73c6abac20985b9f81189b9bc7e81b96108cfb91b2828b903f034b8ff2a8cb8eec056b8795e51b878053db7ede1d0b7b98f21b795d588b76fc41fb5db8346b5c54178b52b4860b47d1522b3cf1787b38130a8b33b56ebb32d44d1b2e9cdd0b2086b2f
  | 6, 7 => 0xe4ebb52ee4d8ef08e4cd6dd7e47fa361e4785509e451d096e445ac0ee3b03c20e35bce43e2cd317de2c79f5ee23435cae1390b56e12db895e1063331e0e979afe08d4bfce08beae8dfc0a045dea50df1ddb95492dd4a3471dd418858dcce7995dbd89dc3dba9baecdafb4095dae98d6eda5dc0bcd9e9da04d9a7cbd6d98f59ced971da40d9084facd8de8b48d7e34e68d771c69dd5fd6fe3d5dd5e82d5b3d40ad581b354d4a4528ad46c06e5d40c4fb8d31b544ed2dfd360d27cb8bed233bf37d1fc10f0d1954933d12d4ba0d053209bcf1353eecf0f02fecf073d60ceb2b9efcea03bfdcc6e9ab0cc6cf721cc017302cb191457cae65a17cadeb9b1cab14746
  | 6, 8 => 0xffbf5f67fe78fdbefe723852fe5b9d0bfe241fb6fd71814efceaac35fcdabfd6fc607739fc51c887fb7123ddfb17bd44fada82f4f8cf69ecf8cbddb5f89bb017f8729926f82de661f82567cef74b8352f5d78a13f56b979ff540c83df52de24af3646f31f35b88eff3144b97f160ca39f0b0f64af086159bef68e7b0ef48cdccef401357eea976f8eea3fda7ee40c658ec145dc9ebfe426feb44f827ea6196f7ea4c6719ea4b2698ea0ff02be9fe9ca3e9eb07f3e92b1fd2e893e5bde87020a8e839ab62e7be45c2e7152042e704dad0e6fcf209e68c665de536a1bee513cbf7
  | 7, 0 => 0x6e6a5af06d8467d06cb4f9006a874ac06a7373d06702c4b064b5216063fea1006368957062261d5060dadcc05f64e7405cd0c7905b0d54a05a05701059a1c97059368410573648d05566afd05356f3f0502542e04d6069904c8ed3704c274a204bd79a9049c212e049854cd045ad5920453a716044817e30439147c03f8ce1903d7999b03bc41f303b4ae7b03ac647f03ab2eb503747a5c02ff5ee202ed7fe902d6b59702c3a51a02c0323a02bd11b1029be8b60298add002225ac90217f6ea0209e4530205049601d9bbc601c0a2e701adefc0017c02240169a9a5015a83ea0151c79900ee7a9a00ed565700e6e35400e3454100a7770100957acb005c8f53
  | 7, 1 => 0xeb96b4c0e977a600e6fa2b50e6ee7500e68cf550e3120a60e2c2b5b0e150fb00e02eb100daa57250d8014360d683f020d3044cc0d22bdcc0ca2e5a90c965ca70c5044100c451f2e0bb16cc90ba052fb0b57091d0b4e86960b4deaeb0b4507a70b37ca880ac3c2f00a899ff40a8682730a7485a10a6cb8d80a48896a0a3bd57e0a35e04f0a15f3e70a03363809f6888909f56c9e09ecdd2d09e815d909c3526309928d3a098f4acd0967e0a0095f58b0093deaba090b87f808eebe4f08ec0ac908b4d95c089a90f10891d3ec087b508f0878ad290877c8980858b50d084fddf6081f7bf40802870e07dca6b807c502a807afb5330755a69906eb86ba06ea8bbd
  | 7, 2 => 0x15c9631715a2072c158ea45c157ca56d1557faf4154ba2b4153713f2150872d61490d0991471dec9146ac20b144b01d71443a933143cdd421431388814019ef313f3707213cca60e13a6942613870ab21381e76c13675ed81335302c1307e7a9129659da1295148f125b67c5124f981e1247350612373fbc11dd249b11af082f119e40be119c0cd811949130119315e1116af141115dfbf9115b7150114e4262113ef713113bba2e1129b4bb112796b7111164b5110a1a1b10ffcc9c10e836ae10d0e7411092fa651090d493107ee145107118591063ffc61055edac0ffd77280fd243600fc744db0fa5401f0f68de4b0f4dab8f0f00e9b30f00e8f20edb07d1
  | 7, 3 => 0x1c98c68b1c67affa1c355ec21c1edb651c135e181c072f171bd7173a1bbad30e1bb470aa1b688d7e1b5a390f1b5765041b4ae3291b2429571b1bdf051ae869901ae00c811ad32a771ace148f1a8af6b41a82b8fc1a5e9e631a4bff8219f6988819e1f3a119c2a23219a4fbc21960133a194dd8bf1948a5cc191619d019011df918e4ea4e18b17776188ddd571885cd54185e48ea185335d2184137a01806591117f731ec17f3691517efe54517e62cd317a21acf179f56e0177db4111779615f1771ffda176dceee175e0d3117219a4d16f4d72516af967416a0f5ac16672ff0165ad6cc1650fd78163d58191631152716266467162398e1161f05b615e7beba
  | 7, 4 => 0x24a81ff224a7126b249ed592245a8f772457c97324510b1c2442f90224226c1b23e7ab3f23daaaca23d7209d23b65b9023aa15062361a627235ac654234d75252346bf04233f98fe233bb589231151c22304fb0d22fa8dcb22de9fba22d2918722bed46022b6f43822776461226e5fe4222105b121b89a862192358f215c99cb212fed4421138c01209f5c86208e22142086e9f0205f05c3204a2fe520437f9c20271094201ce9d32014f6c61ff503dc1fb278471f5c86281f58caf81f0ebbb21efb0e661e6a2cb51e40eba91e26eaf61e0eed781df150721def9c091db97ebd1db1811b1d8ba0af1d5f1f341d2721e01d04ddf91cfbd5e31cbc460c1c9de197
  | 7, 5 => 0x2bdcf09b2bd80c312b895bc02b5f5dba2b57f9062b4175362b40d7532b2ee6b12b1e33142b18875c2afcaf0c2ae907422adb17f52abb391d2a79db8b2a71b0ff2a6230c02a5c92ff2a4653372a23f4e029ffda8d29c92c4f29c5d589296ceded28e7344628d519c928b5ac2028b48a2f289969d0287bff562879f2b528453d972839bed8279c0d67278056112773b8db2772f399277030e4275bfc03274e10482743af6f274327e3272ca486272a95882701554826f3c01926d21f01268e3f46265d7657263428a3260d67ab25fe02b425ec2acf25c134f6259602d1258993a225771f2b254128a7253bc92c252dcab1251ff9a0251c576524fefc2624f5ea68
  | 7, 6 => 0x3442dad03441319e33d4889233b5372333a88a1d33a0c5fd338ca3333382ae1f3315346132d37e4c32bdc41632b82aad328181fc327dfa05326a6037325fc7243245056c323e307632385ea931f630f331e4767f31ac721c3194afc031932a86318250eb315fcd223154b12130ea050630e893b330cb4cad30c187483096061d3084f21b3083579030672346300cc547300a00b02fa77c282f8046622f4f3ae72f45eb3b2f3605002ee83a8a2ee22eff2eb007202ea2529b2e5b0b2a2e5488252e42d71d2e3c7fa42e1b004c2dfeff862de1a7bd2dab3dfe2da842c72d8fa4172d2404f52cd3970b2cc91d662cc663a72c89e7172c6869772bebff812bdfc800
  | 7, 7 => 0x3b997b553b8014423b6018463b4f2ebc3b0164463af7f12a3ae77a163ad32eb03a8a57803a6cd1d93a6769953a5394253a24e7783a14e7163a12801f3a0ea20039f0b0df39d4aad939c4b5a939a4a0c93975eaa03944da05393dcc74390150a338b37c9b3878e26b386169bc382b94ce381509df380bdca037ffac03377e35a037754f5e37737a3937535db6373c43c536e7975c36b8760236b1bf2b368eab6036823e5536761c5d36633b5d3660c11a365a7f0e36269e4a3621d65036205800360feb08360ef7a235d93a2435d31eca35d1fe11356865c835541c583548f0c93535c0653504a78034ceb49e34c0a98034b1ebf2349c32e3347ab70e346fc1b1
  | 7, 8 => 0x434e2aa44320f68d431e5fe64316f3cd42a28491428bfec1423080094224c75b41fe361341f812fb41d6f37d41774a694168482f4128b8584119e2ab41108cbc40e77b5b40d2088b4084771e4080d4374073459e406732c9405a00c3405990f4404389864019330d400fc7a63fd82b493f8ec7693f7b60843f66c3a93f3f760b3f2e5e1d3f1870c53f0028873ed3e4373ea2494b3e9ab4e33e7ea2cb3e687dc93e60d2653e43a00d3e358df33e1326ac3dff59f23df1af803dc54e1d3dbcd7213d6d90453d6696e63d45f12b3d3953f53d306db33d2edc593cf23fa03cd70c963cbe34743cabcc2d3c763adf3c5936f63c2cc8ec3c1f8a2c3c1464d73bc6ce88
  | 7, 9 => 0x4be9b81f4be803844b5bdbda4b1f58a54b1ddb444ad8304c4ab6d73b4aa335514aa28d594a7a9e7b4a77870c4a50ca294a45160a4a3ef61a49f12ba4498c6bec496e2537496b86dd49680422490b198948e36a4a4891a869488fdcb748471d16483e998a47fa249147ea749447e3a134478ac8f94767001747608f3a47575b0e472ee203472c79c2472b46ac46b64bf346ab16ab467018b6466de1674640145346250cd2461875a546168c2a4611317c45cf858c4598f8e74581bb16455f45b64536b55c45117b404509d93344c5664a44b6707344a53e48443990f3443311184428e18d4417dafc44052520440471d343ed5e4243bbf7bb43b0f56d436df6ca
  | 7, 10 => 0x544e40f65420b5665410e65d5402e19b53f2f23453e2c52953b74a9a533f520a53387eaa5336fdd75300cffb52f646eb52ef5b57523ac7af522f72ed51ea0e2251d91ac9519b33e6518db77e50c3c1f55091884c507963dd505c8c7950577f3950460de850447e7d502950cc5025c54b50145d9c4fd0fd9e4fc6afea4f9b58fd4f85a9594f594f494f475a144f3b85ba4f0b84d34eff78564ec637de4eb5fc344e50438c4e40d96c4e1e257b4e04f6154decb0a84deb8f024db234114d9b1f0e4d7ce0cc4d4ed7674d11f1314ce1574a4cb0d6d94cafc42b4ca055284c87408b4c68bc324c5cf5284c574a4d4c44d5cc4c37c6724c1cf3cc4c0ef5b44bec6c98
  | 7, 11 => 0x5d9bce225d8126cb5d557ca95d2df83f5d2ad4825d2a089a5d0b8ef85c6f7e7f5c6f06355c5971995beaa7ec5be1c1aa5bd7019d5bc1c96e5bb4df8d5bb272975b7021465b3fd6e45b128f205b0364165a697d1c5a5679105a4cc1585a0c94ab59cac03a59b0721d59a3f027598fc8a559418e1e593190ac58bb8305585f81d5582e95fb57ef206b57e9e98357df5c5557c60876577b60b05760a783572a3662571f670656d92d1d56d2f67356b3e7e0569d4a9c56996fef56522feb5644c5d0563011c7560b190655f8534555e5f96d55ac02c155a24069556ef3b35540c7ae5517ad0b54ff352254c5c3a154b18e3254907275547bea585462dc165452cfc0
  | 7, 12 => 0x66e9167166e2dce066dc098066d4866a66a45ad16635365d6615e64865f834e665a37ef76546d6d464fab74e64e4a61b64c6542264c5137064bba932649f9cbd6482279c647780eb64131d2e6403b65763e896a263e3c095630a18df62fb621c62e8ab4962e8142262b8b0a962af0fa962551a036236c44d621f44dd61f330ba61dfb50661b207b2617c7006616d90ec61534d436119dcfd6115383f60fa863460d4b51860ae44c560ac542c607aee0f606b45c56036b9166026668c5ff672b95f57bf115f4173ee5f0410315ef5e3255ec709475ea905645ea710565e7a70745e5e39bd5e4d2a625e248cf35e240f755e21f32a5dfc7ba45df8fecc5da93c4e
  | 7, 13 => 0x6fb1d58c6f61bd9c6f4f15526f2e0c916f0d31046ed11ed66ec677196ea37a076e9fc14b6e93a4626e6c0d696e3b7b5f6d83f4d96d4f5a716d42913b6d3009026d03b5426cf638bd6cec92016ce518f46ce4a5b76c5f0b096c3955c36c1996f76c11d7556bf1dd566bd1049d6bc2002f6b828e3b6b7f01cc6b4ae2e26b1610486b141f176b12ba756b0f819f6b0090816ab70fe66a7750716a5d6d8d6a5568536a43689a6a37df896a34abbc6a11400c6a0a68cd69d17f0b697306c7693ba1c86931d8966929db1068fe19c468f20d4768da98a768c8a28a681dfcc56819581967f8662167f50e0767e2435a67ae4f0f67626fc1673f4c28670364cb66e94840
  | 7, 14 => 0x776d562d77475998772f65a2772cb58677210dc97713c9a176f60c5376f2570576d6541976b425d47678ce5c76547652764a4c7b75ad6749759b2ee67536d6c274ca009b74b5028c7480cfe8747e9d50744c28c0743ee0ce7430d2da741e300773f21ba5736600f4735aef7773405c5673364a8e7318b3507316891972fb49e772f1848772e9199272e6cfca72cc7d5d72bd88f772b15712727c228271f0a601719ebb4f718b41dd715f0c547154dd3a713c407e7124b1a1710571fe70fb7b2b70f9077f70ec57cc70dab2b370bbaed670b14818709c30a4708c04e0706e7105706533d1705a60a2705255ab703e3a6a703d20ac702138a76ff9f4c36fcc5e61
  | 7, 15 => 0x7e44617c7e3f99827e0913087dd0fff87d870b357d71db577d58310d7d4a1ef37d475ee27d2cd0197d13eaf27cff4c067cfb203e7cf9946c7cd4847c7ca1a49a7c98be587c5a822b7c4de4f57c06d0a07bf2df207be6b32d7bdf4c367bc7bc8f7bb9b36b7b9c8d817b7c69c27b7c66037b55ad3e7b4e07a07b1bcfc37b0c71ee7ad042277ac958e87ab94d377a8277b17a43d3547a3115a579fba61679f31e1879f1ec8a79decae479ae6361799058d5796ca7a0792340e37911f3f07900302378dd57c778d7b08478bfb35978adaf3c78a92ffc78a61d1978a437e778a16cad788830f17884e678787729be781586c277f2e21577e1331077be71ec77b05fd2
  | 7, 16 => 0x8576284f8550838c8543150a852758b684f4cfc884e4168c84d3cffb84c913ff84b16c7584964c16845f39ac845e76be842f35f4841b1ca484046abc83fe0d7283bb23a983b4117e83b3d10983af0ef98395fa12836a643883337b9383134f6283053d4882ee477482e6b64882cf094782c4879382afd579828287ca82649a208259ad8b8255a15a8215a08081c1eef581ab1ba0818950bd815e45788159c9f08156aae9813bbc6e81141d2980e9e49e80e6c36080dbab6280acc0b2809c1a28806ee8a58021e164801ede117fd1139b7fbbfeb07f9565377f7b8afc7f570ff07f4a576b7f42175f7f01dd537ec7e80d7eaf71887ea358697e79f28a7e70ae52
  | 7, 17 => 0x8e6ecb168e5016ba8e3dd48c8e3540ef8e2367cb8e112fb38d4523778d33e3ab8d32f1478d321c798ce6217b8ce575f98cd964bb8cc4bbda8cafb00e8c6b15698c1463c38c0fcc978c09a78d8bffee198b7186288b4ec28a8b41456d8b2d17828b10407b8accada38a9f34e18a8258948a516a6b8a4cadd08a36db318a2888ea8a07e9eb89fbe1cc89e8d544898c180c88dc4f8288b31da288b0944588aa60cf8882b637884a8393884a06e7883da61f883a1e28880cee8687ef607b87e2d2c087bd0df287bc1b07875cc5a7875bae168754db4c873df436872c744a8715f0ed86a4b7d68698f625865fa3068654e1e885fcbcd385d9911b85d7c707858bc6a5
  | 7, 18 => 0x96b6da389672941d962e593b9621f4229620472195ffada995e0fb97957ed42b95738f3a956579cb953d68bf9537cc969515b30c94ec519f94cd206b94a91853948bb7a094750ca294640375946084ed940b350f93da54a193d14b0e93ce17f793bac9fa93aa900793921dff93749e71935191fe934592199329b46892f47ab592e4d3a592cbdb9a92a543ce929e47d1926ace639267466c926503fb9248a434924798619221ab1091eef7d391c014fc91945fd991748ace916844c69162ab0991469563913362cd912ca47d9113a2ba90f1b5b190779954905f13ac8ff611ae8fc62ac88f5a87fa8f4736618f1981a38f0d1f5a8eea1bbb8ebddac68e7adc4b
  | 7, 19 => 0x9e18a1319e176ecb9e0b91d79e0341399df4f5419dede79d9dbd96649dba3eba9d80c7c49d6c74449d5e92749d56dcac9d3828639cdb8c079ccf51649cc20a7c9cbdc6f39ca0039b9c2a058a9c1426b59c115c8e9c00885b9be596069be130f59bd8e9f99b92527f9b7673659b6c60a19b680f909b3c58519b196dfa9b0ebf049b08f7629aff38ec9abc16a09aa9dc2c9a9c48d39a9905989a94ac4e9a90102d9a8eaf199a757b5a9a588ae19a383f6a99c3a88c99a96ef6999572f6994f053598ef21e698e38b8d98a7d2229894b09198935c5e9886f9ef987ee210984822e49841accc97e462b797a19848979d3146970def0e96ffd3bf96ec295d96e4dc7b
  | 7, 20 => 0xa5894e32a56f79faa5577d20a51066fda5037e37a4d55030a4d02f53a46ae2b5a44f2b4aa443ff5ca401d783a40160d4a3f43a8ba3ea7841a3e62296a3d9a470a3d3bf86a3b10deea378b4b9a377d1c8a32828f2a2af6169a2836283a278eba3a2754b28a272e4d9a26cdf26a26ac3ada23c6f93a232fd31a1d567b1a1c4a359a1c109f3a1996e1ba16f16eaa16d31e5a1519496a14e09a6a1237ddaa117e473a0fb21b0a0c6f477a0c698b2a0ba5741a08d7b9ca03607f4a02cd5eda010f3e09ffc2c029ff826e09ff356169f7e5b969f73db939f7181e09f56dc099f473ef19ee33ce79ed39f909ed032089e9a6f8f9e88e1079e8267929e5494c79e4535ad
  | 7, 21 => 0xac8c4250ac5bd2c7ac4160c3ac2d1129ac2a84c5ac132a3daba21d90aba17a17ab983b43ab915a7fab739c09ab53afa1ab4cffe7ab443c5aab40f1f2ab395542ab392a54aafffa6caad6495faa908ed3aa858678aa5056b2aa1d5a1caa06d6bfa9cf8fa6a9be5ca7a9b9bcbfa9b3cc2fa999d69aa994c2c5a975b853a96babe1a95088d8a92d13a9a92cf8e1a902be62a8c8c70fa8bade5ba8b36feaa8a6c1d8a8472532a833fadca830697da82e5aaba8069e47a7beda6da7a34756a7803ad8a7504c7ea736751fa71f7285a7169fb4a6c50856a6b750cba6b712faa699e0a7a69833a6a681b707a6572dcea62644baa6122c92a60106a0a5f12649a5df2d46
  | 7, 22 => 0xb3dd09e5b374fb76b32718a8b2e6f780b2bc8906b29ae7e9b2706275b230aa92b219a7b7b2115aa0b20a6775b2050e1db203ce36b1ea7882b1e2dbb3b1dc7a61b1d6f7a8b1c24a7fb1a6cc0fb12eba5eb11c225ab0e1f19db0b93c27b09778cab09456f8b08b6749b02dcae4b007a49cafddf874afbdde2cafbc9d27afbaf1aeafb28417afa095e0af6debc9af52cb6aaf4220a6af39fd97af30a67baee092f6aed3ceb9aecd5a69aec80526ae322b3fadf88a58ade460c9adc1bc9cadbefb81adbe34a5adae3ad3adadf519ad789949ad673362ad5e4d20ad49e388ad3a037dad23050bad166f31acf33ba9acef2883ace65a85acc4bd5cacabc3d2ac9d4b7e
  | 7, 23 => 0xbc315068bbd7c7acbbc3745abb83c426bb3418a8bad5d148bace1b3bbaae640cba7fb0abba567d41ba307dcfba2541ddba2102eeb9b17a84b9af67a0b94cd0e8b93ea27ab9375b9fb9113bbdb8f1c043b8adcae5b874fc83b84bc6d0b846c6edb8327a40b82e4e91b7e78a32b7e0841bb7dea3f0b7c2403cb7a1f54db78e6097b7774a5cb75f0935b754e947b72c1aa2b7071ed1b6c626e1b6a0808bb61c7679b6065c84b5e996d6b5e07078b5d52153b5cf45d4b5c9bb84b5b8f130b5a4d64fb595369fb5663557b55bb435b5582c3eb54488cab5371cfab51290e2b50de9bfb50cda0bb50a61c8b4b86120b48743cdb4098ec8b3ec02b1b3e83fc9b3dfc361
  | 7, 24 => 0xc4427a68c43be9b6c4198dc8c4163a5fc4104d41c3eaac78c3b5201bc3aba13ac3a9469ec38757b6c3246cf4c31dbbbfc2f55353c2cff149c2c02331c2a73ab7c285137dc27ba007c26b814cc22dd38ec22a08b0c1f5c619c1ef4465c1d8c557c1ae1c07c1a7f180c17e92afc17df125c17153efc16f202fc16dc736c13f4979c0684832c05b6139c047c27ebff9f808bff34b80bff03c62bfdc2143bfcc71d9bf83f7c1bf6b2baebf3df1fabf198673bf16cc31bf1368babf0d2c90bef4174bbeeeeb2fbec49acdbea16afebe6838b1be0edd4dbdd57c3cbdcc3961bdaac63cbd7d5e91bd4bc386bd3de92cbccb9742bca882cfbc6486b8bc56fac0bc53f60a
  | 7, 25 => 0xcc478247cbedf5bbcbaf31f0cb9fec7acb84b91dcb761153cb64243acb385833cb214f4fcadb7e9fcad384d9ca8794b4ca413250ca3f92b3ca3cf40bca078586c9f7080bc9b9bb10c978ac29c9746e1bc94813a0c945605bc93dc6ddc91b24fdc8fa492ac8df6f7dc8dcdd4bc8b17495c86f33eac863d337c83d4718c825cba5c802a480c800b15fc7d6f5bac7adb006c7acca24c79e39aac7701672c6e1bd74c6837936c67ed741c66d6c3bc64ed093c5fd5b5ec5f8d7a5c5ab5ab7c59b4121c56ea71bc56630fac5464492c5411131c537b917c53386e3c5330afec52ebadcc5186684c4cca68cc4b8d431c4a27a40c4731d75c465a25dc45e17b7c45d49c2
  | 7, 26 => 0xd37385b4d33e7a6bd32f5b0bd31eb0b6d2ba8ec5d28a48fcd2866056d275bea4d2514c02d240b5b8d23315a7d227c0c0d2218c4dd202a09cd200181cd1d9f268d1d3c1d7d1d31f08d1d3190cd1a91410d19b7059d174ff90d16bcd99d14ba1afd130158dd12d17d1d126340dd10ed3a8d0f9b3c2d0c7050fd09a947fd094f522d0808f85d07db22ed066fb3cd045cd86d02833bad024ef3bd008803ecff31f13cfeefdebcfe00e55cfcce651cf007eb0cefcf6b9ceb75b5dceaf8706ce860bb7ce2d735ace2061b1cdefde81cded8847cde4a846cdb60cafcdaf0638cda62531cd8d7ed0cd679067cd37f8cbcd274301cd12cf75cc9ce5a2cc8bc1fbcc669e25
  | 7, 27 => 0xdbfee40adbf01d07dbef145fdbbe72bfdbbbd8b2dbb49797dbafe131db57c61adb503990dac952a4daa84752da7d8061da706628da655b93da39738fda07c6e1da05f54ed9ec8cf9d9c529f5d9b69e25d9653f2fd9521e35d95125ffd944bbf7d90d20c5d8fdc39bd8f9e9eed8f92d75d8c552dad8c02ba6d8726130d80d0d3dd803b2e6d7dc2e7cd7afbafdd79fc674d75763ccd739dc77d7244ef1d721fc4ad71d3c72d6fde017d682427ad654ba97d633f60ad600bbaed600ba5dd545c405d5221d85d4e71ac7d4d97a80d4b00709d486754ad46a395dd46a1c4fd445b925d43ee6d4d4149cced40d082cd40980f8d3c5372bd3bf3db6d39c51fed382c126
  | 7, 28 => 0xe49e3efbe4721336e4687303e44e0aebe4205b86e3fe676ce3e5fccbe3ac5001e3aa4360e37f4679e35992b9e358905ce33c102be31cc7fae3006fe2e2ecde1be2e1055ee2df367fe2a5312be2a40986e29b2344e280c325e2279065e1ab3b5ce17adff9e13de105e1390b56e0e9f8b1e0e98e43e0c2e06ae03e6615e03222aae02fe6a6e0277a65e01c9ac7dffa3dcedf5e5e6edf305dd9dea88205de92ec96de770fafde50faa1de02e232de02c034ddf25f6fdde744e3dde397fcdde30552ddbed13bdda7b50cdd9a92e1dd4c2fc8dd455094dd18b4c9dd17d239dcc2863adcae06e2dc9f5b07dc4734e7dc414afbdc33cd8bdc2eb288dc1bc729dc198727
  | 7, 29 => 0xeed2b9b3eeab2706ee9f484bedfdd0efedb1d2a7edaa811feda63b9ded8889f2ed853575ed755617ed5f8d4fed565736ed4a3ecaed30e0a1ece846cdecdf4bdaecc37b31ecb0f16cec581153ec1a5c24ec1a55b1ec0c0acfebf182b8ebc656c8eb870020eb6ffff9eb69e513eb10593eeaf3ab7deaf38a52ead1d72feaa5bfdcea7a949eea4dbb54ea410a85e9f30323e9d2a346e9d0204fe984d8d0e8d21754e8a85c02e80c1a47e7f9ecdfe798ba22e7911db5e75a83ace744fa7de6e20541e6af0601e6ab8092e69d1a69e696a1f6e67f3adae6422b07e5ea07ace5d3c32de5cbe1cbe5abbc3ae592816be575d4bfe55f3bdfe55976eee4d7559fe4b3fc33
  | 7, 30 => 0xf636bc91f62f1631f5d72480f5c285e8f5a78aebf57e62f9f53d71f8f4feff73f4dc7dbaf4cad83af4c404daf49bd194f494a606f4920bdcf48c562bf47d0dc4f4763a64f46e1d1ff44badfaf43e8f12f43bbc7df430ed6ff4216b0bf3e65ab9f3a93316f38b7a51f3667e36f3526e24f3412ecff33dafdbf3331cb5f301e944f2fce8b4f2f19ae5f2f00546f264f621f2437fedf236e2b7f1efce62f1cff767f1a46b17f19ff405f1625c11f14bf770f0eb88a8f0d9db14f0d8a18df0d78ce2f0bb5d0ff0b3f493f0970b03f06eead0f05a6807f042d506f008d9a9efeb3a30efd50b66efc10a88ef63cd83ef5f6388ef564f34ef2bee39eefe3d26eed7c636
  | 7, 31 => 0xfedb5971fed634b2fec11671feae58c2fe73b633fe6bb3f9fe189a75fdd85e3dfdacc1effd9c6aa0fd7d3f84fd77de46fd44abd8fd3cf676fd1521c2fd0886c5fd022995fcf9bf17fcf69d4efcec1601fce5af36fcd3c5d1fcc3d6bdfcb73987fc702532fc6db308fc6ba056fb3a3182fb1b8d44facd144efaab7d3ffaa06856fa88a085fa7f49d8fa7ade33fa6d2ca9fa0eb0fffa06cc4ff9dc8960f9bdfba6f9494da8f9450ecff93ef24ef8e4b3acf8aa079bf880d5c3f87f3635f86b858cf860be5ef82af933f7f60feef7f195c1f7c4f1aef780c77cf76ec7a4f76914c4f75b0221f7470b40f70d37abf6fc1b32f6f0d14df6bc1152f6a6a6fdf6767b64
  | 7, 32 => 0xfffeb9c9ffcb5020ff797c13ff78bcd6ff7515ceff1cf472ff0cacfbff002d24fee102d9
  | 8, 0 => 0x1bcad3701b5611741a8e34071a69146e19cec221194af0fa191da05119056fde1827512417beeb92179e92531783eafc177f261c15ecdf7b15c9f8f4155b231b1526407d14e4c63814d8760713e03d4013741cbf13525e1413451f541344524f12034bf411afeca811a74fbc1134d98b10cf47f71088948f100ddd37100673930f5b4b4d0f5129f60e6e27760cf90b1c0c6a0e1c0c5d09e50c3965cf0bfe0a830b907baf0a944c7d0a7c280e0a1fa6d609de22d1084ce46407d6e69c07a8ecb807a4118e072f7f9a06e1b52406a7e25c052a6dd704f8aa7204372296030285c302c61e3b02794b78021425eb0163536b011ae94c0067243900274461001a2430
  | 8, 1 => 0x2de250752dc2dfc42d9c2f0a2d8fa4172d85324f2d5db3a82d3767d92d194d4a2d137bb42cb507312c07c3d52c05ae5b2b6edaf12b6276682b61d0852b1fd4852b18875c2ad6a3842a23fcd82a134ad9299e18fb28e43b1e28d3e30728d33cda28c93b4a28c111d327b71d7426e769e8263c19f42617efd525eb3ab6251245d025050bbd24c6e28524b74147248ae71724582c84242898c823d66c0123d4433c23c8f7f1237cdf7522643afd21d1e5fa21b11340211ed87820d53b2f20d44a15209f67771f62a8161f5f298b1f233dd11ebe6d631e7a9e281e4a28f41dc4a91f1d6cc1251d6b14241d29cf891cf51ab41ca7503e1c8ec7671c726da01c439780
  | 8, 2 => 0x411db98440bb7374404bf1993fb6052e3fa2db913f6bf1183f4c73e93f3c68383ed3e4373eb9d19d3ea9d6383e8e344a3e70b6583db6d5af3d6ce5633d5acb853d0801793c82caf53c1a0eb13b860e3b3b20111c3ae77a163acd677c3ab903833918c5e238bf936638b598033878e26b379bce513799a41a3758d8c13740a3f836703f89366502913621d650360b263135d682b2352c5bc1351f4ba534a6bbf3348ca9593415ef493380ffa7337f06c1335439d7331bd8e23271372f326090e2316461b03158e5f731579351313229d330ef0df930dfb2f830bd704130672346304d10ac2f929ca02eeb9d9e2ecb0af82e8161812e5ad0f42e4ff8b42e33970b
  | 8, 3 => 0x536d36bc52f4ce4052d9dbb352c7434052979231529774c25288adbf528823fa52877815527b42665214412e51e8ca485193eedc5148bef550d3f8895024b8534fd860234f67b15a4f47666b4f402cf04f18773d4ef8d9b44ed5f4fa4e8b04ec4e0283ef4d5b0f1f4d54562f4d2c78994c976bcf4c5c6bea4bda97b44bc1e32f4bb054c54b53c2cf4b1a6c944a80849f4a3e124249f9435048ecdfec48812873487a7262485d3356484a46c948262bfc47b97a1f47aeab824747e7a84729fcca4719203d467d24f34674aa7a462e36a1454ab35b451b37f9451304ac44a1f91244542e9c440aae1c43ce3f714210a9cf41bedf38416b83fa41579f7d4129e34b
  | 8, 4 => 0x615cecf9612176f460de9ed760c7cc876068b1075fe8db155fdbcaf95f9c88fb5ed814615e9179445e7a70745e76f40d5e46c38d5e2929975e10b92b5dfdfb1f5df314645d85382e5d7a95f95d2251fb5d220a4f5d17cb925cf92bd15c6d87de5c09abb45be9bf4c5bd7019d5bc117205bbbe13e5b9c324c5b75e7395b104e755abc8ed05ab1743c5aa50f235aa362225a659f515a4f1bf45a3189ca5a2ad2705a10bfd659e3bf545998ce0d58afec95587c40115843cc1457d4acff57897d185759a0dd57273c3756dcfc7456d70d6f56cab36256bc14ea566fec935627727b55b56957555817c9551c322b54e22ead5497707f546fb41b54645100544945c9
  | 8, 5 => 0x739aba4d737e3fee736600f4733d97b772f0848b72b08f167261ed79723112c271e3484c712eded3709007b3702538917014b70e6fefbffa6f08a1796e6019a66ddf9bf86ddf391b6ce1db266ccba2d86c9dac1a6c6fb5386c53776b6c0355d96be59fe46bc50eb06ba28d866aad1ab56a971b296a08f33d69f4777369a020e9698745fb68cac957687693c66845dcd767faecc9679d2e7c66a00faf66337e2b661c891c65c297b665a9e55465a3f96a65a071736589e6d0657e3cb1655ad617650d0185640b0b216388f31c6341849a632f3cb562af0649629d57ab6256236e6252acaa623d59bb61ef8f4561c4ca0961ba2ea661aab76f6182ff096176ff93
  | 8, 6 => 0x8269d1828245fc6c81a0fddb81825f16815e91d7814eb243813494a080f8674380a4cea980761e008028538a7eb1fcf27e66cd0b7e64327c7e439ce07e3c34dc7e3282a17e29b6107e29734e7e1902957dd906fd7dbe67387caee35a7c5b23ec7c35fc257be224367b71e4607b6994847b560a617b4f81ea7b34b1e67adff66a7a915ed17a8977857a5260d57a4fcabb7a4dbe1a7a4a86af79fcbc3979e8677d799058d5796de2c779478440789c2ad67824a817781bbe88775fe21d7718055976f5200b76ccd5727665f6b47656ba3b7610422375ae762f757993917546e97a751a8a6974a65cec748abf9d744b2fc67432ac4a73effae773d6544573c806ee
  | 8, 7 => 0x97c1956c97ac1cb9973ed5bb971d1063971b78fa96bfd52d96598bf095f6170295dafd7595a94f0e9570bdbb948b2054943c37c093ef512a936e5d7d92e0a5cc92b76c1d9292db56926d21cf925f47ca92251e76913ca0a890f3b9b090bb5efa9016997d8f0d1f5a8f0439188e8a72468cf9d90f8cf5db518cac0e998c2c63ac8bf9ac1f8bd5dd3d8b46ae338b1197d98ac9c9408a80765f8a59084f8a4cadd08a31c0758a2e6d018a2c30a9890870db887fc3178836d17687d44ae6873e4523873abcfc86b0ee8f869920c38679d8ee863e8dca862c0e7885618e77855fe17684a4eb0984554d618418d0d183a7510f8379858d8366f5eb82bdd06b82912c53
  | 8, 8 => 0xaba938e9aba72f48ab8343f3ab155983aaab0016aa913bfaaa2928b5a9dcb0daa9167427a8fc6209a8adeb37a8836763a87d0737a7a34756a7149313a69ea38aa5979a20a54897d8a5131d6fa50c4a0fa4d49b60a4c18116a443ceb6a3d3bf86a3bc95ada34e479da2dc573ea2856c09a22ad984a12d1aaea1227608a0df5038a0cdf1f5a09a0343a0996627a0588d7ca01ea3699fdffdca9fb759849f9d36f59ee876949e7fde839ddc40279d99e6009d5b548d9d4346a79cf57c319c8471599c8387569c702a6a9c5450049b3bcf879b2729919ac5a49b9a6fb1559a412a469a24df759a1ae87b99f3538199e605dd999d40fd9917c9339856c76d980b9786
  | 8, 9 => 0xc25b793ec2054b3fc1e4520dc1c7c6d9c1a029c6c1162fb5c0b1d38bc01f313fbf05185fbe91cc00bdadf2e6bda4d002bd29a123bd0b56b6bceb6dddbc61b383bbec2fc5bb73ec4ebaf6b536bad1e529bac7e909ba9d028bba7e2584ba6412eaba09eb20b9821a74b94a71c2b91fb8a3b91eec95b91526ddb8fca74cb8a6039ab7f3667ab7304f88b6e81122b6cc9902b6b9fdb8b6b87180b655f301b55cf615b4e46663b4ca53c9b38388a0b359fd8cb3491b5db3415c51b2eae545b2de2e72b2b08fa7b2aee19fb1b9b89cb1b07a29b1969067b12b8a76af54f230af29480eaf01c3a4aec42586ae9e95c5ae42d19aadeac070ad512624acade3f4ac857047
  | 8, 10 => 0xd4e71ac7d4d908add4a2d4acd4a1fb70d4950c5cd4555e61d4289873d3e96be5d3dcceafd3c2bc15d395ba5ad3770f2dd35e22d2d303e22ad2f20251d2ef3c3dd2e7ae7fd1f2a976d1d1994cd1a4df00d18f0176d1866965d170931fd0a58c92d08ef8b3cfe6e6c3cfa4cb5dcf7e006acf2a06eace21b05ace077de0cd94c6eecd6a2309cd1adb1fccb1442ecc5e2bf6cc498e70cb9ed109cb64243acb61fcc4cb56f0a8cb510693cb4a5d35caa8a944ca78034cca6f605dca58b1ddca247a61c954b4f9c93813c2c8ddcc02c88e04d1c887f139c871ab81c8382a7ac749d4ecc550af1cc50d2899c4fea445c4d96a24c4c3a943c4852277c2e1d632c28f7a3b
  | 8, 11 => 0xe5df0074e5b3348ae548998ee5443967e5439b84e4ee52bee4c69a9de48b24f7e4491768e43e99c8e3e7eb29e3db6be9e3c899bae39c45fae3006fe2e28d7487e27ec387e2699555e1b418c1e11b01c6e06c94e1e02ff8c6e0197569e0119ff1dffc3c88dff6d8e6dfae7212df7e4a35df632782df333469deea97d0ded08536dd999779dd836026dd2676c2dcdb46dbdcae7700dc730046dc2535d0db9cc1d4db22e5a3db1011a3da3bba91da117184d9997548d980a4dad9572f2ed92f797bd909a4cbd8bf007fd8a058a1d86244efd76b586dd7575791d74a8cf3d744e4e4d7244ef1d6324223d5d1d8d7d5a17579d56ac50dd553ab03d53e2f9dd513ef94
  | 8, 12 => 0xfa551912fa3b72c5fa15893bfa0434e2f9eda84ff98187cef9305a69f891dd94f855826cf80e543ff7e6fda7f7c4f1aef7705476f65a6128f617cac1f5fca222f5e2e823f5d284e5f5a78aebf54c801ef50052a3f4e5aef1f4ae1d67f44cb708f43ab31cf3a764faf39a63bcf2d80fa1f2becd6af28e22a6f2355aabf1551f9cf0ca0198f09436cef07ed1b1f06e3af4f062e301efd70c9eefa22a00ef8f5aa1ef56e089ef463ff4eef0d408ee9ef714ee48f08aee43f5cfee40ed3bedc5463eed529dd5ed4cb68cec628b55eb9a0147eb9773f1eb6e52dfeb693e5beb629153e9b49d18e9b0e5b2e98d012ee945017fe7ab06f8e7a23e5ee7919837e6004226
  | 8, 13 => 0xffa1947eff958801ff8781e4ff42f187ff11ddb5fea82cddfe9888c1fe27bbcafe1aa226fdcbb131fdae81a5fd23babefcfd74c7fc566e63fc53be82fc481500fc278b8cfbfa4a8afbd7cab9fbb7c077fba678c4fb8c9ad2fb688e2afaea3f8cfa873b4f
  | 9, 0 => 0xfbb07c3ff4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9cd087d4bc56e85b2b777c4cfb398956eb34acaf8ac905a35abfe9dd5aa83b7faaa17977990a7af9c904481bd8cbb457b867a875885e9baae823aeeab7be7163e6992b6f751755fe34d8b8bdc4328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f712859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c8
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000f0f00000ffff0000f0f00000ff00ff00ff00ff00ff00ff00ff00ff00ccccccccccccccccccccccccccccccccffffffffeeee00000000000000000000fffffffff0f00000fffffffff0f00000ffffffffccccccccffffffffccccccccff000000ff000000ff000000ff000000ffffffffeeeeeeee0000000000000000
  | 0, 1 => 0xffff0000cccc0000ffff0000cccc0000ffffffffaaaaaaaa0000000000000000cccccccccccccccc0000000000000000ffffffffcccc0000ffffffffcccc0000ffffffffeeeeaaaa0000000000000000fffffffff0f0f0f0fffffffff0f0f0f0ffffffffcccccccc0000000000000000aaaaaaaaaaaaaaaa0000000000000000
  | 0, 2 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000f0fffff000000000f0fffff0000000000000000ffffffffffffffffffffffffaaaaaaaaffffffffaaaaaaaaffffaaaaeeeeaaaaffffaaaaeeeeaaaaffffffffcccc00000000000000000000fffffffff0e00000fffffffff0e00000ffffffffffffffff0000000000000000
  | 0, 3 => 0xffee0000fcec0000ffee0000fcec0000fff00000fff00000fff00000fff00000fcccfcccfcccfcccf000f000f000f000ffffffffeeee0000ffffffffeeee0000ffaaffaaffaaffaaffaaffaaffaaffaaffffffff00000000ffffffff00000000f0f00000f0f00000f0f00000f0f00000ffff0000ffff0000ffff0000ffff0000
  | 0, 4 => 0xffffffffcccc0000ffffffff00000000000000003333333300000000333333330000ffff3333ffff0000ffff3333ffffffee0000ffee0000ffee0000ffee0000ffffffffeeeeeeeeffffffffeeeeeeeeffaa0000ffaa0000ffaa0000ffaa0000ffff0000fcfc0000ffff0000fcfc0000eeeeeeeee0e0e0e0eeeeeeeee0e0e0e0
  | 0, 5 => 0xffffff00ffffff00ffffff00fffffffcec0000fcec0000fcec0000fcec0000f0e0f000f0e0f000f0e0f000f0e0f00000ff00ff00ff00ff00ff00ff00ff00ffffffffffccccccccffffffff00000000ffffffffeeeeaaaaffffffffeeeeaaaaf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0e00000f0e00000f0e00000f0e00000
  | 0, 6 => 0xffff0000eeee0000ffff0000eeee000000000000555555550000000055555555eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffffaa0000ffffffffffaa0000ffff0000ffaa0000ffff0000ffaa0000ff00ff00fc00fc00ff00ff00fc00fc00f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0fcfc0000ecec0000fcfc0000ecec0000
  | 0, 7 => 0xcccc0000cccc0000cccc0000cccc0000ffff0000cccc0000ffff000000000000ffffffffffaaaaaaffffffffffaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaffee0000ffee0000ff000000ff000000cc00cc00cc00cc00cc00cc00cc00cc00fcfc0000fcfc0000fcfc0000fcfc0000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
  | 0, 8 => 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaafffffffffcecfcec0000000000000000000000003333ffff000000003333ffff33333333333333333333333333333333ffff0000aaaa0000ffff0000aaaa0000ffff0000fcec0000ffff0000fcec00000000ffff0f0fffff0000ffff0f0fffffffffffffffaaffaaffffffffffaaffaa
  | 0, 9 => 0xffff0000ffff0000ffff0000ffffcc33cc33cc33cc33cc33cc33cc33cc330f0fffff0f0fffff0f0fffff0f0ffffff0f0f0f0f0f00000f0f0f0f0f0f00000fffffffffcfcfcfcfffffffffcfcfcfcffff0000ffff0000ff000000ff000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0aaaaffffaaaaffffaaaaffffaaaaffff
  | 0, 10 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ffffffffff00ff000000000000000000ffaaffaaffaaffaa0000000000000000ffffffffffff00000000000000000000fffffffffffff0f00000000000000000f0e0f0e0f0e0f0e0f0a0f0a0f0a0f0a0fcecf0a0fcecf0a0fcecf0a0fcecf0a0
  | 0, 11 => 0xccffccffcceecceeccffccffcceecceef0f0f000f0f0f000f0f0f000f0f0f000f000f000f000f000f000f000f000f000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0000000000f0f0f0f000000000f0f0f0ff0f0f0f0f0f0f0f0f000f000f000f000cccc0000cccc00000000000000000000ffeeffeefcecfcecffeeffeefcecfcec
  | 0, 12 => 0xececfcfcececfcfcececfcfcececfcfcccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0cccccccccccccccccccccccc00000000ee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffffffff000000ff000000ff000000ff0000000000000000000000ffeeccccffeeccccffeeccccffeeccccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 0, 13 => 0xeeee0000eeee0000eeee0000eeee0000fc00fc00fc00fc00fc00fc00fc00fc00fca8fca8fca8fca8fca8fca8fca8fca8c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0fffffffff0f0f0f0ff00ff00f000f000ff00ff00ff00ff00000000000000000000ff000000ff000000ff000000ff0000ffffffffeeeeeeeecccccccccccccccc
  | 0, 14 => 0xfcecfcecfcecfcecfcecfcecfcecfceccc000000cc000000cc000000cc000000f0f00000f0f00000f0000000f000000033330000333300003333000033330000eeeeeeeeeeeeeeee0000000000000000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffffffffffffff00000000000000000000000000ffffffff00000000ffffffff
  | 0, 15 => 0xcccccccccccc00000000000000000000ffaacc88ffaacc88ffaacc88ffaacc88ccccccccccccc0c0ccccccccccccc0c0cccccccccccc0000cccccccccccc0000ffff0000ff000000ffff0000ff000000ff00ffffff00ffffff00ffffff00ffff3333ffff3333ffff3333ffff3333ffff00550055005500550055005500550055
  | 1, 0 => 0xff00ff00ff00f000ff00ff00ff00f000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffff0000ffff00000000ffff0000ffffffffffffff000000ffffffffff000000fffffffff0e0f0e0fffffffff0e0f0e0f0e0f0a0f0e0f0a0f0e0f0a0f0e0f0a0ff00f000ff00f000ff00f000ff00f000ffff0000ffee0000ffff0000ffee0000
  | 1, 1 => 0x11ffff0011ffff0011ffff0011fffffcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0cccccccccccccccccc00cc00cc00cc000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffff0f0ccccc0c0fffff0f0ccccc0c00000000011111111ffffffffffffffffff00ff00ff00ff00ff000000ff000000ffeeffeeffeeffeeff00ff00ff00ff00
  | 1, 2 => 0xcccc0000cccc0000ffff0000ffff0000ffffffffe0e0e0e0ffffffffe0e0e0e0000000000000ffffffffffffffffffffffffffffff00ff00ffffffffff00ff000f0f0f0f0f0fffff0f0f0f0f0f0fffff00ff00ff00ff00ffff00ff00ff00ff00ffff0000ffff00000000000000000000fffffffffcfcfcfc0000000000000000
  | 1, 3 => 0xffffffffffaaffaa000000000000000003030303131313130303030313131313ffff0000ffff0000ffff0000f0f00000fffffffff0f0f0f00000000000000000ccccc0c0ccccc0c0ccccc0c0ccccc0c0fcfcf0f0ececa0a0fcfcf0f0ececa0a0f0f0f0f0f0f0f000f0f0f0f0f0f0f000ffffffff00000000ffff000000000000
  | 1, 4 => 0xffeeff00ffeeff00ffeeff00ffeeff0000ff0fff00ff0fff00ff0fff00ff0fffffcc0000ffcc0000ffcc0000ffcc0000ffffffff00000000ff00000000000000ccc00000ccc00000ccc00000ccc00000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0ffaaaaaaffaaaaaa0000000000000000
  | 1, 5 => 0xcc88cc88cc88cc88cc88cc88cc88cc88fcfcfcfcececececfcfcfcfcececececeeee0000eeee0000aaaa0000aaaa000011111111111111111111111111111111ccccccccccccccccfffffffffffffffff0f0f0f0f0e0f0e0f0f0f0f0f0e0f0e0fcfcccccfcfcccccfcfcccccfcfcccccf00ff00ff00ff00ff00ff00ff00ff00f
  | 1, 6 => 0xf0f00000f0f00000f0f0f0f0f0f0f0f0cccccccccccccccccc000000cc0000003333333333333333ffffffffffffffffeeeeee00eeeeee00eeeeee00eeeeee00ffff0000fff00000ffff0000fff00000ff00ff00f000f000ff00ff00f000f000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0fcecfcecfcecfcecf0a0f0a0f0a0f0a0
  | 1, 7 => 0xffffff00f0f0f000ffffff00f0f0f000ccc0cc00ccc0cc00ccc0cc00ccc0cc00ffccccccffccccccff000000ff000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0cccc3333cccc3333cccc3333cccc3333aaaaaaaaaaaaaaaaffffffffffffffffeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaffffffffaaaaaaaacccccccc88888888
  | 1, 8 => 0xffe00000ffe00000ffe00000ffe00000cccccccccccccccccccc0000cccc0000fffffffff0f0f000fffffffff0f0f000eeeeeeeeeeee0000eeeeeeeeeeee0000ecececececececec0000000000000000f0f0c000f0f0c000f0f0c000f0f0c000fff0fff0fff0fff0fff0fff0fff0fff0ffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 1, 9 => 0xcccccc00cccccc00cccccc00cccccc00f0e0e0e0f0e0e0e0f0e0e0e0f0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f00f0ff0f00f0ff0f00f0ff0f00f0fccccccccc0c0c0c0ccccccccc0c0c0c0ffffffffffeeffee0000000000000000000fffff000fffff000fffff000fffffeeee0000eeee00000000000000000000
  | 1, 10 => 0xffccffccffccffccffccffccffccffccffffffff00000000ff00ff0000000000ffccccccffccccccffccccccffccccccfffa0000fffa0000fffa0000fffa0000ffffccccf0f0c0c0ffffccccf0f0c0c01111ffff1111ffff1111ffff1111ffff03030303030303030303030303030303ffffffffffffffffcccccccccccccccc
  | 1, 11 => 0xfcecececfcecececfcecececfcecececcccccccccccccccc3333333333333333fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ccffccffccffccffccffccffccffccff00ee00ee00ee00ee00ee00ee00ee00eec3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ececececececececfcfcfcfcfcfcfcfcffee0000ffee0000ffaa0000ffaa0000
  | 1, 12 => 0xf0f0f000f0f0f000f000f000f000f000ffaaffaaf0a0f0a0ffaaffaaf0a0f0a0ff00cc00ff00cc00ff00cc00ff00cc00f0f0f000f0f0f000f0f00000f0f00000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa00555555005555550055555500555555ecece0e0ecece0e0ecece0e0ecece0e0ccccccccccccccccc0c00000c0c00000
  | 1, 13 => 0x33333333333333330000000000000000fcecfcecfcecfcec0000000000000000ff00ee00ff00ee00ff00ee00ff00ee00ffffffff11111111ffffffff11111111fffffffffff0fff00000000000000000ffeeffeef0e0f0e0ffeeffeef0e0f0e00f0f0fff0f0f0fff0f0f0fff0f0f0fffff00ff00ff00ff0000ff00ff00ff00ff
  | 1, 14 => 0x55ffff0055ffff0055ffff0055fffff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fccccffffccccffffccccffffccccffffffea0000ffea0000ffea0000ffea0000fffffffffcecfcecfffffffffcecfcec00ffff0000ffff0000ffff0000ffff00ff00ff00cc00cc00ff00ff00cc00cc00f0f0f0f0f0f0f0f0f0f00000f0f00000
  | 1, 15 => 0xffeeffeeffeeffeeffeeffeeffeeffeeccccccccccccccccc0c0c0c0c0c0c0c0ff0000ffff0000ffff0000ffff0000ffffaafaaaffaafaaaffaafaaaffaafaaaffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0ecececececececece0e0e0e0e0e0e0e0cccccc88cccccc88cccccc88cccccc88fff00000fff00000ff000000ff000000
  | 2, 0 => 0xfcfcfcfcecececec00000000000000000000ffff0000ffffffff0000ffff0000ece0ece0ece0ece0ece0ece0ece0ece0ff00ff00ff00ff00ff00ff00f000f000fcfcfcfcececececf0f0f0f0a0a0a0a0ffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaffeeeeeeffeeeeeeffeeeeeeffeeeeeeffffffff33333333ffffffff33333333
  | 2, 1 => 0xffffffffffffffffffff0000ffff0000ffffffff0f0f0f0fffffffff0f0f0f0fffff00ffffff00ffffff00ffffff00fffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000fffffffff0f0f0f0ffff0000f0f00000e0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a003130313031303130313031303130313
  | 2, 2 => 0xff00ff00ff000000ff00ff00ff000000afafafafafafafafafafafafafafafaff0f0fffff0f0fffff0f0fffff0f0ffffffffcc00ffffcc00ffffcc00ffffcc00afaf0000afaf0000afaf0000afaf0000ffffffffffffffffff00ff00ff00ff00ffffffffccccccccffffffffffffffffa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0
  | 2, 3 => 0xffff0000ffff0000ffffffffffffffffccccffccccccffccccccffccccccffccffffeeeeffffeeeeffffeeeeffffeeeeffffffff00000000ffffffff0000ffffffaaffaafaaafaaaffaaffaafaaafaaaffffffffeeeeeeeeffffffffaaaaaaaaaaaa0000aaaa0000ffff0000ffff0000afaaafaaafaaafaaafaaafaaafaaafaa
  | 2, 4 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffcccceeeeccccffffcccceeeecccc11115555111155551111555511115555ccccccccccccccccccccccccffffffffffaaffaaffaaffaacc88cc88cc88cc8833333333333300003333333333330000fff0fff0fff0fff0ff00ff00ff00ff00aaaaaaaaafafafafaaaaaaaaafafafaf
  | 2, 5 => 0xffffffffffffffff000000000000fffffffffffff0f0fffffffffffff0f0fffffffff0f0fffff0f0fffff0f0fffff0f0ff00cc00ff00cc00ff000000ff000000ccccffffccccffff0000000000000000ffffffff00000000ffaaffaa00000000ffffffffffffffffffffffff00000000f0f0fff0f0f0fff0f0f0fff0f0f0fff0
  | 2, 6 => 0xfaaafaaafaaafaaafaaafaaafaaafaaaffffff00ffffff00ffffff00ffffff00fcccfcccfcccfcccfcccfcccfcccfcccf0f0f0f0f0f0f0f0f0000000f0000000ffffffffcc00cc00ffffffffcc00cc00eeaaeeaaeeaaeeaa0000000000000000ffffffffffff0000ffffffffffff0000f0f0fffff0f0fffff0f0f0f0f0f0f0f0
  | 2, 7 => 0xffffffffccccffffffffffffccccffffccccffffccccffffffffffffffffffff00ff00ff00ff00ff00ffffff00ffffffaaaaffaaaaaaffaaaaaaffaaaaaaffaaffffccccffffccccffffccccffffccccf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0afafafafafafafaf0000000000000000
  | 2, 8 => 0xf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a03333ffff3333ffff0000000000000000eeeeeeeeeeeeeeeeee00ee00ee00ee00cccc00cccccc00cccccc00cccccc00cc0000ffff0000ffffffffffffffffffffff00ff0fff00ff0fff00ff0fff00ff0fff00ffffff00ffffff00ff00ff00ff000000cccc0000cccc0000cccc0000cccc
  | 2, 9 => 0xeeeeffffeeeeffffeeeeffffeeeeffff0000f0f00000f0f00000f0f00000f0f0eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaff00ff00ff00ff00ff00cc00ff00cc00fffffffffcccfcccfffffffffcccfcccffeeffeeffeeffeeffaaffaaffaaffaaccccccccccccccccccccccccc0c0c0c00f0f00000f0f00000f0f00000f0f0000
  | 2, 10 => 0xf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffeeaaaaffeeaaaaffeeaaaaffeeaaaaffaaffaaffaaffaaffffffffffffffff000000000f0f0000000000000f0f0000cccccccccccc8888cccccccccccc8888afafaaaaafafaaaaafafaaaaafafaaaa03330333033303330333033303330333
  | 2, 11 => 0xffff0000ffff0000fff00000fff0000000000000333333330000000000000000f0f000f0f0f000f0f0f000f0f0f000f033333030333330303333303033333030ff00ff00ff00cc00ff00ff00ff00cc00fcfcfcfcfcfcfcfccccccccccccccccc3333000033330000ffff0000ffff0000ffffffffeeaaeeaaffffffffeeaaeeaa
  | 2, 12 => 0x33333333333333333030303030303030ffff00000f0f0000ffff00000f0f0000ff00ffccff00ffccff00ffccff00ffcc33003300330033003300330033003300ffaaffaaeeaaeeaaffaaffaaeeaaeeaaffffffff33330000ffffffff3333000000ff00ff00ffffff00ff00ff00ffffff0f0f0f0f0f0f0f0f0f0f00000f0f0000
  | 2, 13 => 0xffffffffeeeeeeeeffffffff00000000ffffffffffffcccc0000000000000000fff0ff00fff0ff00fff0ff00fff0ff000000ffff0000ffff000000000000000011111111111111115555555555555555ccccccccccccccccffffccccffffccccf0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0000000000000000000ff00ff00ff00ff
  | 2, 14 => 0x11551155115511551155115511551155ffcc0000ffcc0000ff000000ff000000ccddccddccddccddccddccddccddccdd33223322332233223322332233223322ffff0000cccc00000000000000000000ffffffffeeeeeeeeaaaaaaaaaaaaaaaafffffffff0000000fffffffff0000000feeefeeefeeefeeefeeefeeefeeefeee
  | 2, 15 => 0xff00f000ff00f000ff00f000ff00f0ffaaffffffaaffffffaaffffffaaffffccccccccccccccccccccffffccccffff00550055005500555555555555555555ccccccccccccccccfcfcfcfcfcfcfcfcff11ff11ff11ff11ff11ff11ff11ff11fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0000000f0000000f0000000f0000000
  | 3, 0 => 0xaaaaffffaaaaffff000000000000000000000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffffffaaffaaffaaffaaffaaffaaaaaaaaaaeeeeeeeeeeeeeeeeffffffffffffffff0f0f0f0f0f0f00000f0f0f0f0f0f0000fccc0000fccc0000fccc0000fccc00000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
  | 3, 1 => 0xffaa0000ffaa00000000000000000000ffffffffffeeffeeffffffffffeeffee00000000333300000000000033330000eeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0ccccccccccccccccffccffccffccffccfcccf000fcccf000fcccf000fcccf000aaaaaaaaaaaaaaaaaaffaaffaaffaaffffffffff0000ffffffffffff0000ffff
  | 3, 2 => 0xccccffffccccffffccccccccccccccccaaaaaaaaaaaaaaaaffaaffaaffaaffaaffeeffeeffeeffeeaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0fff0fff0ccc0ccc0fff0fff0ccc0ccc0ccccffffccccffff0000ffff0000ffffffeeffaaffeeffaaffeeffaaffeeffaacccccfcfcccccfcfcccccfcfcccccfcf
  | 3, 3 => 0xaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee00000000111111110000000011111111fffffffffffffffffffffffff0f0f0f0f0f0c0c0f0f0c0c0f0f00000f0f00000ffff0000ffff0000cccc0000cccc0000ffffffffaaaaaaaaffffffffffffffffffeeffeeffeeffeeeeeeeeeeeeeeeeee00003333000033330000333300003333
  | 3, 4 => 0xeeeeeeeeeeeeeeeeeeee0000eeee0000ccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaafcccccccfcccccccfcccccccfcccccccaaaaafafaaaaafafaaaaafafaaaaafaffffc0000fffc0000fffc0000fffc000033333300333333003333330033333300ffffffff00000000ffffffffffffffff
  | 3, 5 => 0xffffffaaffffffaaffffffaaffffffaafaaaaaaafaaaaaaafaaaaaaafaaaaaaafcfcfcfcfcfcfcfc000000000000000000000000000000003333333333333333cccc0000cccc0000ffffffffffffffffaaaaaaaaaaaaaaaaffffaaaaffffaaaaffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffffffccccffffffffffffcccc
  | 3, 6 => 0xffffffffcccccc00ffffffffcccccc00ffaaffaaffaa0000ffaaffaaffaa0000fafafafaeaeaeaeafafafafaeaeaeaea00110011001100110011001100110011ffffffffffaaffaaaaaaaaaaaaaaaaaafffffffffff0fff0fffffffffff0fff0ffffffffccccccccffffffffcccc0000eeaa0000eeaa0000eeaa0000eeaa0000
  | 3, 7 => 0xffffffff33333333ffffffff00000000aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccfffffff000fffff000fffff000fffff000ffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee0000ff000000ff000000ff000000ff00
  | 3, 8 => 0xaaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f00ffffffffffff0000ffffffff0000000011111111111111110000000000000000ffffffffccccccccffffffffc0c0c0c0ffccffccffccffccff00ff00ff00ff000000ffff0000ffff0000ff000000ff00
  | 3, 9 => 0xffffffffffaaffaaffffffffaaaaaaaaffaaffaaffaaffaaffaaaaaaffaaaaaa0000fff00000fff00000fff00000fff0ffffffffccc0ccc0ffffffffccc0ccc033333333333333333333000033330000cccccccccccccccccccccccc8888888800000f0f00000f0f00000f0f00000f0fff00fff0ff00fff0ff00fff0ff00fff0
  | 3, 10 => 0xffaaffaaffaaffaafaaafaaafaaafaaaffffffffaaaaffffffffffffaaaaffffeeeeeeeeeaeaeaeaeeeeeeeeeaeaeaeaffffffffccccccccffffffffcc00cc00ffff000033330000ffff000033330000ff00f000ff00f000ff000000ff000000ffffffffccccc0c0ffffffffccccc0c033333333333333333300330033003300
  | 3, 11 => 0xf0f0f0f0f0f0f0f0f0fff0fff0fff0ffffff0000ffff0000f0f00000f0f00000f0f0f0fff0f0f0fff0f0f0fff0f0f0ff00ff00ff00ff00ffffffffffffffffffeeeeaaaaeeeeaaaa000000000000000000cc00cc00cc00cc00cc00cc00cc00ccffaa0000ffaa0000aaaa0000aaaa00000000000000000000ffff0000ffff0000
  | 3, 12 => 0xff00fc00ff00fc00ff00fc00ff00fc00000000000000ffff000000000000ffffeeeeeeeeeeeeeeeeeeeeeeee00000000fff0fff0fff0fff00000000000000000fff0fff0ffa0ffa0fff0fff0ffa0ffa0ffff0000ffff0000ffff00ffffff00ff33333333222222223333333322222222aaafaaafaaafaaafaaafaaafaaafaaaf
  | 3, 13 => 0xfefefefefefefefefefefefefefefefe00550055005500550000000000000000ccccccccccc0ccc0ccccccccccc0ccc0ff000000ff000000ff00ff00ff00ff00ff00c000ff00c000ff00c000ff00c000ffaaffaaffaaffaaeeaaeeaaeeaaeeaaf0f0f0f0f0f0fffff0f0f0f0f0f0ffffaaaaaaaaaaaaaaaafafafafafafafafa
  | 3, 14 => 0xfffffffff0a0f0a0fffffffff0a0f0a0cccccccccccccccccc88cc88cc88cc88fffffffff0f0c0c0fffffffff0f0c0c0003300330033003300330033003300330000000033333333ffffffffffffffff00000000ffffffff00000000ff00ff00aaaaffffaaaaffffaaaaaaaaaaaaaaaa00550000005500000055000000550000
  | 3, 15 => 0xffffff00ffffff00ff00ff00ff00ff00aaaafafaaaaafafaaaaafafaaaaafafa00000000005500550000000000550055ffeeffeeffeeffee0000000000000000aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeffffffffffffffffffffffffcccccccca0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0eee0eee0eee0eee0eee0eee0eee0eee0
  | 4, 0 => 0xffaaffaaffaaffaaf0a0f0a0f0a0f0a0fffffffffffffffff0000000f0000000ffff000fffff000fffff000fffff000fbbaabbaabbaabbaabbaabbaabbaabbaaffffffffffffaaaa00000000000000000055005500550055ffffffffffffffffffffaaaaffaaaaaaffffaaaaffaaaaaa00000000555555550000000000000000
  | 4, 1 => 0xffeeffeeffeeffeecccccccccccccccc000000003333333300000000ffffffffffccffccfcccfcccffccffccfcccfccc0000000055550000000000005555000000ff00ff00aa00aa00ff00ff00aa00aaffffffffffaaffaaffffffff00000000ffff0000ffff0000ffff000000000000000000ff000000ff000000ff000000ff
  | 4, 2 => 0xff00ff00ff00ff00ff00f000ff00f000cccccccccccccccccfcfcfcfcfcfcfcf11110000111100001111000011110000ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000aaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeffffffffffffffffffaaffaaffaaffaaffffff00cccccc00ffffff00cccccc00
  | 4, 3 => 0xffffff00ffffff000000000000000000fffffffffaaafaaafffffffffaaafaaaff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ffffffffffffffffeeeeeeeeeeeeeeeeff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccffffffff00000000ffffffff00ff00ff
  | 4, 4 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb000f000f000f000f000f000f000f000fffaaeeaaffaaeeaaffaaeeaaffaaeeaaffffffffeaeaeaeaffffffffeaeaeaea1111111111111111ffffffffffffffffffffffffccccccccffff0000cccc0000cccccccccccccccc00cc00cc00cc00ccffffffffffaaffaaff00ff00ff00ff00
  | 4, 5 => 0xffffffff00000000fffffffff0f0f0f0fffffffff0f0f0f0fffffffff000f000cccc0000cccc0000cc000000cc000000fcccfcccfcccfccc0000000000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffaaffaaffaaffaaffaaffaa00000000ff00ff33ff00ff33ff00ff33ff00ff33ffffffffccccccccf0f0f0f0c0c0c0c0
  | 4, 6 => 0xffffff00ffffff00ffff0000ffff0000cccc0000cccc0000cccccccccccccccc00ff00ff00ff00ff00ff000000ff0000aaaaffffaaaaffffffffffffffffffffccccccccccccffffccccccccccccffff0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33330000333300000000000000000000ffff0000ffff0000ffcc0000ffcc0000
  | 4, 7 => 0xffff0000ffff0000ffaa0000ffaa000033333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff0000ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe000000000000000000f0f0f0f0f0f0f0fffffffffffccffccffffffffffccffccf0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0
  | 4, 8 => 0xffff0000ffff00ffffff00fffffffffffffffffffffff0f00000f0f0000000ff00cc00ff00cc00ff00cc00ff00cc0000000000000000ccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffffff0f0fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffffffffffff00ffffffffffffff00
  | 4, 9 => 0x33303330333033303330333033303330fffafffafffafffafffafffafffafffaffaaffaaffaaffaaffaa0000ffaa0000eeeee0e0eeeee0e0eeeee0e0eeeee0e000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafffaaffaaffaaaaaaffaaffaaffaaaaaaabababababababababababababababab
  | 4, 10 => 0xffffffff00550055ffffffff005500550000000000000000ffffffffffff0000f0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfccccfcccfcccfcccfcccfcccfcccfcccfffffffff333333330000000000000000ff00ff00ff00aa00ff00ff00ff00aa00ffffff00ffaaff00ffffff00ffaaff0000ff33ff00ff33ff00ff33ff00ff33ff
  | 4, 11 => 0xfffffffff0f0f0f0fffffffff0f00000f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffffffffffffffff0000ffff0000ffffffeaffeaffeaffeaffeaffeaffeaffeafeaafeaafeaafeaafeaafeaafeaafeaaffffffff0f0f0000ffffffff0f0f0000aaaabbbbaaaabbbbaaaabbbbaaaabbbbffffffffccccccccff00ff00cc00cc00
  | 4, 12 => 0xffffccccffffcccc0000000000000000ff00ff00ff00ff00ff00ff0000000000ffffccccffffccccccccccccccccccccffffffffffffffffc0c0c0c0c0c0c0c0ffccffccffccffcc0000000000000000ffffffccffffffccffffffccffffffccfffcfffcfffcfffcfffcfffcfffcfffcffffccccffffccccffff0000ffff0000
  | 4, 13 => 0xffffffffff00ff00ffffffff00000000fffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000ff00ff00ff00ff00cc00cc00cc00cc00ffffffffffffffffffffffffff00ff00ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0000000000000000000000000ffffffff0f000f000f000f000f000f000f000f00
  | 4, 14 => 0xffccffccffccffccccccccccccccccccffffc0c0ffffc0c0ffffc0c0ffffc0c0fffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00ffffffffffffffffffffffccccffffccccffffffffffffaaaaffffffffffffaaaafffffffffffffffffcfcfcfcfcfcfcfcffffffffffffffffcccc0000cccc0000
  | 4, 15 => 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffffffffffffffffffffaaaaaaaaffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00ffffffffffffffffffccffccffccffccfffffffffafafafafffffffffafafafaffffffff00ff00ffffffffff00ff00ff
  | 5, 0 => 0xfffffffff0f0f0f0ffffffff00000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fffffffffffffffff000f000f000f000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f0
  | 5, 1 => 0x30303030303030303030303030303030fffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc0101400401c060480840440101410400c0f01800400c010380d4030070180b40280101404400c0102408401c0601404400c02004004
  | 5, 0, 0 => 0xc0605c250414110900601410500c2303c0604140a0302201810500c180180e03541a084060801050281a07c0604141a0781d05c1050281c004050414030081b004105030070041704141a00419014005028180180501140200417058105054030500101540304c0f018105
  | 5, 0, 1 => 0x540c01c0605d41a060320c4105068010c029041403050050bc105068010b82904141a0042d0141050300705c2c04140c01c1b01810500c2b0041704141a004290140450a80c01c0604141500c020041750681f0182904141a0042801410509c070181704140300417098105
  | 5, 0, 2 => 0x68180c82900140303c170b010500c0f06c060414030600601400500c010143604140f0181705810500c2300405041403008170bc10500c0200435041403004050400e50d00701805041403050010400d50280c0600602d4030cc060141050081a0041900140303c0105c105
  | 5, 0, 3 => 0x680f0181900141a084060a400500c3e0181704140308c0200410500c020880604141a004190380d50f403004050414030083c0041050683b0a43a04141a004390e01050540303c0605d41a060320e0105030070183504141a084060c410501c0605c100494030dc06014105
  | 5, 0, 4 => 0x1c0605c450414030500111010500c430040504141a108060a4105050010141604140c0181710410500c0105c1002541a0603208010510003004050414030300105c10500c0f0183504141c01c0601410500c140043f04140300837018105068210183804140300818018005
  | 5, 0, 5 => 0xc01c0611c10500c430183f04141a060060a4465
  | 6, 0, 0 => 0x1a01c060141714980008c02068010641060001a060060a43f02d80006818018510400d60001a060061402904180000c140180513c106000150682401829015800068180a44e05c10600014068010144d041800068220184c0141060004b068180182900180000c1a004170400d60001a0184a0a41702580006818124050b01060001a004190144804180006818018300a4106
  | 6, 0, 1 => 0x30600f0181704180012c1a060060e01060001a0785d1701704180006801064470fc1060000c0600605c5b041800068180185a05c0960001a060060a40e16580006822064050b01060000a068181600604180006818018571581060001a12829014171558000281a084060d41060001a060060a409151800068011300505c5360001a0f806064170418000682201819110106
  | 6, 0, 2 => 0x1a060060a468035800068060a46713c1060001a0041919817041800068190d4050bc1060001a0041919417041800068240a4640141060000a0301800417041800068630640505c62600002068180181900180006861018290fc1060001a060061802004180006818180380b01060001a0602917c2c0418000681e174170400d60001a0043f05c4d0418000501a0045e014106
  | 6, 0, 3 => 0x1a01c010d4050418000081a060010a40060001a088060a4101658000541a0f0010640560001e1740505c700418000081a004291bc1060001a060061b838041800068180186d1b01060001a088290fc2c041800068011783f05c1060000305018018100358000501a004190fc1060001a0606b014171a98000081a0dc060641060001a08829014690418000541a06006124056
  | 6, 0, 4 => 0x305006004050418000081a0dc010a41060001a004291bc4404180006807014170bc10600015068220181901580000c02060060d41060001a01c060d43f04180006818160060a41060001a03c0606435041800068011d40505c1060001a018291bc7404180000c18018050400e60001a00419014101cd80006821018290d41060001a03c061c817041800068010a40505c716
  | 6, 0, 5 => 0xc01c060fc170418000000303c0605c105000030080605c4f041800068221e829014106000020680105c4d04180006822018291e41060001a004190147804180000c1a0f0010141060000308c180180504180006818018571701060004006801064050418000301a0041905c1060001a060770a42c04180006801064351d81060001506818018600e180006801064350e8106
  | 6, 0, 6 => 0x20688001829041800068010a41714c7f60000306006014360418000680105c441341060001a06c010144d0418000687e018290fc10600023068180c82904180006801064170400960000a0a80c0600604180000c1a088060141060001a01c061f417041800068011307c05c1060001506822018290fd80006801064350400d6000031ec0601417041800028270600605c106
  | 6, 0, 7 => 0x15068010a46f01580006818220290e81060001a01c0105c1003580006843004190141060001a01c870141704180006801064860141060000106435014700418000280c0601b0181060001a0182901417215800210030040505c1060000c068180182902d80020c1a060060141060001a060062083f0418000681905c2f0400d60000206801178170418000501a20419014106
  | 6, 0, 8 => 0x1a0040505c8c14d800068011303f05c1060001a22c06064170418000640505c2f1c01060008a0681801829015800068010a4350145360001a204190fc1704180006843018190fc10600003050010a4050418000280c060170b01060001a0041905c74041800068890a40505c5360001506818018770a580006801178171101060001406801064440418000681b0045e014106
  | 6, 0, 9 => 0x15068010141713580006818248290141760001a0041905c10165800068010a4050389160000a0681801835241800068060a40523c1060001a10c010a43f04180000c020180105c1060001a0600623838041800068010648d05c10600002068180a42c001800210070180505c1060001a06c010643f04180006829014170bc5360000303c06014170418000682401805230106
  | 6, 0, 10 => 0x98018190fc170418000681303c060641060001a090060a43a0418000540a030180181760001a060060148c0018000689d0180505c9c60001a0041926c17041800068180189a0a41060001a0049901417041800260010640505c1060001a25c06064170418002581a060061801060001a004391b0170418002541a004290141760009400c0101417041800068010141724c106
  | 6, 0, 11 => 0x1a060a8014170418000081a2041905c1060001a29c010a405041800068060a40513c00600001064171c01003580006818018290980060001a0640505ca6041800068a50643a05c10600001290190141704180006801064a305c1060001a06006288a10418000541a0045e014176000150501a004190158000680106405040a060001a060060a49f0358000681801829278106
  | 6, 0, 12 => 0x1a060060e438041800068010a4ad0400d60001a00419014ac04180006824018290400d60001a0042905c530358000ac1a060060a4006000ab06801064170418000081a060062a81060001a018490144f04180a068180183a0407370001a060060a43524180000c14004190141060001a004a90643504180006818018290247360001a0041905c790418000683c064050bc106
  | 6, 0, 13 => 0x1a060060a4b004180006801130171101060001a06c011300504180006807088060141060001a060061243a04180006824018292bc10600034028180180504180000c020042905c1060001a2041905c4404180012c1a060060801060001a06c810640504180006818004ae0a4106000020681b0041904180006818018290e80060001a01c3c004050418000541a004190fc176
  | 6, 0, 14 => 0x1a060061241003580008c1a03c06064106000b5068180182903980000c1a0043f05c1060008401c0101417041800068220183f230106000230682101829041800068010a4b40141060001a060062883804180006818018290000d60001a2ccb201417041800068061803813c1060001a060060640e035800090060a4051c01060001a06c010644404180006822018b1014106
  | 6, 0, 15 => 0x1a01c061bc0504180006801064b90141060001a060060a4b803580006801180190d41060001a0183b0a40504180006818004290380d60001a0040505c410418000280c01c0605c1060001a0f0010641003580006819014170bc1060001a03c2201829041800068012dc0505c1060000308c0206006041800068210186c05c1060001a004192d8170418000501a0785d014106
  | 6, 1, 0 => 0x2b068010641704181a2f401064170400d70001a0a46f0142f04180006006124051c010600015068810640505d80005402068010641760001a0046f0148c0418000681e1743f05c1060001a03c062f017041800068060a4bb05c1060001a08806064100358002e81a004190141060001a0183f05c4104180006818018492bc1060001a0041905c260418000680606417094106
  | 6, 1, 1 => 0x1a004c20141704180008806064051c010600003050180183f0418000683c004290145360001a0600f018290018000541a0041905c446000150681b00419015800068183041d05c1060001a018770a44f04180006801064053001060000300801064170418000541a0044c014176000030501800405041800068bf0040505c1060003c004190147004180006801064be05c106
  | 6, 1, 2 => 0x1a31c060a40504180006822018290145360000a068240180504180006801064c605c1060001a004291bc3a041800068010645c05c10600018018600e0700418002ac1a060060a47360001a0040505c160418003141a0040505c1060001a004293100504180022802068180182960001a060060a41030d800030070182905c1060000a0600605c10049800068010d405134106
  | 6, 1, 3 => 0x30680105c4404180000c1a06c010141060001a060013380504180006821018cd05c1060001a0045e0d405041800068063300505c106000030080f01817041800068010a46f1d81060001a0840632c170418000681801829014ca60000a03018018350418000680505c4d0bc1060001a060ae0a42c0418000685d014173241060001a0042901410321800260890a40505c916
  | 6, 1, 4 => 0x1a34c060fc170418000280c0181713c1060001a224190fc17041800068010a405348106000020681e174170418000685e014170bc10600014068190142f04180006818018383441060001a004291bc1003580006801064d005c0d60004000c18018050418000680f018171341060001a01c0611c3f041800088060a43f1c0106000030301801817041800068220182933c106
  | 6, 1, 5 => 0x1a0643f05c2f041800068180a42c0380d6000010a46f0147004180005018018050581060001a0785d05c44041800068d50647605c1060000000c14004050414000681e06c5d0141060001a00429014ad04180006824018490141060001a3500615c050418000682401829014106000030600605c100258000081a060062300060001a2041926c1704180006801064350fc106
  | 6, 1, 6 => 0x1a090d70a43a041800054030680101417600003050180142c04180006818018290140060001a0cc0606405041800358010640505c10600003050180184404180000c020600105c106000030604301805041800068070043f05c1060001a09006180290418000680105c4d0400d60001a03c01064170418000541a060062b829600002068060a44f001800060061dc291c0106
  | 6, 1, 7 => 0xa068220183f041800068180182905cde60001a060061802900180006818018dd0e01060001a004190141003980006822018291f0106000010141713470041800068180a4dc36c1060001a06006368170418000541a060063642960001a0045e05c100358002d41a0041905c10600014068010641003580008c1a060060a49060001a360060a4100358000681e01857014106
  | 6, 1, 8 => 0x1a0044c0d405041800068630041905c0d6000011780505c70041800068e50a46f0141060001a004e4014170418000541a25c060641760001a0cc060a43f0418000541a0785d0141760001a0041938c1003580006801064053881060001a060060a4e104180006801064e005c1060001a204190d4050418000081a004190d41060001a004291f01714d80006818004df0a4106
  | 6, 1, 9 => 0x23b0180182904180005403050180180560001a1300505c2f0418000281a0046f0141060001a060d71243a04180008c1a004190141060001a060b2014173ad80006801064351101060001a060ea0180504180006801014173a4106000020681905c2f041800068180a40505ce860001a004e7014170418000682401819014106068183980601410271c00068010640505c536
  | 6, 1, 10 => 0x1a060063c4290018002ac15068010641760001a090010a4050418000081801817058106000010643f05c700418003584a0a40505c6a60000000c020041704140006801064cf05c1060001a064171102f041800260063c00505c9160001a06c190142f0418000680106417040ef60001a060060a4103b9800068ed0a46f0141060000a0681801877041800068072040505c106
  | 6, 1, 11 => 0x1a01c1b0183f04180000c0f0182905c106000f3068180182904180006829014173c81060001a078b2014170418000683c004051341060001a0042905c092458000680f06c060641060000c060070181704180006801064050405460001a090060a43f041800068010a43f05c5360001a060060640500180006807004171101060001a00419014360418000680706c01014106
  | 6, 1, 12 => 0x1a090060a00504180006818004290140060001a06006014173d98000680701817040596000030081805c2c04180006837018190141060001a088060144d041800068070fc170b01060001a018291bcf50418000680f064170b01060000a070180180504180012c1a060060c41060001a3d0060a40504180000c020601b0181060000a068180c835041800060d61680505c6a6
  | 6, 1, 13 => 0x1a06c01064100358000681e174a305c1060001a088061780504180006818018290140b60001a0044c05c1003580006818004490141060001a01c0626c1704180006818018293e81060001a060060a43f00180006822018293e41060001506801064350158000681b3e0290141060000206818018293298000683c0045e0141060001a01819014f704180006881064170400d6
  | 6, 1, 14 => 0x1a004191f0170418000541a01c010141760001a01c0605c790418000680106447014106000980181901417245800068180c8290d4106000810640505c700418000683c004190fc1060001a394bc0fc17041800068e50643f05c1060001506819014170bd80000c020040505c10600015068012dc0505d80006818018490fc1060001a004600a46f0418000683700429014106
  | 6, 1, 15 => 0x300701817041400054030081801817600001064171107004180006c01064051c010600015068070183f05d80006801178cf05c1060001a3ec060640504180006818004600e010600003068010d40504180006822018190fc1060000206824018290418000541a03c060641760001a0040505c4d04180000c1801817098106000ba0541a00419015800068060a43f3dc106
  | 6, 2, 0 => 0x1a0042905c4414d80006880018290141060001a360060a4050418000681b00429014536000030680505c2f04180006901004190141060000303c06064170418004001a0041905c106000980042901417245800068ff004190141060001a004193f817041800068fd0a40505c106000030ac180181704180006818018290140460001a3f08106405041800068062b82913c106
  | 6, 2, 1 => 0x150680106417035800068010640538c1060001a060062300e03580006818018294141060001a0610401417271800068180182940c1060001a004191bc0504180002818018171141060001a0785d0d405041800004a40a40505c9160001a004193d417041800068240a4050b01060001a00419015020418000701a004290141060001a060060a4733bd8000682401829110106
  | 6, 2, 2 => 0x1a4280601417245800068180a4050b00060001a060060b829041884028070040505c1070001a060011dc29041800068060a44f0380d60001a060062390904180006818018294201060001a060060a444001800068010e4290d4106000020683c0041904180006818018290410760001a418060a40505d8000301a088060a4106000020681801849041800068012f03f05c106
  | 6, 2, 3 => 0x1a0f001064440418000280c0600611c1060001500419014171c1800030070180505c1060000206822018190418000683c0044c0141060003d06801064050418000681801849110106
  | 7, 0, 0 => 0x180040505c8c1c01070010e068180183f05c1070001a06029194170b01070001a43429014171a41070001a060810a43f05c1070000a030180180505c1070001a06043018290fc1070001a06019014171a41070001a0184a0a4350141070001a06006180292b0107000230681801805230107000ba0281a060060141070001a06006430171110b70001a018290e00513c1070001a0601b0190c0150b700018018290d43f1c0107
  | 7, 0, 1 => 0x1a06006454051201070001a060060a40503891700014068180182923410700018018d60a4170400d70001a450010a40505c1070001a0600601513230107000180a40505c2f1c01070001a060060a4350140070001a06112014172306a70001a018290141713c5370001a060350148c0b010700111068180182905c107000020680605c8c13c1070001a060190fc170b0107000150681801829440057000140690f01829014917
  | 7, 0, 2 => 0x1a0600633c172301070001a060290142c36c107000060a4f505c4f1c01070001506818464060a40570000a068070040505c10700027068180182905c1070001a060060a4054601070001a0610c014170b10b70001a06006374290d41070001a018290d44413c10700015068180180505c4d70001a06117014172301070001a018290151613c1070001a0600605c8c040ef70001a0600606417040597000ab0541a060060a4357
  | 7, 0, 3 => 0x11c060060a40505c10700014068180a43f0b010700095068180182901417700023068060a40513c1070001a0611b018290141070001a060c1174171101070002306818018290981070009400c180180505c1070281a0601b018050409c80001a060c106c5d0141070001a060060a444040737000180183f05c8c1c01070001a22c180182905c1070001506818018290144870011a068180182901410700014068180a4051a4107
  | 7, 0, 4 => 0x18260060640505c1070001a060060a4054801070001a448290141713c6a70001a0a4350142c13c1070001406818018290405970001a060063c0350141070001a43c010a40505c9170002a0301a060060a41070000a068180180505c5270011f068010a40505c1070001a018294781713c107000010a40505c4f1c01070001a474060a46f0141070001a06006124350141070001a0184a014172301070001a060060e46c05c107
  | 7, 0, 5 => 0x1a018171108c13c1070001a45c290141713c1070001a0182905c4f040ef70001508c02068180182970001a060010a48d05c1070001a060290142c0407370001a06c060148c13c1070001a060060649b05c107000ab0541a0600605c8c70001a060060a4174881070001a060060a4380e81070000a06818018053001070001a06088018290141070001a0601b484290141070000a068070183f05c1070001a0601b004290fc107
  | 7, 0, 6 => 0x1a018291204f0400d70001a43c060a43f05c917000060a43f05c4f1c01070001a060060148c0405470001a1e9150141713c1070001a0182933c1713c1070001a00429064350141070001a060060a4054941070001a060060a52405c1070001a060060148c0d8107000150281a0600605c4470001a060060a40548c1070001a06006168350141070001a018f80a40505c107000020681801829014007000150281a0601b018057
  | 7, 0, 7 => 0x1a060010a4170405970001a019280141713c10700015068180185e0141770001a004190143f05c107000150281a0600505c2c7000150501a060060640570001a060060a5270400d70001a014172302c13c10700014068180182926c1070001a060060a4100380d70001a0603c018290400d70001a4981801829014107000150687a0a40505c4f70001a060060a4170250b70000206818018291e01070001a0f0010a405040917
  | 7, 0, 8 => 0x1a060064300505c9c7000ab2e815068180182970001a4b4060649b05c1070001a018290144f0d810700015068180182911c3f700000068810640505c106000000081a0041905c106000ab068180182905c0d70001a01801064170400d70001a060290fc171a41070001a0612c0a40505c1070002306818018290e8107000ab0541a0182905c4f70001a0182905c4f0412b70001806d2a0182901410700129068010640505c107
  | 7, 0, 9 => 0x13306818018290d410700131068010a4171101070001a06112018290145470001a060a7018290141070000a06818018c605c1070001a060060a4050413270001a018290144f040547001310681b004290141070001a060064c00505c1070001a060290d43a0b01070001a060060a40505d2f70012e068060141713c1070000a068180185c05c1070000c0681806c060a4107000150681e01829014177000180181905c700400d7
  | 7, 0, 10 => 0x1a060060a4050413870001a018f00141713c1070001a06006064171e41070001a019370a40513c10700002068180191505c1070001a4d8010a43501410700018260010a40505c1070001406818019350a41070001a060970182905c1070001a088060a4050409170000a06801014170409170001a061120a4053006a70004006818018291101070001a018601b01713c1070001a0a419014170bc1070001a060014d00505c107
  | 7, 0, 11 => 0x1a0185a0141713c10700000068011300505c1060001a018290153c13c1070001a060c101857014107000b5060060a4171c01070000a0693b0183f05c1070000c068180a4170b01070001a06006180350e01070000305018018190141070001506818004190141770001a0613a014174e41070001a060060a4380400d70001a060010a49b05c1070001a060060a4441e01070001a060062a4190d41070001a0607a0640505c107
  | 7, 0, 12 => 0x1a060060a4ad0400d70001a01c010a40505c107000060a4051204f1c010700018260060a43f05c1070001a504290141713c1070001a06006064052b010706818018bd0a4170400d80001a060060a41714c0d70001a018293d4175001070001a04c1803c060a41070001a060e50a4350141070013f068180182905c10700040068180a4050b01070013e068180182905c107000ab068180181905c1070001a06029014174f4107
  | 7, 0, 13 => 0x143068010a40505c107000150501a060010a4057000180f0060a4051c01070001506818018350148c70001506818018190fc1770001a43c060a40505c53700014068181e8290141070001a060010a405040a070001a060060a5160400d70001a061420a40505c1070000006801064171101060001406818018291e4107000000681b004190141060001506818018291941770001a060060d40516c1070001a060060a468014107
  | 7, 0, 14 => 0x600419014171c01070001a060a50a43a05c1070001a0601b019150141070001a060060a40505c5270001a06029510170b0107000ab0501a060060a41070002306818018290400d70001a4d829014170bc1070001a0601b01829040097000020681806c0606410700018004a40a40505c1070001a060060152016c10700002068180182905c9070001a060014d42905c1070001a03c060a41905c1070001a4d80101417230107
  | 7, 0, 15 => 0x1406818019470141070001a019150d40513c1070001a061120a4171a80d70001a060290d42c0400d70001a0607a0a4f505c1070000206818018292181070001a060e50141723010700003008180182905c1070001a060060a417041467000180042905c700400d70001a01c060a43f05c1070000a06818018d005c0d70001a060060a5450141070000a068182240505c1070001a06006454171101070001a0602901417298107
  | 7, 1, 0 => 0x1a06115014170b01070001a060ed0a43501410700015068060a4350144f70001a060010a4171e41070001a0602905c2c0400970001a0603c0a4050bc1070000206818064170b01070001a061170a4170400d7000180182938c700400d70001a0601b0188c0400d70001a06006015165201070000a068180043501410700002068182042905c1070001a0603c004052301070001a060d70e817230107000150501a060060a43f7
  | 7, 1, 1 => 0x1a060010a4052b01070000a06818018350fc107000ab068180042905c1070001a018295340513c1070001a0614c0a40505c1070001a018010a40505c5370001a0184a0a4170400d70001a00419014170bc1070014b068180182905c1070001a0614a018290400d700015068183045d0141770000a068180194905c1070001506818018290147370001a060061301711010700018018290e0051c01070001a0601b0184c014107
  | 7, 1, 2 => 0x1a06c060a44f0400d70001a060060a54f3d41070001a0604c014170b01070001a01915014175381070001801829015161c01070001a06022018052301070001506818004290fc1770001a0180505c4f16c1070001a0600611c052301070001a0f0010a40513c1070001a35c290e81713c1070001a0607a0a43f05c1070001a4ec060a46f0141070001a060172302c0400d70001a394290141713c1070001a0601b01819110107
  | 7, 1, 3 => 0x10e0681806c060141070001a060061f0172301070001a060810a4171101070001a06043018291101070001a06006015512301070001a0601b20429014107000020681806c010a41070001a060060a4360400d70001a060060a4175401070001506806014172304f70001a060063c4290d41070000a06818014170bc1070001a060d71b82905c10700003068180040505c1070001a060062382938c10700018018290d4441c0107
  | 7, 1, 4 => 0x15706818019560141770001a06155018290141070000a068063d41713c1070015406818018290141070001a060060141754c1070001a060060a4b40141070001a060063c0c605c1070001a0601905c440b01070001406818018295481070001a060062f0350141070001a0601b064050b01070001a294060640505c107000ba0541a060060148c70001a060060a43f2b01070001a060060a4101500d70010e0681801817110107
  | 7, 1, 5 => 0x1a060430a4050b0107000020690f0182905c9170001a06029218050b01070001a0a4170b04f0400d70001a06001015162301070001a060063c0170400d70001a0610a0180505c10700003068180183f05c1070001a060060a4355681070001844829014171c06a7000180a4350142c1c01070001a060064dc290400d70001506818018290d43a70001a061590182905c1070015806818018290141070001a0601b018291d0107
  | 7, 1, 6 => 0x1a018291f01713c1070001a018630a40505c9170001a00429064170400d70001a060060a417570107000180182933c171c010700014068180a4440b010700002068010640505c1070001a06006168170400d700018018171108c1c01070010e06818014170b01070001a088060a40513c107000180182905c70040ef70001806c060148c1c01070000a068010141713c1070001a0182911c0513c107000020681856c2905c107
  | 7, 1, 7 => 0x1a0601b004291101070001a060ff018052301070001a06006014175801070001a060060fd162301070000612829014171c01070001a004290d46f014107000154c41a004290141770001a060063f81723010700002068180a4171a41070001a0600601417520107000150301a060060a41770001a57c060a40505c107000ba0541a018290144f70001a0602905c740b01070001a060060a4170415e70001a0615d014170b0107
  | 7, 1, 8 => 0xa030180183f05c10700162068180182905c1070001a0607a0a405120107000ab054180182905c7070001506818018290147870001a06006180190d410700131068011300505c1070001a060890a40505c1070001a060060a4353d41070001a06029014175841070001a060060141710410700018014172302c1c01070010006818018172301070000a068060fc1713c107000151001a060060a40570001a4b40606435014107
  | 7, 1, 9 => 0x1a0601b018292341070001a060010a4570141070001a018190141713c1070001801829014700405470001a06006064170981070001a060060a41759c1070001a061660180505c1070001a060893c00505c1070001a0601e1740505c1070001a43c060a4171109170001a43c1b018290149170001a594290141713c1070001a060060a435590107000060a4171104f1c01070001a06163018290141070001b018290144f1c0107
  | 7, 1, 10 => 0x100068060a41713c1070001a060060a56b0400d700018019370a4051c0107000230681803c060a41070001506818018290d40d7000ba0681801819014107000000541a004190141760001a3fc060a40513c107000150696a060060a41770001a00419014171101070000a068180187d05c1070001a018293f81713c10700018018601b0171c01070001a060065a4350141070001a06029014175a06a70001a018bc0141713c107
  | 7, 1, 11 => 0x1a078060a4a305c1070001a00429014170416c700015068180182905c097000150081a060060641770001a0601b0a43f0b01070001a060010a4b605c1070001a060c12c80505c1070001a060061bc052301070001a43c29014170b09170001a060062882911c1070001a060063d4172301070001a0602905c441a410700029014170b04f1c010700018018f0014171c01070001a0601b0a4051a41070001a4d8010a4170400d7
  | 7, 1, 12 => 0x171060010a40505c107000b50281a0600605c1070002b068180181905c1070000a068b30180505c1070001a0f006004190141070001a060065c029014107000010a419014171c01070001a0601b018290405970001a060e50a4170400d70016f068180182901410700002068180182905d6e70001506818019150141770001a06029234170b01070001a5b4010a40505c107000180185a014171c01070001a060060a4570fc107
  | 7, 1, 13 => 0x1a06006014e32301070001a2fc180180505c1070001a0617a018290141070001a4ece50a43f05c1070000006818018ae0a41060001a061795e00505c1070001a060060a4055dc10706818019760a4170400d80001a060060a5750141070001a0600605c5b0400d70001a060060a4445d01070001a060060a4170417370001a0603c004290400d70001a060060a4055c81070001a06029014170bc1070001a06006064be05c107
  | 7, 1, 14 => 0x15068180197b0a41770001a060010a4b9014107000182601b018290141070001a448010640505c1070001a0602905c2c0405970000a068180f0060141070001a018291bc0513c10700015068180184c0141770001a060fc018290141070001a018293d41713c10700018448d60a40505c6a70001a06001180290d41070000a068060144813c1070001a060060a43f4941070001a4b4070180505c1070001506818018172300d7
  | 7, 1, 15 => 0xa0689d0180505c1070000a0681821c0505c1070001a0191505c4f0400d700015068180181905c447000150681806c060640570001a060060a57d05c1070001a004290141713c1070001a0601b0182926c1070001a060010a4170981070001a060060a4170941070001a060060a4055f01070001a060ff018290e81070001a060060640530010700003008180181905c10700018260060a4171101070001a060061b429014107
  | 7, 2, 0 => 0x13600429014171c01070001a060066042905c10700015068180182921805700015068060a41713c0d70001a01829014e313c1070001a060060141760010700015060060a4350147070001a04c18018290141070003406818018290141070001a06029014175fc107000063584a0a40505c1070001a06022018290400d7000ba06818004290141070000a06818004170400d70001a060061b0173441070001a0617e01829014107
  | 7, 2, 1 => 0x15068180640505c2c70001a06184018290141070001a0602926c170b01070001a018290fc1713c107001830541a060060a4057000154381a06006014177000ba0541a060060a40d70000a06818018e30400d7000ec0681801829014107000150681820429014177000150081a060010a41770001a060060d405134107000150681810c060a40570001826029014170b010700002068181e82905c1070001a0600601417608107
  | 7, 2, 2 => 0x188068010a40505c1070001a060060a4050418770000000c1a0040505c10600015068180182905c7470000206818018292b01070001801829014176181070001a060060a4c40141070002b068180042905c1070001839429014171c0107000ba06818018290fc1070000a06818018380141070001a0601b019350a4107000150501a060060a4447068182f4010a4170400d80001a061850a40505c1070001801829534051c0107
  | 7, 2, 3 => 0x1a060060a4056241070001a00419014170409170001a06006015515201070001a060060a405040c870002b068180182938c1070001506006014172307070001a06006064c605c1070001a4ec010640505c1070001a060060a46f0e81070001806c060a4700400d70001a060060645c05c1070000a068180c80505c107000180f0010a4051c01070001835c290e8171c01070001a0600601417058107000c5068180180505c107
  | 7, 2, 4 => 0x1a060ff018290400d70001a0601b1e8290141070018e0081a060060a41070001a06006014482301070001a0601b018291e41070001a060010a4053001070001a060062f0170400d70001a060060a4176341070281a060060a4050407380001a060060a58c0141070001a061350a4170b01070000a06818018351101070001a0618b0182905c1070000a06818018054581070001a060066282905c107000150501a060290142c7
  | 7, 2, 5 => 0xab0681806c060a41070001a060060a59005c107000180182911c051c01070000206818019162301070001a1e8290d40513c107000140681801829318107000064540505c4f1c01070001a4ec062f03f05c107000180a4170b0700400d70001a060060a4050418f70001406818018291701070001a4ec060643f05c10700015068180042905c44700018018d61680505c107000150681806c010a40570001a0607a0a417110107
  | 7, 2, 6 => 0x150681806c060a43f70000a0681801817040ef70001a0180505c4d13c107000230081a060062301070001a0602905c790b01070001a060060a43f3001070001a060060a41764810700015018290141713c7070001a2cc060a40505c1070000a068184480505c6a70001a06006178350141070000a068180d4050b010700084028180180505c10700018088060a4051c010700014068010a4050409170001a0619101829014107
  | 7, 2, 7 => 0x1a060890640505c1070001a0619601829014107000ab068180a4170b01070001a060060a4056541070001a0601b019940141070001a4b406064170400d70000a06818018cf05c1070000006818018290380d60001a061930182905c1070001a078060a435014107000150681801829234177000140693b018290fc1070281a0600601417040eb8000030681801817110107000030681806c06014107000ba0541801829014707
  | 7, 2, 8 => 0x19a0541a060060a40570001a34c180180505c1070001a060060a5990141070001a060060a46f0400d70001a060010a4c605c1070001a018290fc176601070001a061170a40505c5370001a060ff018292bc107000000681e1740505c10600015068180a40505c6970001a060010a45c05c1070001a1e80505c8c13c1070001a0182965c1713c1070001a06006064d005c0d70000a068061280505c1070001a06029014ac0b0107
  | 7, 2, 9 => 0x1a0600611c3f2301070000a0680605c4413c10700018018bc014171c010700015068180182905c5970000a0681b0180513c107000020681806c290b0107000230081a0182913c107000ab0540a068180181770001a06006458442301070004b0281a060060d41070000306818014170b01070001a274060a40505c1070001a06001064350141070001a060870a40505c10700014068180180552010700015068180a43f05c2c7
  | 7, 2, 10 => 0x1a06006064350fc1070001a06006670170400d70001a004290fc170409170000a06818018050405470001a4ec010a43f05c1070001a004290159b05c1070001406818018293400d70001a060062b8290141070001a0f0010a419014107000183fc060a4051c01070001406818224290141070001a060060a4053881070001a07806014172301070001a060060a40534810700002068180182915c10700018018293f8171c0107
  | 7, 2, 11 => 0x1a0028180180505c1070001a0600618c2905c0d700015068180182967c0570001a06006430350150b70001a06001014175201070001a060320a40505c1070001506098018290141770001a0185e0141713c1070000a0680505c2c13c1070001a18c010a40505c91700014068060640513c1070001a5b4010640505c1070000a06818019370141070001a060060a4056781070001a060054588c0b01070019d068180180505c9c7
  | 7, 2, 12 => 0x1a06006015a52301070000a068010640505c1070000000c14060060141060012d01819014171c01070001a060016902905c1070001a060060a4052b41070001a060060a40568c1070001a0182911c3f13c1070001a0601b018291581070001a4484a0a40505c6a700015068180182926c1770002306818018290140070001a688060a40505c1070001a06019014170bc1070001a060060a4176841070001a060060a4050409f7
  | 7, 2, 13 => 0x1a0a40505c2f1a410700018018291bc051c0107001a9068180186005c1070001a060060fc17520107000140681800405230107001a80680f0182905c1070001a060060a45711010700018018293d4171c01070001a060060a5a70141070001a018010a46f0141070001a018193d41713c1070001a06006194172301070001a060010a4d005c0d70001a0601b0a4440b01070001a018296981713c1070001a088060a419014107
  | 7, 2, 14 => 0xba0081a060060a41070001a0602915c050b010700014068060a4f513c1070001a060060a40544c1070000206818018290c41070001a060890a43f05c107001ab068180182905c1070001a060070040505c1070001506818019350a41770001a060060a51e05c1070281a060060d4050409c80001a060c1174350141070001a004190141713c10700015069aa060060a405700014068180a4050bc1070001a4d83c00429014107
  | 7, 2, 15 => 0x1a004290141704053700014068010a40513c1070001a018350148c13c1070001a018190fc1713c1070001a0607a4540505c1070001a060d50a43a05c1070001a0600605c4d0400d70001a060810a49b05c1070001a018291941713c1070001a060010a4350fc10700015060060a4171c00d70001801829014e31c01070001a060060a417040ef70001a060060a4176b00d70001a0600f0181905c10700014068180183f230107
  | 7, 3, 0 => 0x1a0190c0141713d0b70001a6bc220182901410700015068181e8290141770001a060016b8290141070001a060060148c04073700015068180182905c7970001a060060a4170401270001a0184a0a40505c1070001a4d822018290141070001a0614a018290141070000a069360040505c1070001a060060a4480400d70001a061121680505c6a70001a060060a435041ad70001a060070183f05c107000150281a060060d4057
  | 7, 3, 1 => 0xa0681835c3a05c107000150681801829014ac70001a43c060a41724459700014068060a43f13c1070001a004293d41713c1070001a0601b018290981070002306818018600a41070000a068183940505c1070001a060060a4170412b7001b1068180182905c1070004b06818018290d41070001a060d50a47605c1070001a060064a00505c10700018018d60640505c1070001a060060a5b00141070000a068180194d014107
  | 7, 3, 2 => 0x1a018290144f0407370000c06818018290d41070001a060060a4050380d70001a060060a4056cc1070000206818018293001070001500c1a06006014177000ba06818018291101070012e068180180505c1070001a060290fc170bc1070001a060600a4350b010700131068890a40505c1070000a0681806c060400d7001b2068182c80505c1070001a0184a1680505c1070000a068180f0010141070001a060010fc17230107
  | 7, 3, 3 => 0x2b0681806c060a41070001a06006178170400d70000a0681805c2c0400d7000b5068180181905c1070001406818018190400d70001a0600f0042905c1070001a060060d43a2301070010f260060a40505c9170001a1e82905c4f0400d70001a0602905c2c09810706818018010a4050407380001a3045d0141713c1070000206818019b50a4107000150081a0601b01829700131068010a4350141070001a060060a4056d0107
  | 7, 3, 4 => 0x1801829014481c0107001832ac1a060060a4107000150281a0180505c4f7000150081a0602905c2c70001a018190144813c1070001a061410a40505c1070000a0681808806014107000180180505c4d1c01070001a061b6018290141070001506818018054588c70000a06818018470141070001a004290fc1713c1070001a060060a4054f01070001a078060a45c05c1070001a0180101417134107000ba068180a4050b0107
  | 7, 3, 5 => 0xb50501a060060a41070001a060060a5ba05c10700000068010643501410600040068180180523010700018358010a40505c1070001a06029015b90b01070001a1e829014176e0107001310680101417230107000ba0540a06818018057001b7068180182905c1070001a06006064050400e70000c06818018172301070001a0603c018190141070001a4d8010a4cf05c1070001a078060a4170400d70001a060060a4a10fc107
  | 7, 3, 6 => 0x1a060061b8290d41070001a060060148c1e01070001a060060a47c05c5370001a06001064170400d700002068010a417040917000150681806c060a44470001a6f0010a40505c107001110541a060060a417700002068180187205c1070001a06033018290141070001a018290d43a13c1070001a060060a4050400070001a060060a4c01101070001a6ec060a40505c1070013106829014170bc1070002b068180a4170b0107
  | 7, 3, 7 => 0x1c2068180182905c1070001a06029014c00b010706818704010a4170400d80001a06006064e30400d70001a01829014177001070001a43c010640505c1070001a004390a40505c10700018018d60a43f05c107001bf068180182905c1070001a060060a4056f81070001a060060a5bd05c1070001a06006454350141070001a06006064e005c1070001a060060a4350400970001a060060a43a0407370000206818018190d4107
  | 7, 3, 8 => 0x1a060060d48c0400d70001a018293d44813c1070001a018011780505c10700040068060a40513c1070007a0a40505c4f1c010700014068060041901410700015068180a4171102c70001a060060a4055ac10700084028180040505c1070001a06006014177181070000a06818018fe05c107000150681806c290142c70001a0600601417714107001c4068010a40505c1070001a060060a405041c370000c068060a41713c107
  | 7, 3, 9 => 0x1a060060640505c5370001a0600605c8c0400970001a0601b018291701070001a720290141713c1070001a43c060643f05c1070001a018290147813c1070001a0600613035014107000180185e014171c01070000006819014170bc1060001a3fc24018290141070011f0541a00429014177000b5068180042905c1070001a060060a40571c1070001406818004290400d700015068180182915c0570000a068183fc06014107
  | 7, 3, 10 => 0x1a06006064351101070001a060010a4050400e70001e01829014171c01070001a0042905c440409170001406818018297281070001a061170a47c05c1070001a06c010a4050409170001a06191018290fc107000180182911c3f1c01070001a060e50a40505c1070001a004290144813c1070001a0601b018293181070000206818018175201070001a01819014177241070001a0050c0640505c1070001a060064301742c0d7
  | 7, 3, 11 => 0x1a06029318170b01070001a018290fc4813c10700000068070040505c10606818018010a4350400d80001a4ec1b018290fc1070001a06029170170b0107001cc068180182905c1070001a060060a41772c1070002306818018190141070001a018290d44f0400d7000020681858c060a41070001a060c11745c05c1070001a304010640505c10700002068182242905c1070002306818018f10a41070001a060010a527014107
  | 7, 3, 12 => 0x1a061120182905c097000000680f0181905c1060001a061120640505c6a70001506818018600a43570001a060190d4050b01070000a068180186f0141070001a0182905c4f0400970001a060060a43f0400e70001a060c1174170400d700002068060641713c1070001a0603c018290fc1070010e06818018350141070001800419014171c01070000a06818018f505c1070001a060810a4350141070000206818004290d4107
  | 7, 3, 13 => 0x1a0600605c445201070001a018010643f05c1070001a1ec060640505c1070001a0601b018055201070001a061170640505c1070001a0600606417040ef70001a060060a4351d01070001a060060a4177401070001a090d701829014107001cf06818018290141070001a060010a4e30400d70001a019150141713c1070001a061ce224290141070001a060060a5270fc1070001a01829014177341070001a060010a405388107
  | 7, 3, 14 => 0xa068180180538c1070001a06006218052301070001a018172304f0400d700018018350148c1c0107000150681825c060a41770001a060060a40554410700018018190fc171c01070001a061d20a40505c1070001a5f87a0a40513c107001d1068180182905c1070000000c020600605c1060001a06006064cf05c1070001a060010a4380141070001a4ec290fc170b010700000068070183f05c10600015068180182905c267
  | 7, 3, 15 => 0x206818018295c810700002068180a4170bc107000180190c014171c10b70001a0184c0141713c1070001a06024018290141070001a060010a40505c5370001a06081014172301070000206818004172301070001a060890a4171101070001a0601b018293400d70001a06043018052301070001406818448290146a70001a060630042905c0d70001a0601b224290141070001a0184a0640505c107000150281a0600605c0d7
  | 7, 4, 0 => 0xa06818019d5014107001d4068180182905c1070001a0181905c4413c1070001a06c060640513c10700014068180182933c1070001a0600605c74230107000ab0541a060060641770001a061120a40505c5570001a060010a4351101070001a060060a4380fc1070001a060010a4054581070000a068210180505c1070001a0600505d480b01070001406818018442301070001a061d30182905c107000140681801829040ef7
  | 7, 4, 1 => 0x1a060060a4170249170001a43c060a4350149170001a018292180513c107000060a4350144f1c01070001a5e4060640505c1070001a06006064050405470001a060060a43f05c5370001a06029340170b00d70002306818004290141070001a0600675c290141070001406806128290141070001a0600701817110107001d6068060a40513c107000150ac1a060060a41770001a06006064050d81070001a0600706c06014107
  | 7, 4, 2 => 0xab054140681801829700131068010a4170400d70001a06029370177681070001a060060a405764107000183045d014171c01070010e068060141713c1070001801829014700407370001a204290141713c10700002068010a41713c1070001a060060a43f4581070001a060061802911c1070001a10c060a40513c1070001a0601b018b101410700014068180182901400700014068180148c0b01070011f069d801829014177
  | 7, 4, 3 => 0x84068010640505c1070001a0182905c7413c1070002306818018290fc107000150681801829014c070000206813060060a41070001a0600105c442301070001a06101018290141070001a06007014170b01070001a060010a417040ef70001a0601b004052301070004006818018290400d700014068060a44413c10700100060060a4170981070001a060060a405041db70001a060ff018490141070001a0640505c2c13c107
  | 7, 4, 4 => 0x1a060060a4054081070001a004297780505c1070001a060067740505c10700006014172304f1c01070001a128010a40505c1070000a068180180505ceb70001a061120a43f05c6a70001a060290d43f0b01070001406818018601b0107001dc068184482901417700018004290fc171c01070001a060060a4780400d70001a060010a4cf05c1070001a0602905c440bc1070001a060290d4051a41070001a0601b0a4050bc107
  | 7, 4, 5 => 0x6801064170400d6000ab0541a060010a41770000a06818018051201070001a06006234172301070001a788060a40505c1070001a060060a4447841070001a061170a43f05c1070001a060060a4353701070001a0601b0183f2301070000a030180182905c1070001a060060a40578010700014068290142c13c1070001406818018f00141070001a0600677c0505c1070001a43c06014172309170001a06c060a4f513c107
  | 7, 4, 6 => 0x281a0600601417041e480001a0a4f505c2c13c1070001a060010a4050405470001a060ff018600a41070001a0600505c8c1a41070001a004291780505c1070001a0184a0a43f05c1070001a060010a4050d810700014068010a4190141070281a01c060040505c1080001a0042905c4413c10700018018290d43a1c01070001a06c010a40513c1070001a060060a4f505c10700014068180185a0141070001a061e301829014107
  | 7, 4, 7 => 0x1506818018190d40570001a0600605c8c0405970001a06c060a43f13c1070001a060014dc2901410700015068010a40505c9170001a061e70a40505c1070001a00429014177981070001a06006454170400d700015068180182931817700018260060a4350141070001a060060a5e50141070001a060011806c05c1070001506818018291701770001a0600f06c060a41070001a0603f05c8c0b01070001a060d701849014107
  | 7, 4, 8 => 0x1806c06358290141070001a084060a40505c1070001a0a40505c6913c107000150693b018290fc1770001a0600f0a4170b01070001a060011680505c1070001a354010640505c1070001a060060a43f0405470001a0041901417040627001540541a060060a40570001a018292341713c1070001a060060a43f0d810700015068180182905c0d70001a4d8010640505c1070001506818019e80a40570001a060013c00505c107
  | 7, 4, 9 => 0x1a0603c004190141070001826006014172301070001a060d70643a05c10700002068060a44813c1070001a0a43f05c2c13c1070001a060063c03f05c1070001a060061ac0505c1070001a060067a40505c1070001a03c060640505c1070001a060064dc290fc1070001a060e52f00505c1070001a060e50640505c10700018018d60a4171101070001a06006130170400d70000a0687a0141713c1070001801829014781c0107
  | 7, 4, 10 => 0x1a01c060143f05c10700015068180180505d4870001a060061683f05c1070001506818018b70141770001a0182905c4f0405970001a0600626c172301070001a060ff35c290e810700002068180f0060a41070000a06818018200141070001a06006180291bc1070001a06037018290141070001a0601b018190400d70001a004193400505c1070001a060064d4290d41070001406936004290141070001a060060a5ea014107
  | 7, 4, 11 => 0x1a060810a4170400d70001a06043018290400d70001a018810640505c1070001a00419014170406a700002068060041905c1070001406818394290141070000a06818019ed05c1070001a061ec0a40505c1070001835829014170b010700018018290d4700400d70001a004290643f05c1070000a0681e0180505c1070000000419014171c010600003008180180505c1070001a061eb0a40505c1070000a06818018470fc107
  | 7, 4, 12 => 0x1506818004290d40570001a06022018190141070001a06006064470141070001a004190143a05c1070003d068180182901410700098018290141713c1070001a0607a0a435014107000150501a060060148c70001801915014171c0107000b50681806c060a41070001a0601905c2c0400d70001a060061802938c1070010e06818018170400d70001a060060a4053dc107000150681822429014177000140681835c290e8107
  | 7, 4, 13 => 0xba0541a060060640570001801817230700400d70001a060060a4057c0107000000682401829014106000ab06818018290d41070000206818018290e010700000068010a40505c5360001a060060647c05c107000150681801c060141770001a060067bc380141070000206818018296781070001a018291204413c10700015068060640505c4f70001a060060a40505ceb70001a0182926c1713c1070001a060060a405041ee7
  | 7, 4, 14 => 0x1a060060a5720400970001801829014177c810700014068064540513c1070001a060060a527110107000b5068180a4170b010700002068180c82905c1070001a004190147605c10700014068180a42c0400d70001a06119018290141070001a060060a4440400e70001a01829015f113c1070001a018011300505c1070001a0603c018291101070001a060010a54d01410700094068010640505c1070001a06006238290d4107
  | 7, 4, 15 => 0x1a0607a014172301070001a0a4051202c13c1070001a060060a59705c107000150501a018290144f70001a0601b004290400d70001a060290e8177d01070001a0600605c792301070001a01801064171101070001a060010141716c1070001a06c06004190141070000306818018350141070001a4d8010a43f05c10706807018010a40505c1080001506818018290d43f7000230081a060060a4007001f3068180182905c107
  | 7, 5, 0 => 0x1a019153d41713c1070001a060060a5f80141070001a0602949c050b010700015068180a40505c2f70001a43c060a4c605c9170001a060290142c0400e7001f706818018290141070001a0603c0a4050b01070001a0601b018297d8107001f5068180180505c107000180181905c441c01070001a019350a41713c10700015068180040505c8c70001806c06064051c01070001a06006178cf05c107000020681801829458107
  | 7, 5, 1 => 0x1a060ff018190141070001a00419014170b01070001a0901b018290141070001a060060fc1716c1070001a0603c004290fc1070001a43c060a4172440d70001a06006015fb2301070001a06006064fe05c1070001a434060640505c1070001801829218051c01070001a06006014ac230107000060a41713c700400d7001fa068180182905c097000ab06818018172301070001a060e50a43f05c1070001a01829015f913c107
  | 7, 5, 2 => 0x1a1e8290141713c1070001a060060a405041fc70001a0182905c7913c1070001a00419014170400d70001a060010a447014107000180640505c2c1c010700002068184482905c6a70000a068060d40513c10700015068180183f05c8c700100068180181905c10700002068180a4350b01070001a005150141713c10700018260060a40505c9170001a060060a43811010700015068060a4f505c4f70001820429014171c0107
  | 7, 5, 3 => 0xba0541a060010a40570001a060060a4050420070001406818018293f81070001a060010a47c05c1070001406818018bc0141070001a7fc010a40505c1070001a0602905c690400d70001a0602938c2c0400d70001a060060a41711053700015068010a40505c4f7000180182905c741c01070001a0601b018290145370001a01829015fe13c1070000a06818018050407370001a060060a4057f4107000020681806c06230107
  | 7, 5, 4 => 0x1a06022018290fc107000ab2e81a060060a41070001a019150640505c1070000a068180043f05c1070001a0042905c10244597000150681803c060a41770001a80418018290141070001a12829014170406a700002068061282905c1070001a01829014ac13c1070001a019150fc1713c1070001a060060a4200141070001a060290e0050b01070001c0681801829014107000ab068060a41713c1070001a060060a516110107
  | 7, 5, 5 => 0x180042905c441c01070001a43c890a40505c9170001a060060a4058101070001806c010a4051c01070001a060fb0182901410700000068180182901400600003068060141713c1070001a06006064f505c10700014068180182901603700023068180182911010700015068060a43f05c4f70001a06029014170b0537000020681805c8c0b01070020206818018290141070001a078060a40505c1070001a35c010640505c107
  | 7, 5, 6 => 0x1506006358290141770001a0182953c0513c1070001a060010a6060141770002a06818018290141070001a5e4010640505c10700018260060a4c605c1070001a061120a4171106a70001a060290d4440b01070001a0601b448290146a70001a06029015160b01070001a060fc20429014107001310683c004290141070001a814060a40505c107000020681b0182913c107000ba0541a060060a43f70001a060060646f014107
  | 7, 5, 7 => 0x1a0601b0182933c1070010f01829014171c09170001a060ff004290141070001a060060a60701410700018260060a4170400d700023068180a4050b0107000140692d018190141070001a061170a4171101070001a060010a4fe05c107000940684a0a40505c1070001a0601b018442301070001a0601b45c290141070000206818018290405470001a060012f00505c1070001a0601b01829040ef70000a06818018350e8107
  | 7, 5, 8 => 0x206818018f005c1070001a06101004290141070001a060290142c82c1070000206818019370a410700015068180181905c0d70001a060060640538c107000150681862c060a41770001a06006015182301070000006818018490141060020a068180182901410700100068180042905c1070001806c060a43f1c01070001406818018293d41070001a018054588c13c1070001a824060640505c1070001a0042901417820107
  | 7, 5, 9 => 0x13106822018290141070001a060171108c0b01070001a0602905c2c040ef70001a0601b0148c0b01070001a060060a43a2b01070001a060060a60f0141070001a060062f03f05c1070001a060060a4178381070000a068188340605c1070001a060060a4058301070001a00429014171a41070001a0184a0a4171101070001801829234171c01070001a06c0612829014107000020682905c2c13c1070001a060060a405694107
  | 7, 5, 10 => 0xb50541a060060a41770001a4d8011780505c107000150501a060060a40d70001a06c060a44413c107000180a43f05c2c1c01070001a060060a43f041db70001a0602933c170b01070001a060010a40540810700002068010a41905c107000ab0541a0601b0182970001a060ff018290fc107000000683c00419014106000180a40505c691c01070001a061ce018290141070001a840180182905c10700002068180185a05c107
  | 7, 5, 11 => 0x15068060a4051204f70001a0601b018601b01070001a060010a4f505c1070001a060060a444040547000180182905c7004059700131068010a40505c5370004b08c1a060060a41070001a060060e4290d41070000a06818018051e01070001a12829014170b01070001a060060a4440d81070001a018290161213c1070001a019150144813c1070001a06211018290145470001a4b4010640505c1070001a060060a40536c107
  | 7, 5, 12 => 0xa06818018172700d70004b068180186c05c1070001a0a4171102c13c1070001a060063c0171101070001506818658060a40570001506818018290140e70001a060064dc291101070001a06c290142c13c10700015068180f0060a40570001a0601b018f0014107000ab0541a0602905c2c70001a060060a43509810700018260890a40505c1070001a060010a46f0141070001a0601b01849014107000020681801829040007
  | 7, 5, 13 => 0x1a0607a0a4170400d70001506806004190141770001a06006168171101070001a824010a40505c1070001a0601b0185a0141070001a060290142c0405470001a060060a61605c1070000a06818018350400d70000006822018190141060001a060290142c0d81070001a004291300505c1070001a0182915c0513c1070001a4b4060643f05c1070001a060060a40585410700015068180182949c0570001a0602901417852137
  | 7, 5, 14 => 0x11a0ac1a060060a41070001a060f0014170b01070001a0182905c4f8641070001a061370a4050b010700002069360042905c10700015060060640505c70700218060060a40505c107000180182926c171c0107000150081a060060a43570001a004290641711010700015068180042905c0d70001a06c010a4190141070001a060010a40538c1070001a06006180352301070001a060601b0170b01070001a062170a40505c107
  | 7, 5, 15 => 0x21e06818018290141070001506818018290e0057000ba068180180523010700002068183942905c1070001a0605a014170b01070000006818018600e01060021d06818870290141770001a06006064051201070000206818018295341070002b06818018290d410700015068180182938c0d70001a060060a4ac0400d70001a0600605c8c0981070001a060060a61b0147370001a18c010640505c1070001a0621a0a40505c107
  | 7, 6, 0 => 0x1a06006180290407370000a068180180505c9070001a062220182905c1070001a060060a4d00147370001a0602905c2c884107000140681801805134107000150081a0600605c8c7001a00540a060060141770001a018600a43513c10700018019350a4171c01070001a06220018290141070001a06c220181901410700002068180f0010a41070001a060060148c0413870000306818018170400d70001a00429014170421f7
  | 7, 6, 1 => 0x1a060064588c0400d70001a060061300505c5370001a4d8010a4171101070001a4d81b004290141070022406818018290141070002b06818018172301070001a0182905c4f0981070001506818018290d44470001506818018290151670001a019300141713c1070001a06006288290d41070010e060060141716c10700018018d60a48d05c107000230681801829040097002230681801829014107000230081a06006064107
  | 7, 6, 2 => 0x181e829014171c01070000a068182040505c10700002068180182911c1070001a1e8190141713c107000180182905c791c01070001a060065c1350a41070001a0605d014178981070001508c1a060060a405700002068064541713c1070001a0622501829014107000ba068060a40513c1070000a06818018860141070000a0680605c4f0400d70001a1e8010a40505c1070003d06818004290141070001a0620d0182905c107
  | 7, 6, 3 => 0x1a0603c004291101070001a06006014c02301070001a062290a40505c1070001a06001014171341070001a0601b0180516c1070001a060060a62805c1070001a060d706c290e810700015068180a4350142c7001ab0541a060060a4177000150081a0182905c4f70001a060060a40589c1070001a060e50a41711010700015060010a40505c7070001a0601b394290141070001a060060a4f51201070000206818088060a4107
  | 7, 6, 4 => 0x1a06006064470fc1070001506818018171108c7000150681845c290141770001a06061018290141070001a060060a4058ac10700015068180182905cef70001801829014ac1c01070001a060010a405120107000150681806c060148c7000ba05402068180182970000a06818018171d0107000ab060060a4171c01070000006822018290fc1060001a0622a018290141070001a0600605c4416c1070013f068060a41713c107
  | 7, 6, 5 => 0x1a060060fc171341070001a060060a4172700d70001506806128290141770001a061171300505c10700014068180185e0141070001a004290d4050409170011a06818018290400d700015060060a43f05c7070001a060060a5090400d700015068180182933c177000140687a0a40513c10700003068060040505c1070001a078060640505c1070001a06029534050b01070002b068060a41713c1070001a2242901417040917
  | 7, 6, 6 => 0x1a01829014c013c1070000a0681806c010141070001a060060a4570400d7000230081a060010a41070001a0191505c4413c1070001506818014172302c70001a01c06014170409170001a060060a43f1201070001a06c064540513c1070022e068180180505c1070001a060060a4171141070001a0601b0a42c0400d70001a0184a0a62d05c1070001a060060a4170422c70001a0600505c2c16c1070001a5a8180182905c107
  | 7, 6, 7 => 0x1a06006318172301070001a06006170172301070001506818018290143670001a0601b018291f010700002068183fc060a410700018018054588c1c01070001a060064540505c1070001a06c22018290fc10700015068060a4171104f70001a0603e0182905c107000150681b018290144f70000206818018bc05c1070001a06022018291101070001a1e8293d41713c107000140681e018290141070000a0681800417110107
  | 7, 6, 8 => 0x1a0a40505c2f0409170001a060220a4050b01070001a060060d4055201070001a060011780505c1070001a0602911c050b0107000158bc18018290141770001406818004190141070000a0681806c060fc1070001a0617e1e8290141070001506818018601b01770001a0040505c8c0409170001a4540505c2c13c1070000a0690f0180505c9170001a060060646505c107000150681801829014547000ba0541a060060a4447
  | 7, 6, 9 => 0x1a060060d48c8c81070001a078010a40505c1070001a060890a435014107000ba0541a060290142c70001a4ec060fc172301070001a0184a1d40505c1070001a06006430fe05d0b70001a060060a4170423170001a060010a4470fc1070001806c060a4441c01070001a060291f0170b01070001506829014170b04f70001506818018f00141770001506818019370a40570000a068180188d05c1070001a8c0060a40505c107
  | 7, 6, 10 => 0x1a0601b018bc0141070000a068180fc170b010700015068010a4190141770001a018291701713c1070001406818018190fc1070001a0612c0a4170400d70001a0182953cf513c1070004b06818018cb05c1070001a060060a40505c9070001a0622539429014107000020692d0181905c10700000068010a46f01410600015068180185a0141770001a004a90640505c1070001a1e8290fc1713c1070000a06818014171a4107
  | 7, 6, 11 => 0xa06818018170405970001a018190d40513c1070000206818018291bc1070001a060ff01829110107001d606818018290141070001a060060a4d005c097001832ac15068180182970001a06029014178d41070023406818018290141070001a060060a63305c1070001a078061740505c1070001a0601b018293f81070001a060062f0171101070001a018293181713c1070000006818018770a41060001a060061783f05c107
  | 7, 6, 12 => 0xba06818018290400d70001a060810a40505c1070004b06818018cd05c1070001a0600606405040737000180182915c051c01070001a4ec0f0182905c1070001a078060a43f05c1070001a06006180380141070001a060060a40505c7170001a060630a40505c627000180a4171102c1c01070001a060070183501410700014068180190c0150b70001806c290142c1c0107001430690f01829014177001000681806c060a4107
  | 7, 6, 13 => 0x1a060010d4052301070001a060010643f05c10700100068180a4170b01070001a061120a48d05c6a70002a06818018290fc1070001a8dc010a40505c1070001a060060a4171d010700002068180182938c1070001a060010a46505c1070001a060ff0a4050b01070001506818018298d81770001a060293f8170b01070001a06006340172300d70001a060bc014170b01070001a0608901417230107001830681801829014107
  | 7, 6, 14 => 0x1a060014300505d0b70001506936004290141770001a06006014178e90b70001a0601b018293d410700239068183c42905c10700014068183045d01410700002068210182905c1070001a0180505d4813c1070001a060010a6380141070000a068180189b05c1070001a060010a46605c1070001a060290d4050bc1070001a0601b018770a41070001a4b406064171101070001a4b41b018190141070000c068180182911c107
  | 7, 6, 15 => 0x1a06006064350e81070001a060060d43f2301070001a018293401713c0d70001506818018295340570001a224290141713c1070001a0184a0a48d05c10700002068180dc060a41070001a0623d0a40505c1070001a018290d4f513c1070001a060060a46f1101070001a06029014178f01070001a060d73c42905c1070001a060630a40505c6a7000020680f0181905c10700131068010a47c05c1070001a0623b01829014107
  | 7, 7, 0 => 0x1a004290d40513c107000150681835c290e81770001a060060a4c00400d700242068070180505c1070001a060069040505c10700240068010a40505c10700014068060148c13c1070001506818394290141770001a06e3f018290141070001a4b419014170b01070001a1e8290144813c1070001a060290d4dc0b01070000a068184100505c10700018018600a4351c01070001406818004290fc1070001a060060a4178f8107
  | 7, 7, 1 => 0xba060060a4051c01070001a0615b0a40505c107000ab06818018299101770000c068180181905c1070001a01c060141713c1070001a060010a4050407370001a060291bc050b01070001a0600505c8c0bc107000150681806c060a40d70001a060060a40590c10700015068180180505c5b70000a068180193505c1070001a060064303f05d0b700015068180f0010a40570001a060293d4170b01070001a088060a4050fc107
  | 7, 7, 2 => 0xa06818018171e41070001a06006064051e01070001a018290141791c10700015068180a4170b00d70001a06029014e30b01070001a006460640505c1070001a06029014179141070001a018290d43f13c1070000a06818398060141070001a43c063c00505c9170000006801014171341060001a018f505c8c13c10700040068180181901410700003068010a40505c10700131068010640505c1070001a0600f018290d4107
  | 7, 7, 3 => 0x9606818018290141070000206818018291201070001a00429014175381070001a0a40505c2f13c1070019a06818018290141070001a060060a4059201070001506818088060a4057000150281a0600101417700015068180182911c0570001a060c11743f05c1070000206818018171341070001a0040505c8c13c1070000a068181e80505c1070001a060060a43f0407370001a06029014171a410700015068064540505c4f7
  | 7, 7, 4 => 0x1a060060a64c0141070001a060060a4055d01070001a3501b018290141070001a0042905c102440d70001a060010a4350e81070001a0607e018290141070000a06818018052b01070001a018290141792c9170001a0600f018172301070001a060060a4059281070001506818018291f01770001a01829014173241070001a0624945c29014107000ab0281a0600605c1070001a060061688d05c10700018018d60a435014107
  | 7, 7, 5 => 0xc068180042905c10700018018d6014172301070001a004600640505c1070001a5f8060a40513c10700015060060a4171107070001a060010a4351d8107000150601b018290147070001a06006064170400970001801829014c01c0107000000280c0600605c1060001a060061307c05c107000150281a060060fc1770001a0624d018290141070001a060060a4353441070001a0183f05c8c13c1070001a06006064350400d7
  | 7, 7, 6 => 0x15068183fc060a40570001a060060a40505d6e70001a060060a41714c7f700018260063c00505c1070001506818018293f81770001a060060a448110107000020687a0a41713c1070001506818018bc0141770001a03c060a41713c1070001a060061dc2901410700040068180042901410700000068011780505c1060001a061791740505c1070001a0600605c44134107000000501a004190141060001a0601b01805134107
  | 7, 7, 7 => 0x1a0600505c4d0b010700131068010a43f05c1070001a061040a40505c1070001406818019150141070001506029014170b07070001a06029014179401070001a018293d43f05c1070001a060060a41793c1070001a060890a4c605c107000154001a060060a41770001a060010a4051e01070001a06249018290141070001a060060a4057c410700002068180185e05c1070001a0600605d480400d70001a0624e01857014107
  | 7, 7, 8 => 0x14068180188c0400d70001801829318171c01070000a0681806c061101070001406818948290141070001801829170171c01070001a0601b018293e410700006358290141713c1070001a06029014480b01070001a6a81801829014107000020681e0182905c1070001a94418018290141070001a060890a4170400d70004006818018290fc1070001a060060a405040a070001a018290144f0418770001a078010640505c107
  | 7, 7, 9 => 0x1a06043018190141070001a018051208c13c1070001a01a550141713c107000150692d018190141770001a06006064860141070001a0181905c4f0400d700018018190d4051c01070001a06006454f505c107000010a40505c700409170001a060060a65405c1070001a060010a4350400d70001a060060a43f1e0107000b506818018172301070001a0180106435014107000000081a060060a40060001a060060a417042537
  | 7, 7, 10 => 0xa0681806c050b01070001506818018291bc0570001a060060148c0400e70001a060014540505c1070000a0681846c06014107000230081a060290b01070001a0603c018052301070001a060e6018290141070001506818018293d41770001a1e82905c4413c1070025606818018290141770001a060010a4170400970001a060810640505c1070001a06c7a0a40513c10700002068180041905c1070001a06007018170400d7
  | 7, 7, 11 => 0x305018018290141070000a06818018054801070001a060062a4290d41070025706818018290141070001a0607a0a40505c1070001a06006064171d01070000a068180185701410700000068010643f05c1060001a090060a4350141070001a06006178171101070000a0681805c440b010700015068010640505c1070013b018290fc171c01070001a43419014170b01070001406818018191101070001a0601b0185e014107
  | 7, 7, 12 => 0x150681801829014e370001a060064543f05c107000180180505d481c01070001a0602905c2f0400d7000ab068180182905c1070001406818204290141070001a060060a4350145370001a01819014170bc1070001a078060a4171101070000206818018352301070001a0781b018290141070001a0600105c8c0400d70001a01819014176e01070001a0182905d9213c107000b5068060a41713c10700014068060a44f0400d7
  | 7, 7, 13 => 0x1a0182949c0513c1070001a0601b004190141070001a3041e1740505c1070001822429014171c01070001a4b4810640505c1070001a018290144f0400e70001a0f0060a40513c1070001406818018291d010700002068180190c05d0b70001a0600638c8c0400d70001a060069602905c1070001a060060a6041101070001a0605e014170b01070001a060060a41d05c1070001a060011300505c1070001406818064050b0107
  | 7, 7, 14 => 0x2068060a43513c1070001a01c060040505c1070025a068180180505c1070018e06818018290141070000a06818018600d41070001a060060a54f0141070001a060010a4860141070001a0042905c4f0400d700018004290d4051c01070001a060060a4059641070001a060061303f05c1070001a07829014170b01070001a060ff0a4640141070001a06001064171101070001a0602911c3f0b01070001801829340171c00d7
  | 7, 7, 15 => 0x15068187b02901417700002068183045d05c1070001a061170a4350141070001a060060a435040ef70000206818018290407370001a0601b018190fc1070010e068180040505c1070001a43c060640505c9170001a0601b018291941070001a01829014179756c70001a06043004290141070001a0625c01829014107000060640505c4f1c01070001a061120a4350146a70001a0600696c290141070001a0600601417230537
  | 7, 8, 0 => 0x1a060010a4171d01070025f068180180505c1070001a060069780505c10706818018010a4e30400d80001a060060648d05c10700003068010640505c1070001406818004291101070001a0182938c4f0400d70001a060060d444230107
  | 8, 0, 0 => 0x1a060010a40505c102460000001a0602905c440b0107000000681806c290142c041c000693b060010a40505c1080000a068180180532c170420000681835c060a4170400d80001a060060a435190050420000001a0601b018291101070001a060060a40505d980420000281a060060141716c1080001a06112018290fc170420000501a060060a40504091800018018290143a05c700420000501a4ec18018290141080001a06029014172302c0420000281a060060040505c108
  | 8, 0, 1 => 0x1a4b4180182905c100360000001a06006180290d41070001a0601b0182915c05042000068185b4060640505c1080001a060060a4350141042e00006818984060a40505c1080001a43c18018f001417042000060060a40505c700400d80001a060060a43f05c102460000693b060060a43f05c1080001a060060a40566c17042000060060a40505c2c1c01080001a060064d4290141704200006a60060060a4170400d80000c06818018290fc170420000001a060060a457014107
  | 8, 0, 2 => 0x2068180182905c4404200006818018290141716c108000020681806c060a4050420000552906818018290141780001506818018290143f05e000000ba0681801829014107000000281a0600605c10035c0006818018190141713c1080001a9881801829014170420000001a060060a4170981070001a0600623829014170420002ac1a060060a40505c1080001a060060a40505e4b04200006818018290d4050407380000a068180181901417042000060d701829014171c0108
  | 8, 0, 3 => 0x681801829014c0041c0006818018293d41713c1080000a0681800429014170420004b41801829014171c01080001a019150a40505c4f042000068180193a0a40505c1080001a060060a40505e5d0420000081a06029014170b01080000a069360600601417042000068060a40505c4f0410b80001a060060a40505c1014e0000501a060060a40513c108000000ac1a060060a417041c000541a060060a40505c8c80001a060060a40505c1098e000000150081a060060a4177
  | 8, 0, 4 => 0x1a06029014171102c04200012c02068180182905c1080000a068180180505c101aa0000681801a1c0a40505c1080013106818018290d4050420000281a060060a43f05c1080001406818018290146c04200006818004290141713c1080001a061120a40505c101aa0000081a061120182905c1080001a060060a40505e2604200000015068180182905c447000000541a0601b01829015c000281a060063400505c1080001a0601b01829014440420000281a060061740505c108
  | 8, 0, 5 => 0x1a061120182905c440420000001a00429014170409170001a0601b448060a40504200006818004290146c05c10800131068180180505c8c0420002ac15068180182905c10800000068180182931817041c0006936060060a4cf05c1080001a060060a40505e140420000001a060060a45c05c107000940681844829014170420000281a060060143a05c1080001a060060a43f05c4f0420002101a060060a40505c1080015706818018290141704200000015068180a40505c2c7
  | 8, 0, 6 => 0x68180180505d48041c000281a06006014170b0108001c40681801829014170420004c41a018290141713c1080001a1e8060a40505c4f0420000681844829014170b01080001a43c18018190141704200006818018299940505c1080001a060060e4290141704200006818018600a435014108000000693b018290fc17041c000081a060060a4170409180001a6f018018290141704200006818018290166405c108000020693b060060a4170420000001a0600606435014107
  | 8, 0, 7 => 0x1a00681801829014170420000001a060060a4d005c0d70001a06006430293f8170420000001a060890a40505c1070001a4ec180182905c4404200006818018290144813c1080001a4ec1806c060a405042000068180190c0640505c108000140690f060060a4050420000281a06006014170400d80001a060d501829014170420000081a060060a4170400980001a060060a40505c1018a000068180182905c1042c0d80011f0541a060060a40505e000068180182901417098108
  | 8, 0, 8 => 0x1a4ec180a40505c2c0420000501a06006430290141080001a0600699829014170420000001a060070180505c1070002b06818018290141704200006818018010640505c1080000a0681835c06014170420000001a018190141713c1070001a060c101819014170420000001a060010a435014107000000501a060060148c041c000540206818018290141780001a060060a41711010246000068180186001417230108001b20281a06006014170420000681806c060a405040918
  | 8, 0, 9 => 0x1801829014171c01042e0000541a060060a40505c44800000068180a40505c2f041c000541a060060a5560141780001a0600628829014170420000001a06001014172301070001406818018010a40504200000014068060a40513c1070001406818304060a40504200006806180290141713c1080001506818760060a40505e0000001a060060a4350fc1070001a43c1800429014170420000541a060060a435014108000230501a060060a405042000068180a40505c2c040918
  | 8, 0, 10 => 0x2068180182905c4f04200006818304061740505c1080001a060060a40505e68042000068180190c0a43f05c1080000a0692d06006014170420000001a004290141713c1070001a060c1004290141704200006818018290141704267800000068180183f05c8c041c00068189381b0182901410800015068180180505c8c0420000001a018293d41713c1070001a060060a40505dc9042000068180050c0a40505c1080001a060060a40505e3a0420000690f060060a43f05c108
  | 8, 0, 11 => 0xa0681806c060a4050420006c81a060060a40505c1080001a060060a417110740420002e8150681801829014108001310690f018290141704200006818484060a40505c1080001a06006004290fc17042000068181ec060a40505c10800000068060a43f05c4f041c0006818304060a43f05c1080001506818448060a40505e00006818018290141704213800015068060a40505c4f0420004c41a060060a4170400d80019d0281a06006014170420000001a0600f0182905c107
  | 8, 0, 12 => 0x1a06006014172323204200006a60060060a40505c1080001a061c10182905c10036000068185e4060a40505c1080000a068180a40505c2c0420007e802068180182905c10800014068180182906405042000068180182905c4413c1080001a0601b018290144f0420000001a06006064170400d70000206818018291b0170420008e41a060060a40505c1080001a060060a5de014170420000281a060060a4171101080001a0600612829014170420000681801829014179a4108
  | 8, 0, 13 => 0x68180f0060a405041c0006818004290640505c1080001a0601b018290146c0420000001a018290144813c1070001a0626a01829014170420002101a060010a40505c1080001a4d8180181901417042000068180a40505c2c13c108000002d41a060060a417041c008741a060060a40505c108000000501a060060a410035c000541a060060a40505c9180001a060061802905c100360004c41a018010a40505c1080001a060060a40505de60420000541a4ec1801829014178
  | 8, 0, 14 => 0x19d06818018290141704200006818018290d4052301080001a060290146c05c2c04200006818018290643f05c10800000060060640505c70041c009ac1a060060a40505c108000000081a060060a435041c000001a060010a4170400d700000068060041901417041c004a41a060060a4350141080001a06006064d0014170420000501a4d818018290141080001a018290141713d4e0420000001a060060a52701410700000068180182901410039c000681835c061802905c108
  | 8, 0, 15 => 0x1a4d81800429014170420004a41a06006014172301080001a060293700505c2c0420000600618029014171c0108000020690f060060a41704200006818018190143a05c1080001a060060143f05c8c04200006818018290d4052b01080001a0611201829234170420000001a060060a43801410700015068180182905c10036000068060a4f50141713c108000140681801829340050420000501a060060a45d01410800000068180182938c10035c000681801819014170406a8
  | 8, 1, 0 => 0x1a4d818018290fc170420000281a06006014170410b800002068180190c0a4170420000501a060060a4050e81080001a0600f01829014170420000681801829014170405580000006818018290d444041c000001a060060a4054581070001a3041e018290141704200006818018630a40505c1080009406818018190141704200006818354010a40505c1080000006818018290141714dc00000020681801817230107000140681801829014101aa000068180042901417040628
  | 8, 1, 1 => 0x1a01829014172304f04200006818018810a40505c1080001a060010a40505c101aa0000081a060060042905c108000000681844829014171a9c000001a060290d4050b01070001a43c180182905c4404200000002068060a41713c1070000206818304060a4170420000690f0601b0182901410800000060010a40505c70041c004a41a018290141713c1080000008c1a060060a405041c00068060a4050fc1713c1080001a060010a4d00141704200006818004291740505c108
  | 8, 1, 2 => 0x1a060060a40505cd104200000018018290fc171c01070001a060060640505c100360000001a060060a4cf05c10700015060060a40505c7004200006818004290143a05c1080001a060060a40505dac04200006818019150141713c1080000006818018171108c041c000001a061170a40505c10700000068180182905c103bdc0006818018293403f05c108000000681806c060148c041c000681801819014170b01080001a060060a45d0fc170420000540a0681801829014178
  | 8, 1, 3 => 0x1a060c106c060a405042000000ab0541a060060a4177001a8068180182901417042000068180182905c102445980001a060010a4051d8170420000001a0600505c8c0b01070001406818018290142c0420002501a060010a40505c1080001a061ff018290141704200006818018290fc170406a800000068061282901417041c00068180190c0a4171101080001506818018290141713e0000681806c06430290141080001a43c180a40505c2c0420007701a060060a40505c108
  | 8, 1, 4 => 0x1506818018290146c05e0000001a060061806c05c1070009406818018290fc170420000081a060060a4cd05c10800000068180182901410151c00068183fcd7018290141080001a06006288290fc170420000681843029014170b010800000068180182901436041c0006818018010a4171101080001a0601b018010a4050420000001a0182905c4413c1070001406818018290141003600006818304060a4171101080001a060d701819014170420000001a06c060a40513c107
  | 8, 1, 5 => 0x1a0600601417230109b60000681801829014171a410800000068010a41901417041c000081a060060a4350141080001a060010a40505c100360000001a060061680505c1070001a060060a40505e080420000691d060060a4350141080001a060010a40505c2c0420000501a060d7018290141080001a060060a4059b0170420000001a0a40505c2c13c1070000006818018f001417041c000681830429014170b01080001a4341801829014170420000001a060064dc29014107
  | 8, 1, 6 => 0x2068180180505c8c0420009bc1a060060a40505c1080001a0613a0a40505c2c0420000681801829014177d01080013106818018290141714e00006818018a90a40505c10800129068180182905c100360000681835c010a40505c1080001a4b418018190141704200006936060061780505c1080001a06006454290141704200006a6e060060a40505c1080000206818018290641704200006818018290fc170b01080001a0601b0182901410152000068060a40505c4f6e0108
  | 8, 1, 7 => 0x2068060a40505c4f0420000281a060061800505c10800000068183942901417041c000081a060060a4170981080001a060060a4059c0170420000081a4d8180182905c10800000068180182953405041c000681801829064171101080001a0601b018290640504200006818824060a40505c10800000069360042901417041c000501a4b41801829014108000000541a060060a435015c000681835c060a43f05c1080001a061790042901417042000068180182905c8c0400d8
  | 8, 1, 8 => 0x18018290143f05c700420000081a060060a45d05c1080001a4b41800429014170420000681801829014170421f80001a060290640505c2c04200000015068180180505c8c70001a06006014171108c042000068180182901417040ef8000000681806c060a410035c000001a060060141716c10700000068180f0010a405041c000001a060d70a43a05c1070001a060064300505c1042e0004c41a061170a40505c108000150690f060060a40505e000068180180505c8c520108
  | 8, 1, 9 => 0xab0541a060060a40505e0000001a06022018290141070001a4b418018290fc170420000000a068180040505c10700000068180182911c05041c0006936060060a4171101080001a4d81806c060a4050420000081a060060a4170406a800000068064540505c4f041c00060060a40505c8c1c010800000068180a4170b010035c000541a060060a4059101780001a06112018290d4050420000541a06006430290141780001a06029014178502c0420000081a060060a4d005c108
  | 8, 1, 10 => 0x1a0606300429014170420000693606029014170b01080001a060060a646014170420000681806c060a45d014108000150281a0600601417042000068184480601417230108000002e8150681801829015c000081a060060a43a05c1080000006818018291f017041c000541a06006004290141780001a0607a018290141704200000015068060a40505c4f70001a0600637429014170420000541a060c1018290141780001a01829014171104f042000069af0601b01829014108
  | 8, 1, 11 => 0x6818018bc01417041c00068180a45d014170b01080001a060060a43501410246000068180182905c440406a8002720501a060060a4050420000681806c22018290141080001a0601b01829014101aa000068060a40505c4f5001080001a4ec18018290d405042000000180182905c441c0107000000601b0182901470041c000681801829340171101080001a060060a45d05c440420000681806c060a4d00141080001a060069c429014170420000000a068180183f05c107
  | 8, 1, 12 => 0x1a060060141723010246000068181e8290141713c1080001a9cc1801829014170420002501a060060a4171101080001a4ec180180505c8c0420002501a0601b018290141080001a06029014170b0101aa0000081a060060a4170b01080001a061c10182901417042000000180a40505c2c1c0107000004001a060060a417041c000681806c060a4050e81080001a448060a40505c4f0420000001a060ff018290141070000006818018293f817041c00068180a4d0014170b0108
  | 8, 1, 13 => 0x1a4ec060a40505c4f0420000541a060060a419014178000020681835c060a4170420000001a060060a46f0141070001a060062a4190141704200006818078060a40505c10800094068180a40505c2c0420000001a060060a4f505c107001570541a060060a40505e0008e402068180182905c1080001a060ff06c060a4050420000001a4b4060640505c107000150681801a1c0a40505e0004cc1a060060a40505c1080001a060290143a05c2c0420000081a060060a4170400d8
  | 8, 1, 14 => 0x1a06029014170b0100360000681835c1b018290141080001a060010a40505c1042e00006a76060060a40505c1080001a06029014170b01084e00006a37060060a40505c1080010f0609801829014170420009d41a060060a40505c1080001a060060a40505e7404200000015068180182905c0d7000000681801829014e3041c000681806c060a4050400d80001a060060a4171102c042000068060a40505c4f0409180001a0601b018290142c0420000501a060060a4050410b8
  | 8, 1, 15 => 0x1a060060a4350144f0420000281a060060143f05c108001a00541a060060a40505e00006818448060a4170400d8002400681801829014170420000681835c29014170b01080001a060060a43f05c1042e0009e01a060060a40505c1080001a0601b01829014af0420000081a4b4180182905c108000402501a060060a4050420000281a060060a4350141080013106818018291f0170420000541a4d818018290141780001a060060a677014170420000681835c060a417110108
  | 8, 2, 0 => 0x1a060069181901417042000068060a40505c4f0416c800000068180182901448041c000001a0600601417134107000150681801829014171aa00000c1a060060a40505c1080001a060063c429014170420004c41a060060640505c1080000a068180180505c8c04200000015060060a40505c7070001a0627a0182901417042000060060a40505c441c0108002790501a060060a4050420000281a060062c80505c1080001506818018293400505e0000541a060060a45d014178
  | 8, 2, 1 => 0x1a0627b0182901417042000000230081a060060a41070001a060060a4170409103600a06818018010a40505c109000152501a060060a40505e0000281a018290141713c1080001a060060a6700fc170420000693b060060a4170400d8000020681803c060a417042000068180182901417041e480001a060060a55a014170420000541a060060a4050e81780001a06006014172304f0420000692d060060a4171101080001a4b41806c060a405042000100140681801829014108
  | 8, 2, 2 => 0x1a060060a4059f41704200006818018290141759010800000068180185e01417041c000000a06818014170b0107000000501a0600606405041c004c41a060010a40505c1080001a0600618019014170420000001a1e8290141713c1070001a060060a4f50141704200006818004295e00505c1080001a9f01801829014170420000690f018290141704091800018448060a40505c700420000000a06818018171101070001a4b4180a40505c2c0420000000a0681806c06014107
  | 8, 2, 3 => 0x1a060060a40505d68042000060060a40505c700409180001a060062c829014170420000001a060010640505c1070013b060060a40505c700420000680600429014170409180027e0501a060060a405042000068060a4051b01713c10800188068060a40505c4f0420006a002068180182905c1080013106818018290fc170420000501a0600618029014108000150681801829014170360000001a078060a40505c10700000068180182911c3f041c000541a060060a40505c2c8
  | 8, 2, 4 => 0x1a06006180290fc1704200008c1a060060a4350141080021d0541a060060a40505e0000081a060060a4170410b80001a06006430290d4050420000001a060064300505d0b7000000501a060010a405041c000001a060060d4052301070000006818018190fc17041c0006818004600a40505c108000150681801819014170420000001a060060a46505c1070001a060069fc29014170420000690f060060a4350141080001a060060a4350e0050420000541a060d701829014178
  | 8, 2, 5 => 0x1aa00180182901417042000068180190c01417230108000150692d060060a40505e0000281a06006014170409c80001a060060a41713c100360000001a060c11740505c107000000681801829014101cdc0006818018010a43501410800000068060a4350144f041c0006818304060a4350141080000a068180182905c1003600006818018890a40505c108000184480635829014170420000001406818018290fc1070001a43c180180505c8c042000054140681801829014108
  | 8, 2, 6 => 0x1a060060a40505c2f0420000681801829014176e01080001a060060040505c8c042000000150281a060060141770001a060060a681014170420000281a06006014171101080000006806014172304f041c00068183040601417230108000230081a060060a4050420000001a060010a43f05c1070001a060060a4171101042e00000c1a060060640505c108000150681800429014170420000690d06029014170b01080001a0601b018290141042e0000690f018290141713c108
  | 8, 2, 7 => 0x1a43c18018290141724600047c1a060060a40505c108000004c41a0042901417041c00060060a40505c4f1c0108000000301a060060a417041c000681801829014170426d80001a018010a40505c4f042000068c1018290141713c1080000a0681801c06014170420000692d060810a40505c1080001a4501801829014170420000001a060060a4350e81070001a06029014170b01042e0000541a060060a43f05c1080001a0190c0a40505c4f042000068180a40505c2c1a4108
  | 8, 2, 8 => 0x400681806c060a4050420000681801829014170409c800129068180181901417042000060060a4051b0171c01080000006818018290d410035c0006818018190143f05c108000000001a0041901417041800068060a40505e5d13c1080001a060060a4190d405042000068188441b018290141080001a060060a417110103be00012c0a068180180505c108002820681801829014170420000001a060060a4051e01070000a068184480601417042000000400681801829014107
  | 8, 2, 9 => 0x1a4d818018290d405042000068180182986c350141080001406818018290143f0420000281a06006014170409180001a43c180182905c100360004c41a060060a41711010800000068180191501417041c000281a4ec180180505c1080001a060060a40505d480420004c41a0601b018290141080001a0601b018290147804200006818a0c060a40505c10800000068180182905c10025c000690f060060a4c605c108000000081a0600606417041c0006818760060a40505c108
  | 8, 2, 10 => 0x1430681801829014170420000001a06006064171101070001a060060a435340050420000001a0601b018190141070001a060c101829170170420000681801829174350141080001a060070182901417042000068060a4190141713c1080001a060064302905c10036000069120184a0a40505c10800000068180184c01417041c004c41a06029014170b01080001406818018290148c0420000001a0600605c8c0400d70000206818018600a417042000068189ec060a43f05c108
  | 8, 2, 11 => 0x68182042901417041c0000002068180042905c107000000681810c060a405041c0006818018290d4050406a80001a060060a40505c106b600006818018010a4170400d80001a43c1822429014170420000001a060060a48601410700000068060a41713c10035c0006818304060a4170400d800000060060a43501470041c00068180188e0a4170400d8001290681800429014170420000693606006014172301080001a060010a4050fc170420000541a060060a40505d0b8
  | 8, 2, 12 => 0x1a061120185a0141704200006936018290141713c1080001a06029014170b13904200005402068180182905c1080001a060063400505c8c04200043c1801829014171c01080012906818018290fc1704200012c1a060060a40505c10800000068180182905c74041c0000014068180182911010700000068180640505c2c041c0006818018600a4171101080001a060010a40505c8c0420000681806c0618029014108000004381a0600601417041c000692d060060a49b05c108
  | 8, 2, 13 => 0x1a060ff018290d4050420000681801829a100505c1080001a018293400505c4f042000068060a45d0141713c1080001a060060143a05c8c0420000001a060010a417110107000000681806c010a405041c000600643029014171c01080001a06029014170b1da0420000301a060060a40505c1080001a0600601417230101aa00000014068180a4050b01070009406818018290d4050420000681818029014170b01080001a060060a43f05c8c042000000180180505c8c1c0107
  | 8, 2, 14 => 0xa068180180505c4f042000068060a4050e81713c1080001a0600645c29014170420000001a060060a48d05c107002420281a060060141704200006818448060a40505c6a80001a060060a4350142c0420000001a0601b018290fc10700015068180182905c44042000068060a40505c4f0406a8000150681806c060a4050420000001a43c060a40505c91700018018010a40505c700420002501a060060141723010800000018290141713c70041c00060c101829014171c0108
  | 8, 2, 15 => 0x68180182905c10165c00068180180505c8c0b01080001a060060a40505c10a1600006818018290d46f014108000154c41a060060a40505e0002501a018290141713c1080001a060010a40505c2f042000068180180505c8c9a01080001a060060a41905c100360000001a060290fc170b01070001a060060a40505c100260000541a06029014170b010800002068180181901417042000068180186e0a40505c10800000068180a40505c69041c000081a060063c42905c108
  | 8, 3, 0 => 0x1a4ec183942901417042000068060a40505c4f0400d80001a4d8180182905c100360000681835c0601417230108000000541a060060640505dc00068060a40505c2c13c10800000068180182926c17041c000681801819014171101080001a060060a405300101aa00006818294060a40505c10800278068180a40505c2c0420000281a060060146c05c10800131068180184c014170420000681801a860a40505c1080001a0600601417230100360000681835c060a435014108
  | 8, 3, 1 => 0x1a060060a4d005c100360000681801829014171d01080001a060060a45d05c100360000001a060064d42905c1070001a4b418018290d405042000000150501a060060a4057000140681801829014440420006a41a060060a40505c10800018018290640505c700420000541a06006180290141780001a060067bc290d405042000068185b4060a40505c108000020681800429014170420000681801829014170416c80001a018010a4190141704201a0600600429014170400d9
  | 8, 3, 2 => 0x1a060010a40505c4404200006a88060060a40505c10800000068181e82901417041c000001a060060a4171e41070001a060060a417111640420004a41a060060a46505c10800002068180182905c8c0420000000a06818018350141070028706818018290141704200006818448060640505c1080001a060060a4170406a0360009081a060060a40505c1080002b068180182905c10036000000180182905c700400d70000206818018290fc17042000068d7018290141713c108
  | 8, 3, 3 => 0x1a0603c018010a4050420004a41a060060a4171101080001a060d7018290e8170420000001506818018290fc177001290681806c060a4050420000681806c060a4050fc1080001a0600639429014170420002501a060060a4170400d8000000681801829014ac041c000281a43c180180505c1080001406818448060a405042000000ab068180182905c10700136060060a40505c7004200006936018010a40505c108000000541a060010a40505dc000692d0600601417230108
  | 8, 3, 4 => 0x1a060060a4171128a042000068180a4050fc170b01080001a060060640505c102460007e81a060060a40505c1080001a4ec18018bc014170420000281a060064300505c1080001a060060a4171108c0420000693b060060640505c1080001a0601b018290148c042000060060a4d0014171c01080001a4b4060a40505c4f04200006a89060060a40505c10800018018291740505c70042000000020681806c060a41070018806818018290141704200000003068180180505c107
  | 8, 3, 5 => 0xa068060141713c107000000081a0602905c2c041c000281a060c10180505c1080001a060060a4dc01417042000068180182905c2c0400d80001801829014171c0101aa0000001a06006015162301070001a0611200429014170420004a41a06029014170b0108
  | 9, 0, 0 => 0x2501a060060a40505c10806818018290143a05c1080681801829014170406a80001801829014171c010706818018293400505c10806818018291740505c10806936060060a40505c1080001a060060a4170400d706818018290640505c10806818018010a40505c1080001a018290141713c10706818304060a40505c108068180190c0a40505c1080001a06006014172301070690f060060a40505c1080001a060060a435014107
  | 9, 0, 1 => 0x2068180182905c1074a41a060060a40505c10806818018290143f05c1080001a060060a43f05c1070541a060060a40505c1080001a060010a40505c10700014068180182901410706818018600a40505c1080001a060060640505c1074c41a060060a40505c1080681801829014170410b80000a068180180505c1070692d060060a40505c1080681835c060a40505c1080681801829014170400d80681801829014170b0108
  | 9, 0, 2 => 0x6818018290146c05c10806818018290141713c1080281a060060a40505c1080681801829014170409180693b060060a40505c10806818448060a40505c1080001506818018290141770681801829014171101080081a060060a40505c1080001a06029014170b01070001a060060a4171101070001a0601b01829014107068180182901417230108
  | 10, 0, 0 => 0x1a060060a40505c107
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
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
  | 0, 0 => 0x3c00000000ffff000000003f87e000fffc0000007fff807fe03c00fc7879e33c3c3c3c333f0f19c07f800000000000000000000003c00000000ffffffffff003f8001f8f0f3c67ffffffffffe1e33f00000000000000000003ff001c07fbf3efdc000000000000000
  | 0, 1 => 0x3f0000000ffff000000fc3c0701c6cccb35000000000000000000fc7879e30000000000000000007e0000001fffffffffff8780e03fd99966a00000000000000001e00ff03f87fffffffff801ffc00fc7879e30000000000000001c071b332cd4000000000000000
  | 0, 2 => 0xe038d99966accccccccaae33357e1ffffffff80000000007fe03c00000000003fffffffffffffffc071b332cd5ffffffffffc666ae03fd99966affffccccaaff3f5001f8000000000000000000000000000000003fffffffffc00fc1ffffffffffe000000000000000
  | 0, 3 => 0x3f0000000fcfc000000fc3f07fe000000007f800000007fffc000fc7ff9e300003fc00000001fc07f8000001fffffffffffe7e0fc38dfffe6accccffffaafff37800000000007fffffffff8000000f000000003fc0000000000fe1ffffc000001fffe000001ffff0
  | 0, 4 => 0x3f0000000ffffffffff000007fe070f0c39800000000001e1cfff03ffffffc0003fffffc0f0fff87f8000001f9f8000001fffe0e03fdf9f7eeffffffffffff3f77e1c600000066660000007ff9800ffc0000003fffc000003f0fe000003f00fc1f9f9f9f9dc007ee
  | 0, 5 => 0x3fffffffffffffffffff003ff801f80000007e780000007e1f8000007f80003f003fc000000fde07ffc000ffffffe0001fe007f0003f1e1e78cffffffffff00000701fecccb357fffffffffff9fa80f007f81fc3fc03fc03c000ffe00000000001f800000000007e0
  | 0, 6 => 0xe03fc000000ffff000000ff3f00fe393334ca80000000000e665780ff7e7dfbbf3f3f3f3bbfcfddf8718000001ffffffffffffe60fc38c000000ffff000000fff3000000fff00000007fff807e003c00007e01f83fc03fc03c000fdc007e0000001ffe0000001f87e0
  | 0, 7 => 0x3f0000000f0f0000000fc3c0001f80000007fff800000000003f0e366659abffffffffffffcd5f871b332cd59999999955ffe6afc3fc0000000000000000ffc0000000f0f00000007878007e00300ffc0000003ffc0000003f0fe000003f00fc1f801f801c0007ee
  | 0, 8 => 0xe03fd99966afcfcccccaaff3f5001f8fff3f60000000000000003ff03ffffffc00000000000f0ffff81c3c30e61e1e1e1e6607873e038c000000ffff000000e3330001f80000007fff8000007e1f83f0ffffffffc0003ffffffff01ff871bfffcd5ffffffffffffe6f
  | 0, 9 => 0x1ffffff0000ffffff0000781e07f0f0398787f87819fe01f3f0ffffffffc03ffffffffff01e07800000001fe01fe01e0007f003ff1ffe7fcfffffffffffc3fffffff00000000000000007fe00000007f81f83f003fc038000fdfc071bffffff9999ffffffc666f
  | 0, 10 => 0x1fe0660cc00ff00a000337801c0f0f3c478607878647e1e33f0007ffe000000000000000001f871bfffcd4000000000000000ffffe0000000000000000000007ffffff03f8000000000000000000007f81f833003fc028000cde007e3fc0cc1f9e1fe0141f87ef
  | 0, 11 => 0x3fde1e7eefffff0f0fffc3f601e00ff00007f807f8000001ffc00007f800000003fc00000001e00003c3cf01e001e1e181f878cfc3fe01f80f0000000000ffc0001e00ff03f800007f800000003c00fc0000000000000000000000007e3ffcfd9f9f9ffffddf87ef
  | 0, 12 => 0x3f1ffe7fcfcf0fff0fcfc3f780000f003c078007800607e1e3000fc7879e33c3c3c3c33000001c0003f3e0000001f9f801fe00efffffffffff0000000000ffc007e0000000000000000000000003f0ff7879e33f3f3c3c333fffd807fe3ffcff9ffe1ffe1f9f87ff
  | 0, 13 => 0xe03fc000000fcfc000000ff3f000000fff00000007ff8007e003c00e07ff99a33303ffc2a3f0cde00003c00f01e001e001800078c03c01fe07f00000ffff0000007fe000fffc0000000000000000000fff8000003fffc00000000fe1c07fbf3efdde1e1e1e199f878c
  | 0, 14 => 0x3f1ffe7ecfcf0fff0ecfc3f78000000000000000000007e00000f000000000000000000000001ff81c0000001e1e00000007870e03fdf9f7ee00000000000000001e00f003c07f807f8078001ff3fffffffe000000000000000001ffffffffffe0000000001fffff
  | 0, 15 => 0x3f00000000000000000000007e1c6f0f30466667878447ff9b000fc7801e03c3c3c3c333f0f18007e0000001e1e1e1e199f8780fc000000000ffff000000ffc007e000ffffff80007fffffffe03fff03ffffffc3c3ffffffc0f0fe078e400032a66660000aa00190
  | 1, 0 => 0xfc001fe00000000ffff00ffc07f01c6fcfb3566667e7e557f99bbffff80000000003fffffc0001ff8000000001ffffffffffff80000001fe07e0ffffffffff003f780000ff03307e007f8050001fbff0007f800000003fc0003ff01ff87f8000001fffe000001fffe0
  | 1, 1 => 0x3c03ffffff0303ffffff0000f81ff8fff3fe7f807f8078001ffc00fc7879e300003c3c003f0019f87fc03f01e01fe01fe1fff800003f1e00780ffffff00f0fc3c60fe01030408fffffffffffffffff0007ffe0000000000003ff001f87fbffffdc0001fffe01ff80f
  | 1, 2 => 0x3f0000000ffff000000ffff800000fc03f07fffffffff801fb800007ffffffffffffffffffffff8003fff001ffffffffffff80ffc3ffffffff00ff00ff0fffc0781fff0003ff80007fff807fe03fffff800000000000000000000007fe3ffcff8000000000000000
  | 1, 3 => 0xfc38dfffe6a0000000000000007fe07030c09800780078181e047ffff8000003fffc00000000fe007803fc0fe0000000000000000003f1e00780f0f0f000c0fc3c6001f8cc03307ff87f80787e1fa80f007f80003fc03fc03c000ffe00000000001fffe00000000000
  | 1, 4 => 0xfc3fdfff800fcfcffff00ffff781fff00ffffffff807fff801fc3f0fc0000003c3c0000003fff000000000000000000000000000000000000000f000000000fc3c001ff8ff03f87ff87f80787e1ffc00006601983f00330028000fd5f871b332cd4000000000000000
  | 1, 5 => 0x381e1e608c0c0f0f088fc306001f8fcf3f67ff87ff87e7e1fbb80ff000000333300000038ccc03f8040c1022060606062201811003f1e1e78cfffffffffffffff80000ff03f07f807f8078001fbc0ffc7879e33ffc3c3c333f0ff8007fffc001e01fffe001e0000f
  | 1, 6 => 0x3c00000000ff00ff00f0003ff801f8f0f3c600000000007e0003ff0387861cffffffffffffffffc07fbf3e001f9f9f9f801fe7eeffc00000000ffff000000ffff800000ff000000007fff8000003c0f007f81983fc03fc028000ffe007e3ffcfd99801fe01400066f
  | 1, 7 => 0x3c01fe0000ffffffff00003ff80000f0f00078007878007e1e33f0fc7879e300000000003ff00007803c00f01fe01e00180007fc003f01e1873f0f00f0f33fc3c1f01c6cccb357fffffffffffffff80e366659ab33333332abfccd5c071b332cd5e1e1e1e199c0608
  | 1, 8 => 0xfc000000000fc00000000ffff0001f8f0f3c678780000007e1e000f007f80003fffffffffc00fffc07f8000001f9f9f9f9ddfe7e0003f1f9e7ec00000000000000001e00f000007f80780000001ff3ff007ffffc3fc03ffffc3ffffff871bfffcd59999999955c666a
  | 1, 9 => 0x3f1e1e000f0f0f0f000fc3c600000fc03f07e007e0070001fb800007801e03fc03fc03c000f180780003f01ffe0001fe1e007f000001e00780f0f0f0f0cc003c67e1fefffff7000000000000000000ffffffffc03fffffffc0001fc07f8000000000000000000000
  | 1, 10 => 0xfc3f1ffff8cf0f0ffffccfffc78000000000000007fff80000003f0fc7879e33c3c3c3c333fff19fff18000001ff98000001ffff003c01e00780fffff0f0cc003fe0fe01ffffff8181ffffff80607ff003800600c003c003c0c0f001fffffffffffe1e1e1e199f878c
  | 1, 11 => 0x3f1f9e7ecfcf0fcf0ecfc3f7001f8f0f3c6078787879981e1cc0f007ff9fc3fc03ffc3c3f0ffe07fffc3cfffffffe1e1fff87fc003fc0007eefcfc0000ee003f07e007f00fc1f807f807e181fe3000fc7e79fb3ffc3ffc3f3f0ffff87f80000019998000001ffe60
  | 1, 12 => 0x3c01fe00000000ff00000000780000ff033066667fffd50019bff00078780000003c3c003ff01807803fc0001fe00000000007f0e03fdf9f7eeccccccccaae333501e393334ca99999999aa80065400fc7e01f83f3c3f00383f0fdc007e3c3cf19e00000000000780
  | 1, 13 => 0xffc0e1e1873000000000000000001f8fff3f60000000000000003f0007e7c0000003f3f003ff01c3f8040c1023fffffffffe01811ffc01fffff000000000000000000000ff03f07e7e7ffff7001fbff0ff807fffc03fc03ffffff001f8003fff001fffe0001fe007f0
  | 1, 14 => 0x3c73ffffff3333ffffff000cf81e00ff03f8007f807f87ffe00000fc7ffffffc3c3fffffff0f1ff8718000001f998000001fffe0003f1ffe7ecfffffffffffc3f781ffffffc007fffffff80001ffc000078780000003fffc03f001807803fc0fe1fe00000000007f0
  | 1, 15 => 0xfc3fdffffeefcfcffffeeffff7801f8f0f3c67800780060001e33f0000001ffc00000003ffff001f871bff2cd59999ff9955ffe6ffc38dfe0660ccccff00a0fff37801f8fcf3f67e007e0070001fb800fc7879823c3c3c3c223f0f19ff8000000000000000001ff800
  | 2, 0 => 0x3f1f9e7ec00000000000000000000ffffffffff8000007fffc000007e79f83f003f3c383f0fddf8003fff0000001fffe000000f003f1f9e7ecff00ff00f0003357e1c6cccb3566666666557199abf0ff7e7dfbbf3f3f3f3bbfffddff81c3c30e7fffffffffe07873
  | 2, 1 => 0xfffffffffffffff000000ffff87e1ff00fc07ffffffffffffe003ffff8001ffffffc0003fffffe1ffffffffffffe01fe01e0007ff03c01fe07f000000000000000001e00ff03f87fff800000001fc000007e01f83300330028000cd5ff81c003026061e001e2607810
  | 2, 2 => 0xfc0000000000000ffff00ffc007e1ffccff37e67fe67fd7fff9a80f007fffffffc03fffffc00ffffffffc3c001ffffe1e001ffffcfc3fe000000ccff000000fff307ffffffffff80007fff807fe03c00fc7879e33ffffffffffffffe00003300cc1fe01fe01e0007ff
  | 2, 3 => 0xffffe000000fffffffffffffff801f8ffffc678787fffe67e1e3ffffffe7dfbbfffff3f3bbffffc00000000001fffffffffe0000fe038dff966accccffffaae3337f01fefcfbf77ffffffffff199ab80e30000003fffc000003fffe1f871b33fcd5999999ff55ffe6a
  | 2, 4 => 0x1980660ff00ff00f000335701fef0f3c67ffff878667f9fb07f00999a6540c0ccccd540302a007e3c3cf19e1e1e1e199ffffffc38dfffe6ac0c0f0f088fc3067fe07000000078787879981e1c3ff007ffffc00003fffc03ff01ff87ff33fcdf9999999955ffe6a
  | 2, 5 => 0xfffffffffff00000000000000781e00ffffffffffffffff801fffffffff81fc3fffffc03c3ffffff8003c3c0000000000001ff800003f1ffffff0000000000000000000000000066667fffd5000003ffffffffffffffffffffc0000007803ffffe1fe01ffffe0007ff
  | 2, 6 => 0xe038dff966accccffccaae3337ffffffffc007fffffff807ffffc00fc7ff9e33c3c3ffc333f0f1e07803fc0fe000000000000000000001e1e000fffffffffffc006701c6fcfb350000000000000003ffff8000003fffffffffffffe007803fffffffe01fe01e0007ff
  | 2, 7 => 0x3f1fffffffffffffffffc3c7801f8fffffffffffffffffffffc0fff8001ffffffffffffc00fffc071bfffcd59999ffff55c666ffffffe1e78cfffff0f0ccffffe01fffff03ffffffff807f801ffc0f000001fc3fc000003c000fe1f87ff33fcde000000000000000
  | 2, 8 => 0x3c01980660ff00ff00f0003fd7fe07ffffff800000000000000380ff7e7dfb80003f3f003fc01c007e0000f19e1e0000199f878000001ffffffffffffffffffffffe000fffc0780007fff87ffe03ff0007fffffc0003fffc03ff01e00003c3cf180001e1e1980000c
  | 2, 9 => 0xe03fdfffffffcfcffffffff3f780000ff03f800007f807800003f80e37e65fabf333f333ab8cfddf8003fff0000001e1e001ff80c003f1ffe78cfffffffffffc3c7fe1fefffff766667fffd57ff9bc00fc7879e33c3c3c3c33000f19f87fc00000001fe000001ff800
  | 2, 10 => 0x3c01fe07f0fffffffffffffff800000000007f807f8078001ffff0ff66659abf3f33332abfffd5f871bfffcd5ffffffffffffffffc3fe0000000000000000ffc00001f8c0c30478787878667e1e23f0ffe6659ab33ff3332abffcd5ff81c0030e61e1e001e6607870
  | 2, 11 => 0xffffe000000ff00000000ffff87fe070f0c3980000000000000000f000001fc3fc000003c000fe1ff81c3c00e01e1e1e006007873fc001e1e0000000ffff00ffc0601ff8fff3fe78787878667e1e33ff038000003fffc000003fffe1c071bf3ecd5fffffffffffe66e
  | 2, 12 => 0xffc0e1e18730f000f003000039fe1ff0000007fff8000007fe003f0007fffe300003ffff33ff01ff80003c300000001e1e0007803e038df9f66accccffffaaff3377fe070000007fffffffff81e1c00fffffffffffffc0003fc00ffff87fc03f01e01fe000001ff800
  | 2, 13 => 0xe03fdf9f7eeffffffffff000007fffff0f3c60000000000000003ff007ffe003fc03fffc03ffffe00003fffffe0000000000000001fc0206081133333333551ccca801f8f0f3c67ffff878667ffff00f007e01f83fc03f0038000ffc00000000001fffe0001fe007f0
  | 2, 14 => 0x1fc72060995333303035500cc8fe1f800000000000000007fe0000ffcf879e77cfcfc3c377f0f39f80183c30c418181e1e4407863003f0000000000000000000000701fefcfbf766666666557199a800000000003fffffffffc00001c07fbffefddf9f9fff9ddfe7ef
  | 2, 15 => 0x3ffe0007f0ffff0000f0003f87e1c6ffffffe6667ffffffff9bc00fc7879e33c3c3fffffff0f1e078e400032a66666666aa39995003f1e1e78cfff0fff0fcfc3ffffe01fffc088181ffff88ffe07fff007f81fc3fc03fc03c3ffffe00000000000000000000000000
  | 3, 0 => 0xe038dffffff0000000000000007ffffffffff80000000007fffc3f0007fffffc0003fffc03ff01ff871bfffcd59999ffff55c666ae03fdf9f7eeffffffffffffffffe1ff000000007f807f87ffe00000fc0000003c3c0000003f0f01f87fc03c01801fe01e019ff800
  | 3, 1 => 0xfc38c0000000000000000000007e1fefffff77fffffffffffffbfff03800000000000000000f0e1c07fbf3efddf801f801c0007ee003f1e1e78cf0f0ffffccfffc7801f8ff000078787f80007e1e3f80e366659abffff3333ff8cff400003fffffffffffffffe0000f
  | 3, 2 => 0x3f1fffffff0f0f0f0ccfc3c6701c6cccb3566667fffd57ff9bff0ff7ffffbb33333332ab8ccd407803fc0fe19801fe01400066f00001e1e780ff00fffff0fc3c6001f8ffffff80007fffff80003ff0ff7fff9abf3f3fffeabfffde007e3c3ff1fe1e1e1ff9ff878c
  | 3, 3 => 0xe038d99966afcfcfcfceeff3f70fe010304088000000000006047ffffffffffffffffffffc00ffe07803c00f01fe00000000007f0ffffe000000f0f0000000fc3c0701c6cccb357ffffffffffffffff0ff7ffffbbf3f3f3f3bbfcfdc000003c30e600001e1e6600003
  | 3, 4 => 0xe03fdf9f7eefcfc000000ff3f0001f8fff3fe78787ff87e7e1e3ff0ffe67f9bf33333332ab8ccd4007e3c3cf19e1e1e1e199f878ce038d99fe6fccccccffafe33357fff80000007ff80000007fffc3ff0387860003c3c3c3c000f0e600000000001fffffffffffffff
  | 3, 5 => 0xffffffffe6affffffffaaffffff01c6cccb3566666666557199a80ffc7ff9ff0000000000000000000000000001e1e1e1e6607873003f0000000ffffffffffffffff01c6cccb357fffe666557fffe800007801e03fffffffffc00f19fffffc3cf19ffffffffffffffc
  | 3, 6 => 0x3f1e1e000fffffffffffc3c67e1c600000066667fffd57ff98380e37e65fabff33ff33eb8cfdc07804000022060600002200010fc38dfffe6accccccccaae33357fe00fffff87ffffffffffffffc00fc7879e33fffffffffff0f01c07180000019998000001fe660
  | 3, 7 => 0xffc0e1e1873ffffffffff00000701c6cccb3566667ffffff199bc00fc7879fffc3c3c3c3fff0f19ffffffc0001fffffe0001fffffffffe000000ffff000000ffc00001f8f0f3c67ffff8787ffe1ff380ff6665fbbf3f33333bb8cfd400003fff0000001fffe000000f
  | 3, 8 => 0xe038d9997ffccccccccffe33357e1ff00fc00007f807f807fe003f0ff807e03c000003fc03ff001ffffc000001fffffffffe000001fc02060811000000000000000001f8f0f3c67fffffffff801e33f0fc7fffe300003fffc03ff01e00003fffffe0001fffe000000f
  | 3, 9 => 0xfc38dfffe6affffffffffe33357e1c6ffff3566666666557ff9a800007ffffc00003ffffc00001e00003c3cf01fffffffffff878cffc0e1e18730f0f00000003c38001f8f0f3c678787878667018200000007e03c000003fc3c00001f8003ffffe00001ffffe1ff80f
  | 3, 10 => 0xfc38dfffe6accccffccaae3337f01c6fffffffffffffffff199bf80e37e65fabf3f3f3f3bb8cfdc007e3c3cf19fffffffffff800cffc0e000000ffff00000003c387e000ff000000000000007fe00000fc7801e03fffffffffff0f19ff81c3c30e600001e1e0007803
  | 3, 11 => 0x3c01fe07f0ffffff00ff003fffffff0000007f80000000001fc00f007f81ffffc03fc03fc00ffe07ffc000ffffffffffffffffffe03fd99966a000000000000000001f80003c67878000066001e03f0e3000000333300000038ccc000000000001fffe000001ffff0
  | 3, 12 => 0xfc001ffe0000000fff000ffc0780000ffffff800000000000003f80ff7e7dfbbf3f3f3f3b800001ff803ffffe0000000000000000fc001fffe60ff00fffff0fff37fffff0000007fff80007fffffc3800306041883c3c3c3ccc0c0c5c07ff332cdf99ff99995fc666a
  | 3, 13 => 0xe3ffdfff7fefffcfffcfeff3ff81e390000ca800000000000000000007879e03c3c3c3c333f0f19f80000000000001fffe01ff80ffc001e000000000f00000ffc067e1c6ffff3566667e7e557f99b80f007fffffffc03fc03c000fffc071b332cd5ff99ff99f5c67ff
  | 3, 14 => 0x1fe0660ffffffffff00337801f8f0f3c660607878447e18300f007801e03fffffffffc00ff80781c0000e61e1e00006600070ffc0e1e1873ffffffffffffffffffffffffff80000000007fe03f80e37ffffff33333332ab8ccd4078e4000000666600000000190
  | 3, 15 => 0xffffffff8000000ffff00ffc07f01c6ffcbfd66667fe67d7199bc0f1c8000654000000000000321f87fbffffdc000000000000000e03fd99f66eccfcccfcaeff3357fffffffffffffffffffffe1e3000007f81fc33003fc03c000cdfc0003f3efc1f801f9f9c1fe7ee
  | 4, 0 => 0xfc38dfffe6acc00ff00a000337fffffffffff8000000000000003ffff800003ffffc00003ffffe1f871b3f3cd599999f9f55c7e6bfffff99966a00000000000000001e390000cafffffffffffffffff0e366659abffff3332abffcd43f8e4ccd32a000000000000000
  | 4, 1 => 0xfc3fdffffeef0f0f0f0ccfc3c67fe070f0c3980000000007ffffc00fc7ff9e33c3c3ffff33f0f1e3f8e40000000000000000399900038c00066affff0000ff003307e1c6ffff357fffffffff800003ffff8000003fffc0000000000000000000ffe00000001fe00000
  | 4, 2 => 0xfc001fff8000000ff0000ffc07801f8f0f3c6787ff87fe7fffe307f0080000000c0c00000003021ffffffffffffffe0001fe007f003ffe0007ff000000000000000701c6fcfbf766667e7e777199bbfffffffffff3333fffeabffcde007e3c3c001fffffffe01f878c
  | 4, 3 => 0xffffffff800000000000000000701c6ffcb357ffffffffff199bff0007ffe003ffffffffffffffe000000000000001fffe01ff80fffffffffffffcfcfcfceeff3f77e000fffc0000007fffffffe03c00fc7879e300003c3c3300001800000000001fffffffffe007f0
  | 4, 4 => 0xe038d99966acfcfcfcfbbe3f3d801ff000007807f800007800003f0e37e7d9ab3333f3f2abffcddc071bf32fd5ffffffffffc67ee1fc02060811fffffffffffffff801f8f0f3c67fff8000007e1e0000fc7879e33c3c000033000f01f871bfffcd40001fffe01ff80f
  | 4, 5 => 0xffffffffff003ff81e00ff03f87fffffffff80003c00fc00000000000000003f0000007e3ffcf18000000000000000e038dffffffccccccccaae3337fe1c6ffff3566667fffd5000003f0007ffe1cc0003fffccfff01e007e3c3cf19fe01fe01e00078c
  | 4, 6 => 0xffffffff800ffff000000ffff8001f800000078787878667e1e300fff8001ffffffc00000000fe1c071bfffffffffffffffffffff003f1fffffff0f0f0f0ccfc3c7801f800f00600780078067e0003ff038000000000000000000001ffffc000001e1e0000001fff80
  | 4, 7 => 0xffffe000000cccc000000fff307fe070f0c398787878799800003f0007ffe0000003fffc03ff00007ffc000001fffe0001fe007f0fc001ffffe0fc00ffffe0ffff780000000000007f807f87ffe003f0fc7fffe33fffffffffffff1e00003300cc198019801400066a
  | 4, 8 => 0x1ffffffffffffffff003fffffffffffffff80000000001fc00fff8001e33fffc00033000fe000000000001e1e1e1e199f878ce038d99966accccccccaaffffffffffff03f87ffffffffffffffc0f007f81fc3fc03fffffc00fffffffffff001fffffffffffffff
  | 4, 9 => 0xffc001e18700f000f0f3003c39fffc6fffffd7fe67ffffd7ffffff0e37fff9ab3330000003ffcc1c07fbf00fc1f9f9f801c1fe7ee000000000000000ffffff00007f01c6cccb35667fe67fd7fff9abf0e366659ab3333fffeabffcd5f871f333cd7999f999f57c7e6a
  | 4, 10 => 0x3c72000195ffffffffff000c8000000000007fffffffffffffc00f007ff9ff3fc03ffc3f000ffe007ffc3cf1fe1ffe1e19ff878cffc0e1e18730000000000000007e000ccc80000007fff807fe02bf0e37ffe003fffffffc03ffcde07ffc3c3ffffffe1e1ffe007f3
  | 4, 11 => 0x3c01fe07f0ffffffffff003f801e00ff0ff9ff807f87f9801fffffffffffffc0003fffffc0001ff871bffffd5f999ffffd5fffefe038dfff66accccfffcaaff337fe1ff0000007fffffffffffe00380e367e79ef33333f3eef8ccd6007e3c3cf180001fffe01f800c
  | 4, 12 => 0xfffffe1e78c0000000000000007e000fffc0000007fff80000003fffff879e33c3c3c3c333f0f19fffffffffffe001e001800078cfc3f1ffff8c0000000000000007ffffffffc67fffffffe67ffffffffc7fffff3ffc3fffff3ffffffffffc3cf19fffe000001ffff0
  | 4, 13 => 0xfc001fff800ffffffffff000007fffffff3fe7ffffff87e7ffffff0ff807e03c000000000000001f8003fff0000001e1e001f800cfffffffffffffffffffffffc07fe000ffffc078007fffe07ffe3c000000000000000000003ffffff800003f000000001fe01ff800
  | 4, 14 => 0xfc3f1ffff8cf0f0f0f0ccfc3c67fffff003c07ffff800607ffff000007f80003fffffffffc0001e07ffc000ffe0000000000007f0ffffffffffffffff0f0ccffffe7ffffcccb357fffffffffffffebfffffffffffffc3ffc3f3f0ffffffffffffffe1e0000001f8780
  | 4, 15 => 0xffc01fffff0ff00ff00f0003ffffffffffffffffffffffff199abffffffffffc0003c3c003f0019fffffffffe1ffffffffe1ffffffc3f1fff800f0f0ffff00fffc7ffffffffffff8787fffe67ffe3f8fe37fe5febffffffffff8cffe07ffc000ffffffffffffe007f0
  | 5, 0 => 0x3c01fe07f0ffffffffff000007ffffff03f87f807f8078001fffffffff81fc0000000000000001ffffffffffe0001fe00000000ffffffffffffff00fffff0ffffffffffffffffffffffffffffffc3f0007ffe0000003fc00000001fffffffffffffffffe01e1fffff
  | 5, 1 => 0x1e000f003807800780180001cfffffff81fc3fffc000003fffe1ffffffffffffffffffe01fffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdbedeaa02a0ffff5555006fffffe890fffc002aaaffff807feafc92fc7879e33c3c3c3c333f0f19edffffbffff55555555ff20540dbedfff5fffffffffffff6ffffdb5fdfaffefffffffffffff5e33f4482aa80015555555403ff57fedffffbffff55555555ff20540
  | 0, 1 => 0xb6bfaa0a280ffff555500febc6793e7eeefbfd55555557fc0110092fc7879e32828282833240a016d7f7ebffbffffffffffffd78cf6ffffdffffaaaaaaaaff902a06df6fffafffffffffffffb7fffedafefd7ff7eaaaaaaabfe40a01c0f1b332cd5111111115500440
  | 0, 2 => 0xe078d99966accccccccaae3335120900050000000000000480000000000000015555555401bf57fe4f9fbbbeffffffffffffd766af6fffb9b6eaffffddddaaffbf75b5fdfaffefd55555557fc814036fb7ffd7ffffffffffffdbfffffffffffffff55555555ff20540
  | 0, 3 => 0xfdffcaaa2a0fdfd555500fffffffeda5551507faaaaaa807ffffdb6fc7ff9e33d683fe8332d5f7fedffffbffffffffffffffff7eefd7adfffe6addddffffaafff7fc9125aaaeafffffffffffa540012f252a80a83fc0154000095fffffffd554541fffeaaaa01fffff
  | 0, 4 => 0xb6bfbf5ffdfffffffffffdaa8024a02050010000000000000a1cd250157d75fc0002aaabfc050e7fbff9554541fbfaaaaa01ffffff6ffffdffffffffffffffffbf77ebd65551106eeeaaaa807ffbffffffaaa8a83fffd555403fffff81dbbf2afddf9f9f9f9dcde7ee
  | 0, 5 => 0x2edf555fffaaaaaaaaff002a036ffa5551507ef82aa8007ebffd27257f80a83f403fc000095ffe05dbc000fff55540001fe00540b6bfbf5ffdfffffffffffdaa807b7fffeffffffffffffffffdfb92f257f81fc3fc03fc03c095ffe93929540541fa00aa00004afff
  | 0, 6 => 0xf6ffea8a2a0ffff555500ffbf706c1811104000000000000a265793ff7e7dfbbf3f3f3f3bbfcfddfefdffffeffffffffffffffeffff7eeaaa220ffff555500fff7ffe890fffc002aaaffff807feafd0b257f01fc3fc03fc03c094fdccdfe9514541ffe0aaa001fa7ee
  | 0, 7 => 0x24bf0a0a280f0f0505000fc3c65b5fd5051407fffaaaa806d5403fdfbffffdffffffffffffffdfffaf5b776cd5bbbbbbbb55ffefffdffcaaa2a0fdfd555500fffff92090f0f00028287878007e0a31bffd2aa8a83ffc1554003f5ffe8192bf00fc1f801f801c04a7ee
  | 0, 8 => 0xe4ffdb9b6eafcfcdcdcaaff3f77ffffffffffd55555557fc81501250102800800000000000050e7b681c3c30e61e1e1e1e6607873f27ce888220ffff555500ebb357ffff5551507fffaaaa807ffffc9048557f57c0002aaabfe40001fefdffffeffffffffffffffeff
  | 0, 9 => 0x1555d5f0000aaaaff0000013297f0f039ad2d787819fe0b32d0dad57f57c03feabffff6a0009792bfc0fe1fe01fe01e04affffffffffffffffffffffffffffffffff5551507fffaaaa807ffffd27257f81f83f403fc038095fffc0f1bbbbeff9999ddddffc666a
  | 0, 10 => 0x49485fe0660dd00ff00a02577f925d8f0f3c478687878647e1e33fcdaffff57eaaaaaaabfe40001faf5bfffcd5111155555520440fffffffffffaaaaaaaaff902a07ffffffffffd55555557fc8150127257f81f83f403fc038095ffedbfebfd4dc1fbe1fea141fafff
  | 0, 11 => 0x26fffe1e7fffafaf0f0fffc3e625e4aff01507f807f800012bffd24007f800015403fc00009557e49363c3cf01e0a1e1e181f878c2412000a00000000000009000025e4aff03f87f807f807812bffc92fc2828a02828000000240a01fbffbffffddfbfbffffddfffff
  | 0, 12 => 0x64ff5fde7fcfcf0fef0fcfd3f7124d8f053c078287828607e1e3092fc7879e33c3c3c3c33360a01c8243f3e000a8a9f9f801fe2aefffffffffffffffffffffffffffe8905550000000000000480003f7ff7af9eb3f7f7d7d733ffffedffebffcff9ffe1ffe1f9fafff
  | 0, 13 => 0xe4ffca8a2a0fcfc545400ff3f736890fff0002aa87ff8007eaafdb5e97ff99a37743ffc2a3f5dfe01123c00f01e001e001804878cdbedfff5fffffffffffff6fffffe890fffc0000005555004800000bb78000a82aaa800000000a81edffffbfffff5f5f5f5fff87cc
  | 0, 14 => 0x6dff5ffe7ecfdf0fff0ecfd7ff9209050500028282828007e0a312f252a80a83fc0154000095fffb681c1400401e1e0a0a0007873e4ffdf9f7eea8a8a8a8ee902a025e4aff03f87f807f807812bfffffffffffffeaaaaaaabfe40a80dbb6955454000000000016afff
  | 0, 15 => 0x24bf1e1e78ca0a0a0a0cc902807ebd6f5f3146eeefafac47ffbfc92fc7879e33c3c3c3c333f0f18497e3c3cf19e1e1e1e199f878cff36aaaa000ffff555500ffd5ffe890fffeafaaaaffffffffeaff6d03d7d75fc3c3ebebffc0f0e6050a400032a44440000aa00100
  | 1, 0 => 0xfd121fff8005555ffff00ffd5ff23d6fcfb356e6e7e7e557f9bbbffffaaa8a82aaa800000240a81fe6d7fffabfffffffffffffabfdbedfff5fffffffffffff6ffffa4e4aff03707e807f805012bffff4487fa80015557fd5403ff57fffffd554541fffeaaaa01fffff
  | 1, 1 => 0x2003555d5f0202aaaaff0000037ffafff3fe7fd07fd07e5abffc92fc7879e33c3c3c3c333f0f19686d403f01e01fe01fe1fb5000b6bfbf4a7d0ffffff55f0febc6048000100002aaaaaaa8037eafff4487ffe0015557fffc03ff57ffbffbffffddfbfbffffddfffff
  | 1, 2 => 0x24bf0a0a280f5f5555500fffdfe976ffeafffffffffffffb7dfb8000000000015555555401bf57ffe6d7fffabfffffffffffffabfb436a01f80f00ff00ff0fda8000176f0003ffffffaaaaffb7ffffffffaaa8a82aaa800000240a81fffffffffff55555555ff20540
  | 1, 3 => 0xff7efffff7faaaaaaaaff902204c805010c018007800781816047ffffaaa8a83fffd555403fffffb7dbffebfff55555555fe0054024bf1e0a780f0f0f050c0fc3c6337fafe53f87ff87fa8787e9fb92f257f81fc3fc03fc03c095fff24496aababffffffffffe95000
  | 1, 4 => 0xfdffdfffaa0fdfdffff00fffff8176f00afffd55500557f801503f6fc2aa8a03d7d5555403fff7f24496aababffffffffffe95000249b0a0a280f050505000fc3c637ffaff53f87ff87fa8787ebffd03256e01b83f00370028094fddfaf5b776cd5111111115520440
  | 1, 5 => 0x243a1e1e608d0d0f0f088fc346337fafef3fe7ff87ff87e7e9fbb93ff2a28a83b3b1111003cced4360040c102206060606220181124bf1e1e78cf5f5f5f5ccfffdfa5e4aff03f87f807f807812bffdbffd7af9eb3ffc3d7c333f5ffe92497fc001eab55fe001e4aabf
  | 1, 6 => 0x4bc94aa02a0ff00550000257ff925f8f0f3c678787878667e1e336d0387861cd7d7d7d7ccdbf5ffc9ffbf3e541f9f9f9f801fe7eeffffeaaa2a0ffff555500fffffec800ffac002aaaffff8037eafd2f257f81b83fc03fc028095ffedbfebffcfd9fb41ff41d96afff
  | 1, 7 => 0xdbedfff5aa0ffffffff006ffff924d8f0f14078287878007e1e33f6fc7af9e33d7d7d7d733fff7e9792bd40f41fe01ea01804afff24bf0b4bad3f0f05a5a33fc3c6703c6cccb356eeeeeeed577fbff91eb6e6d9ab73737372abfcddde4f9fbbbefff5f5f5f5ffd0648
  | 1, 8 => 0xfddb4aaa2a0fd55555500fffff925f8f0f3c678787878667e1e336fb7ffd7ffffffffffffdbffffc9ffbf3efddf9f9f9f9ddfe7ee64ff5f9e7eca8a0a8a0ec902a025e4af501507f807a800012bfffff6d7ffffc3fd57ffffc3ffffffaf5bfffcd59999dddd55e666a
  | 1, 9 => 0x24bf1e1e280f0f0f0f000fc3c624e4afd03f07e807e807012bffc0a247d01f43fc03fc03c090f189792956b55ffe00ab541e4afff00ad1e1478cf0f0f0f0cc6c3c67ffffffffffd55555557fc815000092d55757c02aaaaabfc00001c9ff9514541515000000120540
  | 1, 10 => 0xfdbf1ffff8cf5f5ffffccfffdfc9125aaaeafffffffffffa54003f6fc7af9e33d7d7d7d733fff7ffff79554541ffbaaaaa01fffffdbedfeb47acfffff5f5cc6ffff8d801abaeaf8181d5d5ff8060464002800600c003c003c0c0a001ffffffffffff5f5f5f5fff87cc
  | 1, 11 => 0x6dff5fbe7ecfdf0fdf0ecfd7ff925f8f0f3c652d2d2d2e649f4cdbf6d7ff9fc3fd43ffc3c3f5ffe4dfffc3cffff5f5e1e1fff87cc00edc0007eea8a80000ee002a04844df00fc1f807f807e1935e3193fd7e79fb3f7c3f7c3b3f5ffffbff9554541fbfaaaaa01fffff
  | 1, 12 => 0x4bc95fe02a0ff00ff0000257ffecb46ffaf356eeeffffd537fbfff4487af80015557d7d403ff57e9792bfc0541fe01fe00004afffe4ffdf9f7eeececececeef33b5014292224ca911111112a80040193fd7e29f83f3c3f14383f4fdc497e3c3cf19e141e141996878c
  | 1, 13 => 0xdb40e1e18730a0a0a0a330002036ffafff3f65450555076481503f4487efc0015557f7f403ff57f36496aebabffffffffffe95811fffffffffffaaaaaaaaff902a06cf6effaff77efefffff737fffed0da807f57c03fc03ffff6a001fa243fff000000155540120000
  | 1, 14 => 0x2853555ddf2222aaaaff0008025e4aff03f8552ad52af825550092fc7d7ff7fc3c3ebebfff0f19fbf79554541fbbaaaaa01fffffffffffffffffffffffffffffff8176faaad505555555500001502d0487d7e0015557fffc03fa5189792bfc0fe1fe01fe01e04afff
  | 1, 15 => 0xfdffdffffeefdfdffffeefffff925f8f0f3c678507850665a1e33f4482aa957d55555557ffff57ffaf5bff6cd5bbbbffbb55ffefffd7adfea660ddddff55a0fff7fb27fafcf3f67e507e50765a9fb892fc7879a23c3c3c3c223f0f19ffb69554541feaaaaaa01fffff
  | 2, 0 => 0x66ff5fde7fcaaa0aaa0fc902a000000aaaeafaaaaffffffb7eafd936d7e79f83f143f3c383f4fddfa243fff000aaabfffe01ffabf66ff5fde7fcffa0ffa0fcb13b57ebd6dddb3566666666557999abf7ff7efdfbbf7f7f7f7bbfffffb6c9ebebafffffffffffe97873
  | 2, 1 => 0xffffffffffffffffffffffffffdb1b5aafeafffffffffffed4003ffffaaa9ffffffd5557ffffffffffffffffffff55ff55ff6afff4bc95fe07f0aa00aa00f0002a06df6fffafffffffffffffb7fffd03257e01f83b003b0038084ed524014003026041e001e2605000
  | 2, 2 => 0xfd121fff8005555ffff00ffd5ffa3f7ccff37e67fe67fd7fdd9a92f257fd7ffffc03feabfc95ffffffffd7c541ffffebea01ffffff47ee88a220ccff445500fbb357fffffffffffffffffffffffffedafefd7ff7ffffffffffffff7e8090b300cc1ba01ba01404aeff
  | 2, 3 => 0xffffeaaa2a0ffff555500fffff925f8faffc678787d7d667e1e33fffffefdfbbfffff7f7bbfffff24496aababffffffffffe95000f978dffde6addddffffaaeff7ffb7fffefffffffffffffffdddab81e322208837775555403bfdffe8f5b33fcd599bb99ff55f766a
  | 2, 4 => 0x42485dc0770ff00ff00f0213357b7fff4f3d67ffffafae67fdfb86c0091924540c0c8c8d5403022497e3c3cf19e1e1e1e199fafbffd7adfffe6ad8d8fafaaafc3666da070f0c39878787879981e1cfff6d7ffffc3fd57ffffc3fffffc8f5b336cd59999999955e666a
  | 2, 5 => 0xfffffffffffaaaaaaaaff902a06df6fffafffffffffffffb7ffffffffffa9fc3fffffd57c3ffffffa243d7c000aaabebea01ffabf24bf1f5ffdfa0a0aaaaff9028049125aaaeafffffffffffa54003fffffffffffffffffffff6aa809792bfebfe1fe01ff55e04afff
  | 2, 6 => 0xe978dff966addccffccaae777fffffffffd507fffffff807ffffdb6fc7ff9e33d7c3ffc333f5f7e9792bfc0fe1fe01fe01e04afffb636bf5fd5ffffffffffffe946723d6fcfb354444545455481103fffffffffffffffffffffffffe9792bfebffffe01ff55fe4afff
  | 2, 7 => 0xb6bfbf5ffdffffffffffffebc6125f8faffeffafafffffffffefc0bb78001ffeaaa80003fc00a81c0f1bbbbcd59999dddd55c666afffffebe7acfffff5f5ccfffffa5f6fff03ffffd57f807f92bffc0b250001fc2a8000003c000a81e8fdf33fcdf115511555f20440
  | 2, 8 => 0x4bc95fe07f0ff00ff00f0257ffeda07afaebf850555557f80010393ff7e7dfbbf3f3f3f3bbfcfdc497e1414f19e1e0a0a199f878c00001555d5f5555ffffff6fd5ffe890fffc07aaaaffff87ffeafff4487fff57d5557ffffffff57e00002828a18000141419800000
  | 2, 9 => 0xe4ffdfdfffffcfcfefeffff3f700000aa02a8000055007800000383e77e65fabf333f333ab9cfddfa243fff000aaabfffe01ffabfffbfbffffdffffffffffffffdffeffefffff77efefffff77ffffc92fc7879e33c3c3c3c333f0f19686d401400001fe00aa01b5000
  | 2, 10 => 0x4bc95fe07f0ff55ff55f06ffff800000000002a802a800012aafff7ff6eedbabf7f77776abffffffaf5bfffcd5bbbbffff55ffeff2412000a000000000000090000125f8f0f3c678787878667e1e33d1fbe66d9ab33ff3376abeecd52481c0030e6141e001e6605040
  | 2, 11 => 0xffffeaaa2a0ffff555500fffffa4a0205001000000000000001012f252a81fc3fc015403c095fffb681c3c00e01e1e1e0a6007873fd121fff8005555ffff00ffd5fb7ffafff3fe7d787d787e7e1f336d0382800817d7d555401bf5ffecfdffbfeffffffffffffff6ee
  | 2, 12 => 0xdb40e1e18730f0a0f0a3301439db1b50050007fffaaaa806d4003f4487fff4315557ffff33ff57fb20003c30000a0a1e1e0007833f47adfdfe6addddffffaaffb776db27afaebfffffffffffa5e1cc0bb78001ffeaaa80003fc00a81686d403f01e01fe01fe1fb5000
  | 2, 13 => 0xf6ffffdffffffffffffffdaaa07ffffffffffd55555557fc81503ff6d7ffea83fd57fffc03ffffe00002aababe00015555fe000001b00206081113131313110cc4a925f8f0f3c67afafafae67ffefd2f257e81f83fc03f4038095ffe00000000000000000000000000
  | 2, 14 => 0x1b852060995232303035500c88fedf85551407afaaaaa807ffefc9afcf879e77cbcbc3c377f0f19b28183c30c41a1a1e1e4407873b6bfaa0a280aaaa000000902807b7fffefffff77777777ff99dab6c92ffd757ffffffffffdbf57fdbffbffefddfbf9fff9ddfefff
  | 2, 15 => 0x2ede0007f0aaaa0000f0002a07ebd6ffffbfeeeefffffffffbfc92fc7879e33c3c3c3c333f0f18050a400032a66662222aa1999524bf1e1e78cf5f0f5f0ccfd7dfff891fffc08ababffff88ffeaffff6d7fa9fc3fd57fd57c3ffffe92001540000aa00aa00004aabf
  | 3, 0 => 0xe078ddddf7f8888aaaaff8022036eda55515000000000005abffff4487ffe0015557fffc03ff57ffaf5bfffcd5bbbbffff55f766ae4ffdf9f7eefdfdfdfdeefffffda1b500fc07807f807f87ed4001b6fc2aa8a03d7c1554003f5f7f686d403c01801fe01ea19b5000
  | 3, 1 => 0xfd7acaaa2208888000000902207fffffffffffffffffffffffffd250102800800000000000050e7c9ffbf3efddf951f951dd6a7ee24bf1e1e78cf5f5f5f5ccfffdfb6df8ff51407af87fa8007ebeff81e366659ab33333332ab8ccd524496aababffffffffffe95000
  | 3, 2 => 0x24bf1f5ffdff0f0fafafffc3c6703c6cccb356eeeeeeed577fbfff7ff7ffffbbb3b3bbbbbbcced49792bfc0fe1fe01fe01e04afffb69b1f5ffd0ff55fffff0febc6125f8faffefd05055557fc81403f7ff7fffbabf7f7fffeabffffe497e3c3ff1fe1e1e1f59ff878c
  | 3, 3 => 0xe078d99966adcdcdcdcaaef377048000100000000000000002047fffffffffffffffffffffffffe9792bd40f41fe01ea01804afffffffeaaa2a0fafa505000fc3e6793e7eeefbffffffffffff7fbfff7ff7ffffbbf3f3fbfbbbfcfdc000002830a6000014146600000
  | 3, 4 => 0xe4ffdf9f7eefcfcfcfceeff3f7125f8faf3ee78787d787e7e1e33d1fbe67f9bf33bb33babfcccd4db7e3d7cf19ebe1ebe199fafbfe078d99de6fcccccceeafe33357fffa5551507ffaaaaa807fffff6d0387860803c3c3c3c000f0e724496aababffffffffffedfabf
  | 3, 5 => 0xffffffffeeaffffffffaaffffff4bc6ddcb356ee66ee65573bbfdbffd7ff9ff2aa82aa83f240a80000000000000a0a0a0a000783324bf0a0a280f5f5555500fffdff03c6cccb356eeeeeeed577fbfe4ab6fd57f7ffffffffffdbaf19ffffffffffffffffffffffffff
  | 3, 6 => 0xb6bfbf5ffdffffffffffffebc67ebd6ffff356eeeffffd57ffbff8be77f65febff33ff33eb9cfdc04004000022040400002200000ff7efffff7feeeeeeeefff33357fffffffffffffffffffffffffedafefd7ff7ffffffffffffaf19c8f59514441b9b8a8a801fe6ee
  | 3, 7 => 0xdb64f5f5d7fffffffffff4a820703c6cccb3566666666557199a892fc7879f7fc3c3c3c3fff0f19ffffffd4541fffffeaa01fffffffffeaaa2a0ffff555500fffff925f8f0f3c678787878667e1e3383f76665fbbb3b33333bb8ced400002aab000000155540000000
  | 3, 8 => 0xe078d99977fccccccccffe33355a1b500fc00007f807f806d4002d0da807e03c03fc03fc3f6a001fffffffffffffffffffffb55401b0020608110202020211000005b5fdfaffefffffffffffff5e33f6fc7fffe33d7d7ffff33fff7e00002aababe00015555fe00000
  | 3, 9 => 0xff7efffff7ffffffffffffbb357ebd6ffff356eeeffffd57ffbfc000055575400002aaabc0000016d7f7ebffbffffffffffffd78cdb40e1e18730f0f0f0f3303c39925f8f0f3c678787878667c1c200000005603c000002a83c00001fa243fffaa0aaabffffe1ffabf
  | 3, 10 => 0xfd7adfffe6addccffeeaaf777ff93e7eeefbffffffffffff5d9ab83f77e75fbbf3f3f3f3bbbcfdd6d7f7ebffbffffffffffffd78cdb64e0a0020ffff5555004bc39fe890ff50002aaaffaa807feafedafefd7ff7ffffffffffffaf19b681c3c30e61e1e1e1e6607873
  | 3, 11 => 0x4bc95fe07f0ff00ff00f0257fffffff5551507fd52a80005abffd2f257f81ffffc03fc03fc95ffe05dbc000ffffffeaaabfedffffe4ffdb9b6eaa8a88888aa902a0005680003c65050000066001403f5eb2aa88833331111003cccd400000000000aaaaaaaa00dfabf
  | 3, 12 => 0xfd121ffe0005555fff500ffd5f80000000000000000000000000393ff7e7dfbbf3f3f3f3bb68a81ffb6bffffe154015555e120540ff5a5ffff70ff55fffff0fff7ffffff5551507fffaaaa807fffff490387061cc3c3c3c3ccc0e0c5c0f9f332cdf99dd99995fc666a
  | 3, 13 => 0xefffdfff7fefffcfffcfeff7ff814290000ca911100002a80040092fc7879e33c3c3c3c333f0f19fa241554000aaaaaaaa01ffabffd121eaa0005555f55500ffd5ffebd6ffff356e6e7f7f557f9bb92f257f81fc3fc03fc03c095fffc0f1b332cd5bb99bb9955ceeff
  | 3, 14 => 0xdb6cfff5f7fffffffffff6ff7f925f8f0f3c678787878667e1e336fb7ffd7ffffffffffffdbfffe0481c0000e6141400006600040494040a002055555555006fd7fb6eda55515000000000005abfff81e37777dff3333bbbbff8ccd4050a4000100444400000000100
  | 3, 15 => 0xffffffffaa0ffffffff00ffffff03c6eecbbd666677667d7199a802040000200000000000000201fbffbffffdd51515555dd20540e47ed99f66eccfcccfcaefb3357ffffffffffffffffffffff5f3101217701dc33003b803c084cd5c9b6bf3efc1f8a9f9f9c1fe7ee
  | 4, 0 => 0xfd7adfffe6add88ffaaaab577ffffffffffffffd57fd57fdabfffffffaaa8abffffd55543fffffff2f1b3f3cd59b9b9f9f55c7e7bfffffffffffaaaaaaaaff902a0014290000cabbbbaaaaaab7eefffdfbeeed9abffff7776abffdfe1b060444100000000000020100
  | 4, 1 => 0xfdffdffffeef8f8fafaeefc3e624a02050010000000000012abfff6fc7fffe33d7d7ffff33fff7e1b060444100000000000028995026ce00077faaaa0000ff002207fbf7ffffbfffffffffffed5103ffffaaa8a83fffd5554036aa8000000000abe00000001fe00000
  | 4, 2 => 0xfd121fff8005555ffff00ffd5f925f8f0f3c6787af87ae67f5e306c0080800000c0c04040003023fffffffffff55555555ff2054002ede0007ffaaaa0000ff002a0703c6ecebb766667676777199abffffffffffffffffffffffffff6d7f7ebf501fffffffe01fd78c
  | 4, 3 => 0xffffffffaa0aaaaaaaa00902a07dbe7ffefbffffffffffff7fbfff4487ffe0015557fffc03ff57e00000000000aaaaaaaa00dfabfffffffffffffefefefeffff3f77e890fffc002aaaffff807feafc92fc7879e32828282833240a0124496aababffffffffffe95000
  | 4, 4 => 0xe078d99966acdcdcdcdaae3f3d801250000078055000007800003f5eb7efd9ab7777f7f6abffdffe5fbffbbfffffffffffffdf7ee1b00206081157575757116fd5fdb5fdfaffefffffffffffff5e3092fc7879e32828282833240a01fefdffffeffffffffffffffeff
  | 4, 5 => 0x9224b555d5fffffffffff6fd5fedf6fffafffffffffffffb7fffc92fc2828a03c3c1414003f0f18db7e3ffcf19414155419920500e078d99966accccccccaae33357ebd6ffff356eeeffffd56d5103f4487ffe14d5557fffccfff57f6d7f7ebffbfff55ff55ff6878c
  | 4, 6 => 0xffffffffaa0ffffffff00fffff925f850514078782828007e1e300bb78001ffeaaa80003fc00a81c0f1bbbbeffbbbbffffffdfeff24bf1e1e78cf0f0f0f0ccfc3c6121b000f00600780078066c00036d038280080282800000000081ffffd554541fffeaaaa01fffff
  | 4, 7 => 0xffffeaaa2a0ffff555500fffffeda070f0c398787878799814103f4487ffe0015557fffc03ff57e05dbc000fff55540001fe00540fddb5ffffe0fd55ffffe0fffff80000000000002a802a80254003fefefffff7ffffffffffffff7e9290b740cc1ba01ba01404aeff
  | 4, 8 => 0x1555d5f0000aaaaff000007ffffffffffffd57fd57fdabffc0bb78001eb2aaa800033000a8000000000000a0a0a0a000d828ce078d99966accccccccaae777fffffffffffffffffffffffffffd2f257f81fc3fc03fc03c095fffffffffffffffffffffffffffff
  | 4, 9 => 0xdb4041e18700f050f0f3003c39fffdefffffd7feefffffd7ffffff5eb7fff9ab7777fffeabffdffc9ffbf14fc1f9f9f8a9c1fe7ee00000000000000000000000000703c6cccb35666ee66ed575d9abf5eb7fff9ab7777fffeabffdffe0f1f333cd7999f999f57c766a
  | 4, 10 => 0x92a5b555ddfffffffffff4a880000000000002aaaaaaa8037eafd2f257fd1ff3fc03fe83f095ffe497f7c3cf1fe1f5e1e19ff878cdb64f5f5d7faaaaaaaaff000207e890fffc002aaaffff807feafffdfbfffe883fffffffc03ffdfe05dbc283fff55541415fe00540
  | 4, 11 => 0xdbedfff5fffffffffffff6ffffa5e4aff0ff9ff807f857992bfffffffffffffeaaaaaaabfe40a81fbf7bffffd5fbbbffffd5fffffed7adfff66adddcfffcaaff77fdb1b5aafeafffffffffffed400381e367679ef33333b3aef8ccd56d7f7ebffbffffffffffffd78c
  | 4, 12 => 0xfffffebe7acaaaaa0a0cc902a07e890fffc002aaaffff806d4003fffffaf9eb3ebebc3c333f0f99ffffffffffff555f555ff687ccfdbf1ffff8ca0a0aaaacc902807ffffffffd67fffffffe67ffffffffd7fffff3ffd7fffff3ffffffffffd7cf59ffffebeb99fffff
  | 4, 13 => 0xff36bfffd5fffffffffffda8007fffffff3fe7ffffffafe7ffffed0da807e03c02a802a83e40001fa243fff000a0a1f5f401f828cfffffffffffffffffffffffffffecd8ffffc07aaaffffe07ffefc0000000000000000000009557f6824003f00000aa01fe01b5000
  | 4, 14 => 0xfdbf1ffff8cf0f0fafaccfc3c67fffff553d07ffffaaae07fffff6c92ffd757ffffffffffdbf57e01928000540000000000000540ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebffebfff5fffffffffffffff5f5f5f5fff87cc
  | 4, 15 => 0xffdb5fffff0ff00ffaaf0b57ffffffffffffffffffffffffdddabfffffffffffebebebebfff0f99fffffffffe1ffffffffe1ffffffdbf1fffa80f5f5ffff00fffdffffffffffffffffffffffffffffeff7fff7fffffffffffffbffff25dbeaabffffffffffffe95540
  | 5, 0 => 0xdbedfff5fffffffffffff4aaa07ffffff53f87fd57f80785abfffffffffa9fc2aaaaa803c240a81fffffffffffff55ff55ff6afffffffffffffffffffffffffffffffffffffffffffffffffffffffff4487ffe0015403fea802d557fffffffffffffffffffffffffff
  | 5, 1 => 0x25a020f0038078007801800a1cfffffffa9fc3fffffd57c3fffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 651 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 651 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 651 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 651 then wireAt i else 0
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
  | 5 => 39
  | 6 => 327
  | 7 => 1570
  | 8 => 748
  | 9 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfeaa5ce2ed85502ee4ebb52edd24cdefd5eb78afcf27c626ba44f7c4b9b2be52b5e7eb4ab1d9fd9da0e22acd9b3ee733882c082c84d59a1f73bd504a70d902c96d69b5d76cca4a62672c1fba64014a1061d773a65bd277925297269651bfccd849583ac543089845386067f5365767f3302334152d950d8529fb6869298e92cf267891662234812a221c6c7f10b055ae1090e8400c894d7b0b3b8d72
  | 6, 0 => 0x2f543f412e69cbf72bd70ed52b6109312b464d2f2afe22fe2adbc6fa29cdc8812983cf812964e0a2288465112841108f280315b1276c7a08253cd198247c1c9c23916ad322a94cdf227341822066d34c205583571e69c2a71e040e411d83fd181cf448401bda37d719818b2517a21acf1780bde31642e7d915a2072c148a05c413e16153136fa96111ecef2f11e67f1f117b6eb21063ffc61028fe060f5207040f0cea790ddb1fed0d61ffb00ceecbd40c99eac70c81b2f20bfc75700bc291090b369c880a025bc1089d1887088f066d07fafcfc07ea117407be1ade06f496e50549c06c03c51fee035afef602fa64f701b1e65200eeac4f00b73fac00b645b8
  | 6, 1 => 0x660a5a4465ff2dc563fc6c75631e23d361f71ba261b1cd266123d59a60cd4dcf5f6d305b5ef2dcab5dbfca5e5cd8c3a45ab6fbef5a25e7a75a17d58d56c5024755befaee5541ab6455209c9654c58acb5402bfee5350d97d5340e46552d2be7d4efe96394de2b7a64d94b7174d86a4fd4d82ba744c8d0e4b4c68bc324c1805df4a11cd2847f9585547bf107e45b53916452e3c1844a1d4f3440cee3443c04f8b42d65e1441442d0540ff672d4084771e3ed85e503eca396b3ec0e7543e240e143db9fcc03c71c1593aa3ae2039b0655c39524f8d395118f338bd8fdf383bb3e13837ba9136e7975c3343992e32ef9a6132836c81322fb6c4314d61d02f689964
  | 6, 2 => 0x9bcc4e0f9b94b19c9b715d399a94ac4e9a72c82499c91257984294fa983482e0982d86b796804915964f639b95d993479536e06b950bcef893d907439388cb4c92cdc50f9128e7c08f7bfac98f3d1d678ed6a7a98d4ecbcd8c88c9908a465eff8999738388a23a508829318e873cb01086ca1f7a8602088f835940ac824102ac7ecd3bbd7db52e6f7cdd94a77b5697a17b1bcfc37aa648cc7a712e6278d7b084779f87db772f65a276a51748759866ed756cf263742dc26974283ac073b58283739221a97354e88472eeee72718cd0077110c9456feaaf7b6f687e636ec567116c003c8f6be5c1d76ba6a15b69eb97e669d7d4106917a08a677234e0668b4264
  | 6, 3 => 0xc991506cc8630c52c8382a7ac7e005e5c738a13cc68c11acc6534eaac602d678c53e51a3c4731d75c3285121c303e393c2999865c266e489bfd490a2bf575509bf4d28d4be4dc048bdb62a1fbd58f4f8bd2e5903bd2b406cbca8abfbbb76004dbb60a330bab964deba7ec252ba460593b97344f4b8bc41dab8ad2113b84c8714b7af5fc1b76b3982b744a18eb6d2923db60867d5b6065c84b5bbfd39b4601cf3b3d276a7b3bad177b2347f6ab0b3bbc1b03e0186b007a49caf322db4aecf72a0addf535fadd62ed4ad23050bac1449eda87b7224a831fda4a81b107fa4cf5bb1a1d14095a15bcbd29fce7a799e6ab0ee9db57c789d809c609d7e20d29be9def6
  | 6, 4 => 0xf816eeb6f5066d2cf332014bf2632c26f2029227f1b8e5eaf16d3668f123fd28f0de5299f0d8a18df05a2c24efbe72e8ef3b1d47ee162806ee0241f5edcb8aa4ed4d884ded381834ec748764eb10593eea6e3143e8857db3e6532e5ee5a6f9b2e458b3d5e3d7c4fee3915700e34971ffe2f4c0f1e2b26f80e27f8fbee27191a8e236de59e0453308df58ada2dee0c75cded79aedded4a128de6d26cddd33763edc5fa172dafd0241daae0963d9722417d8f61c83d8746a21d8733751d7c5639fd76ca183d6b93d50d6866a37d56f5e53d4475166d3c9d1ccd29d8cedd2466a5dd200181cd1f40169d10ed3a8d0bda003d04a056acfb31e90ca93ac71c9b225ee
  | 6, 5 => 0xff0dfad6fe3fc672fdd5a8a1fd0b5c76f97d5083f92d4079f9081d6b
  | 7, 0 => 0xb5267ab0b20270b0ae507220ac65b250aad3d6d0a9c659f0a4866b60a3854170a02153f09f9386e09e9056909cbe13e0975d7d20915a7cb09015a6a08ff05a50894db8b0854b33407a8ecb807a8ba9d079798d60789692e07720a17072b8fbc0703f3cf06e2624606d864de06d3d5a706b831c8067b72fa064eee3f061aca100609641005f79f4605f3e1be0568e1cb0562d82e0513ab5c0508f76c04bc783904b3b9c504149159034829b80313334202efa85b02df34f902af43b60285c8da027d3c05023d17c1022e5fef0214e77701c1d4af0184448501701e9d016eee0901520e140139acb0013370340126197400fe0bba00ddacaa00b040de009cca1d
  | 7, 1 => 0x177f261c175808f0174a67d1172286eb16ff47ca16ebb48e16db87d516658c1a166030cc15decb08152e33751527cf5b14550642141a99be13f7d32513db80c413cdcef513525e1413029028126ee6ee124bb9ea12344f22122b43041218da5a1217d218120d0f3e1209bffe11fa125b11ed677b118e29a2110d860011025ee91101aadf10e7aa0c10e7060f10a1038e105fae6e100754e30fd0eae90fc1bf1f0fb83edd0facef040f951dac0f715d0c0f2360c70ec84efc0e657e930e56e7f80e262e370e05841f0dcbec5d0d943bdc0d69f8b30d539dae0d2eb4f20cf472090cd582ae0c51f0e90c33e2950bf766050bb963950b7e38150b6823d50b57c2f9
  | 7, 2 => 0x21aab8b82174f911216f5119214d3cad2141864720ae55402095c482208cfc25205b4efb20312733200d1e75200418632001f1f61ff036351fd4b6831f93c0b81f83d1e61f0d534a1e9c7e4d1e8a09ba1e7de7211e4bb9171e01f7391dff30a61d74b63d1d5bf2cf1d54a8761d20e8041d18c2e81cfffb461cc097de1caf01861cadccc41c9b82401c1b4f211c0f84c21bf5e1041bf30c731bb5f8361bb491571bb37d8c1b8667f21afeb1ca1ad303bf1abab8251aba81ea1aa030a61a156fdb19a3b79719a37236196ff48c1939f47c1931313f1919e216190d62d618b8204618780cfb1874ded0181c0ca31813dd1217c643f817c28e8f17bf34b417b81d93
  | 7, 3 => 0x2bd10ca12bb254ba2ba14e5f2b46e2812b3be98d2b03ffa72aef50c52a063f6b29e3487529d8b8d12993a3d4296b4294294e8bb3290bafe229018c1128c82b4228c747de28a985ec28a03c072899f5ac2891e9e228727a44283e1289280f793f27658a05274f7f6c27085b0226f027f6268b58172650a4c82619d54a26041914260300c025fbf88525e8860825c8bcd825b64e9e25b09a1425a9658c25952790255ab8c62559c8a3252993fe24e08d7224b2ba8124982c6f23f4142323d66c0123c3d3e623bd7fd623a126b0237cdf75236221852351a01d231a64bb230fb7c522ee6797226acc08223b4133222f34b6221f48e121fc1be721f97daf21af3d44
  | 7, 4 => 0x3449995d3431acea342ef2dd3416267d341521d833fed9d133a2557d337f06c133488212332092d732f3eeb732d8423c328d461d327d376f3278888632607e9c3229cf8a321c086431e7888831e4291431cb1f3231b8a78d3164e7e83151dea3313a5c54313229d330be633530ba657c30b1fb2c3068dcd83061e1e03029bc5c3019f37830166e862fbed9f72fab20bf2f996bda2f81dc8a2f712a4e2f30353c2e5aef112e30869a2e2d98992e2afef12e17c79a2e08965c2dc2b55f2d9ef2452d94e5da2d84f1f12d7e1fcd2d6574822d457aa52d4018832d3c4e342d23749a2cf997152cf7c6862cf1b2a32ceadf432c76e7bc2c46766c2c0bc31d2bf82b27
  | 7, 5 => 0x3ec585cf3e9706b43e87bd2c3e5784fc3e2400eb3db5a0413d5acb853d53b7463cf8c8993cd24bcf3cc63f523c74cccf3c6a7a3a3c43c6dd3c1d7d8b3c01a6cb3b8dcaae3b7ba0d23b71b4d33ac8ab9f3a7ddcbe3a18d2d13a13611739f0f12a399a680e398723eb396f1cf4395d73d23927368d3926d0fb39170b0e390d6cb5390a1faa38fb62d738cb14713886ec2a38468b1c38153caa3804dfb937f4cfd037ed4d1737e6fc0437d726b937b7f2a03734ec3337246ae437235dc3371c88c8370cfcf836ea4a6536e9b4de36e058d836c87d193652973f362166ce35decc0935d2ac593593e4463583e4e03582d56735595bd234f5a8ff34e5111d348b41c9
  | 7, 6 => 0x4ad913654ad4bf8d4ac391134abd17144a9105ab4a8523904a80849f4a1cc89e49dd75b749c2e74149880388497ebefa497e448c494dc8ea493fe198491384b748fb6fdc48fa8fba48d96bda487a7262480d3d3747bf57b0479b1e8f47518ffe472d534d471f10cd46c41dad463b9cb04610c55145f0d75245d30e8d45c7f056459003fa453a4809452c5c5f450872be449cab7f446036eb4449233043c02be143bbe51b4345d1d142bf322f42b07a5d42a4fe81425cbab8424ae69e422bf5bf41d1236f4183e57e4160afa8415ec5b0414c2a24413f7441411cef8640e9057b40cce3ab40b38b2340452806400dc2563fea01423faf4df33f1eecde3f0ca2f2
  | 7, 7 => 0x55cf124055be50ef555b6abc5554cc135522912154bedd2254afdd6d5497707f5442c4755422d80d54101a5e53f4d42853d021ab53cbd6885374d8445359c2aa5342b96e52f5349d529eb812528bda6c527b42665263eb31525698805237471151d1e6ce51755fe3512a4ed8511a28bf50f6596350d6549e50d3f88950bcc399508cb8125075d6a55016bfae50163bdf4fe731ea4f6d14b64f52bb704f39a49c4f3155844f29e0d14ee0a3f94e13becf4e0b11554deb255e4dcababa4d616e574d5727714d00fea84cf7253d4cdeec904cd089404cb89b3b4ca95ac74ca8ccdc4bf6ce9c4bcddd2b4bbfcb114b4d3a7b4b4b224f4b19bd6e4af7ca634af6c603
  | 7, 8 => 0x5f02e4255ef28c9d5eeead255ed58aa55e83809f5e7c9e3b5e0501665dfd2e695ddf72b55ddd122b5dd98a345dbf7c615db06e0b5d8b50955d81b6995d448e255d2738d75d2251fb5d1cc4d15cc5c2d85cc5affb5cb79de15c8581a55c5f2fc45c4423e25c3e47cb5c19f3645be9bf4c5bd404c65bcef71f5bbb63e35b255c2c5b143a945ae63bb05aa9b1995a3f1ea55a25d2055a170aed59fde2ca59e7324659d3124059d13eaa598ee9f959775ad4595a8fb558ff5b2158e63e39587c40115821f3d65801c42a57896fd0578360915780e5035758950457105f8757070c4f56b3893556887ab056650c995627727b5600458e55eca32755d71e3d55d15a34
  | 7, 9 => 0x6c0ef7276baec7116b9f19b56b7413c26af397156adf05166ac05b686ab67ff26a9092d56a77f3216a40c5b76a2a681b69fc764669ca8165699a39c26974e50a691f92de68f996fa68c9207468493ead684275cb67e2179067bc2ba9679e9220679d2e7c6770f1946762ef05675cdf696754fd5866c92d04669befb8665b366566545b966643be0665a0717364e7d4c5647651c3646f49c66451957a63e67dd563e0daa363d7187c6376250f632f3cb5630d969562edcbef62d1bbfe62ccf2c4627e3655625000bf61f799d661b8fef36137a548612176f4610e0eaf6107235260afac8760ad96c660a491856007cc165ff4783a5fd6473d5fc444005fc39fa0
  | 7, 10 => 0x755bd4ce754e146e74faee9b748abf9d74818683746f14e6740f871773fad5ba73f9fb9573a2ad45739dd0d77376092573528da17347d38f731dec5972bf060b728c1df77288e37c7283d81772626e60725d1312722a8a6e71e9d2a171d703ac71c9719671b9222871b223f271ad5611719899b971809d01716dfdb370f2bb8470eaf74670e818fb70d5566e70abd6ca6f7281f56f18b6bf6eaed9536eabb4126e62e1246e0e64b46e0aa3406de78ef06dbd95a86dbcd8ca6da1d0876d97da976d95e93e6d778bd56d25bd346d1c5fc06d0bfcff6cfe8d256cf2899a6cdf75ad6cd6c8606cadcb4a6c8e4d4f6c85ab036c8448876c37439b6c3342826c1d2efc
  | 7, 11 => 0x7e1641fe7e09bf007df65ff57dab24af7d86201f7d6c15fc7d3698b97d2b15527d0b10b77cd451587cc47f257caee35a7c8e66227c69a8ba7c51e9927c35fc257c327ac27c09507f7c049b887b6057077b3c6fc47b2246947b205a2c7afae5a77af6e92c7af61b537ab356f07aa4048c7aa2ea437a9af9cf7a8b82d67a8977857a804b167a6cb7da7a36134c7a2ce2f87a290b27794fed057923b56e78af36c178975718785591a8784cd02878273e627825b2727818316777f3687c77cc8da4779c153b775bb929773f775e77311d34770960d076b79a6b768856e2768628ac767c4a6576754d9d764ed88176497d337609b9cf75a999bc758df98c7567283f
  | 7, 12 => 0x8c41e57f8bcf54e98bbbbc3d8b4205528b333b408b1197d98afb01f28ac96ee18abe55c88ab372f48a6c67b38a2be1b889fa684089a815928955c375892a42ff88de689b88b657998896af0c880948ff87af6dbb878ee184878029b287741d358746381b870a9264867a875885ab29b3848f9194847892e4846045eb8418d0d183f258eb83bdb7d783b4ea1f837e504a8366f5eb83420aeb8327345182bdd06b8285c6918269d1828265d083823aeeab81e2ca1681d3c32f81a11918817774a28141899c813b656d8110468180b06233806297bd8031dae5801ee4e37ff077797fefb15a7fa386e27f4cf4837f16c98d7ebd748f7e836c017e36f1407e30875c
  | 7, 13 => 0x97363a6f96d95f6596cabf2796c9855e96a417419667385795faf2c595b92b569574a01094e3145094b0cd94947a2f1c93f85ae693f2783893dc123293dbdd189374e84893646bf0935e2f2d9306621793023c1b9275fb829254013c923e8a8f91c827d091a5c6ba91a06b6c919a97cf916f65b49110daea90faa97290c20f4b90bc018190a7af9c90892e689066cae390375fe6901edd428ffce2d18fcb74758faf185b8f9cdb348f6d02cd8f212ce38f0e14ce8ef38f198eec82708ed7b53c8ec5d16a8ec1da9f8eb24bdd8e7db2588e65e8808e4095808e2e88838deb1aab8dcc95fd8d31ab898d289ce68cbb457b8cadea3e8c7cc56f8c5bedf68c492e8e
  | 7, 14 => 0x9e522e459e103f359db3b2ca9d94ea5e9d693aad9d577f529d4c36309d4562d09d39b84f9d1eedb49d1992669cf785229ce977709cbc98229cb533b19c8253ef9c7455d99c5450049c39a28a9c0cd8479befbc849be8896a9bd756da9bada4e99bab27c59b7d68289b69b2ca9b3bcf879b3747c49b23b4889b0985389abd2e659ab5ef7f9a9081629a8f70539a63a1d99a552cae9a53094c99eba47299e8769b998e81dc9966336f993fbe53993a6305991a769d9907b8ee98ede31198df513a98da5f1e98d7655998d1428798cd057098c5d5839823d743981c1dba97c46bd097bb0c7997acbdb1979656a2975b89c197558bde9752cf4797457b0a974009a1
  | 7, 15 => 0xa7ce4ed5a7bc976ba74de5aaa73adc65a7149313a6f4aca9a6eefa16a6d67604a6b9f95aa6b27d86a67bea5ba6774b95a640357ba5bf1129a5b5c75aa5a74b17a56db6dba544fc09a5131d6fa4e9eed6a4dddfcfa4d3afe8a4cde5cda4a9a228a476667ba470f574a46037bda454e127a407827ea3b43106a363e25da357bc29a34e7244a30fcab5a2d4b0bba2d128c4a22d2198a21bb82fa20951b7a1ff49c0a1d88848a1bba7cca1b6913fa1805d3ea17419bfa13bc272a0d5e191a0b572eaa09a0343a016c1979fdc60179fdc26a59fd188aa9fa9bde39f5dbb509f28c2729f27e2609f22ad409ef5ef599ef5815a9ee8402f9ecfa8da9e9ddfd89e5b7806
  | 7, 16 => 0xb30c7f63b30afdeab30ae19cb2f71c90b2e488ceb2df2d80b2b73e45b2ab3aa7b2855cf6b2387ba7b1d7143db1ce3c7ab1bc9bb0b1bb3335b17be717b0a26912b096b845b032b5edb023ff7bb01f7f16b01a02feafff8846afc067caaf95b2a8af78d74daf5fa4cfaf34af06aef18a41ae68b58cae42d19aadcb1738adc0bf04ad0898b4acc838f7aca577b9ac93430fac82173dac131e25ac124d99abfe9dd5abe01b03abbbaa1babb50bbfabb50135ab6b9f0dab5b74a9aae116caaaa6637baa706fdca9f54c86a9de97f6a9a1ad4ca98b533fa964a337a9472e0fa9430d46a93de178a8dbced6a8b2df49a84c7657a818ec37a8050626a7f3b0e2a7d3d57b
  | 7, 17 => 0xbf9a88d3bf6134c6bf4c849dbf40bc43bf0f29e3be455becbe006b84bdb64b1ebdb05b7abda6d551bda4d002bd816734bd67066dbd339cbebd0af0f5bcc42c34bcc4201ebcb49530bc9c0c5fbbcb0e11bbc864ccbb7901bcbb6cec2dbaf17080ba4cdd92ba417da3ba389469ba286b0cba28122bba1d6aceba0d184db9d94287b966b376b910bf07b89f86c5b89a4bd5b88be143b845b87ab8428aa3b8326cf4b80c888cb7f81430b7d86cd2b7abe818b780820cb777c4cfb7599c14b739b4d9b70544a2b6c11026b6783b91b655f301b63c00ebb5f18713b5c72fceb5baa69bb5a174f8b57b861fb56e394bb4418de9b3dc40a1b3c8953ab398956eb34acaf8
  | 7, 18 => 0xc81f2730c7dde41ec7a5f6c4c784c775c77d6521c76e04fac764c3e1c737093cc6f73229c6ebced0c6b2796bc6adc326c6ac3bd8c65ac91bc65511a7c654369ac639282cc6380503c5ff39a1c5fd51b4c5c6048cc5c05a0ac58749a2c57678aac571c750c55a2346c53960b9c506b13dc4e94653c49e94e4c403ad38c3c6c763c39d3cfbc39c7124c2db7a5ac2cd0c77c2c60f4ac2b11c0dc291ca9ec28f84f6c28f7a3bc26d8dedc23759ecc219a844c1fdc12dc1e6d52bc1e4520dc1ae50e5c1a029c6c18604b2c1609695c1498822c12a3f9ac11c134cc0f75b16c0f5b577c0a69ce5c082a4b8c071433bc057779fc03691f8c0160020bfee87bcbfdddbd3
  | 7, 19 => 0xd2b03036d1f036bad1c8b550d1b12bfdd17678aed168923cd14c61b5d146970ad11194d4d10a9143d108534dd0dc7e4fd09f043ed09a36e9d07f9071d0590796cfb91ec9cfa4cb5dcf765337cf5d67b2cf1008b0cefd6538ced100d5ce143b7dce0af198cdf784aecdea06cecddc2cc9cdd59e19cdd1fc9ccd97494dcd88a925cd77485ecd726d92cd3d5fe9cd203388cd1e72efcd12216ecc7f1d10cc76e58bcc731093cc63f5ddcc3dd6abcc15e770cbe94350cb7e32e3cb56767fcb37e1d1cae3e5e9ca8e7499ca82e4d1ca78034cca6dabcfca2bc237ca0578e5c9e741a6c9e5c2adc9c41893c973b3c3c9555cc4c91f10f5c8a798c7c887f139c84616bc
  | 7, 20 => 0xdd41dc4add1950dedc8abbcedc77b289dc7605b3dc71d6f2dc4e494fdc48edbadc3ecb7bdc2535d0dc185a64dbdf2e83db8b9fa6db89aee9db640746db3988a3db126aabdafe5c63dae8fa02dac79d07da9b2f8cda69977dda584788d969bdaed962ace9d9541a87d8efed87d8ab8c6dd86c86d8d8083958d7f2c462d7eff94dd7ef4a94d7b762f6d786c149d74b9fccd72631afd723b091d71e4fb4d6f70c71d6dac6d3d6cf9d79d6be730cd67d2d5cd6699a20d5e11923d58b596ad57f5945d56132d8d5411c2fd53e2f9dd53a5323d4f9c91cd4ac1907d46bfa92d42cda16d409145fd3cffe8dd3984e2ad3014440d2f06e18d2d081b0d2ca58bcd2bdc401
  | 7, 21 => 0xe6e25abfe6d02b6de65905a8e5fdd998e5eb0704e5df0074e5d9d306e59e1bbbe563cd62e53cb0e6e500e72fe4d89e58e4d3fea7e485ba91e4802607e47dfec2e45caeaee453c108e44dda14e4428f14e439d67be43165f4e42b15fce3e840e8e3d9d697e3d08cb2e3c85480e3b596d1e3ae8bf7e3a2571ce38693b2e358d785e31c7f2be30f56ece2d72b5fe2b526d2e24d3f82e2443485e243d4c0e23d0160e238abade20967a4e1776341e13cfe9de11b01c6e10476d7e0f8803fe02ea024e022a7e6dfec61ccdfcc4edcdf5e8ecfdf5d562adf293675df0dc7fedf005d97decb2c9cdebbf3e3de8d753ade842ec3de5dd1ffde181935ddac1979dd6b91de
  | 7, 22 => 0xf05528faf043c8f6f02e46a4effe0a6fefc8a02fef7bc3b0ef505835ef20aaeeeee42dfdee715ca1ee5c41c7ee587d50ee573222ee50e382ee232b98ede0a3aced8598dfed828e9eed7f06a7ed687d01ed2a0d41ed11b001ecf25e92ecd6a87feca9b022eca7257eec95637bec953893ec8630b2ec649995ec3446d8ec327af5ebe9a055ebbf6fd7eba62559eb8d1f50eb7388ebeb693e5beb5b6847eb51c987eb502601eb31f22aeac73b67eab87239eaa74662ea4cc358e9dfdecfe9a35f3de973ebefe95de944e9570372e9000c28e8fd136ae8d49d57e8a753b5e875cb50e84610d4e835be74e804970ae7c77049e776ca17e776c717e772088ce73c13c8
  | 7, 23 => 0xfba17b77fb449628fb3c0fc5fb3647f0fb15e084faff9335faec58acfa873b4ff9bce6f2f9b12052f9a492cff905cab7f8c3ab85f8b10098f86e9ce7f84907b6f826d245f8029c7af7efff24f7daad3ff7d7dc52f7cea0c2f7bcc0f1f7b43823f7aedcd5f772b562f75ce064f72cb833f6be1b59f6b2d1c5f6819ca5f67a3747f64e45d9f5d07cd1f5c085b6f54c801ef522f740f4e6690cf4e3d6c4f4d74164f4cd8230f4a67251f48dc47df3f755c9f3ebb465f3e928d1f3b3e885f383f695f35513bef31cbe89f3077764f2c866d9f2c05410f25056e8f23e7812f23d4da3f1f919cef1e4bf45f1368d1ff0efa983f0ca90eaf0806e1df0771b39f06e3af4
  | 7, 24 => 0xfff9a920ffdf9f6affa9fa39ffa51c9eff68985bff5e4a71ff49b02fff4471e8ff3a2508ff26c921ff15095efed0e117fed01455fe9888c1fe0fb265fde618fefdd56a8efdd433f4fd9364acfd8d0b63fd5a7d4ffd3b8b21fcef2995fcee666cfcead502fcd4e632fccf5712fc84f220fc792c06fc5978d2fc4be3ebfc29c4fafc09642efbc92630
  | 8, 0 => 0x1133706110fb98ac0fd78a7a0fccaf800f5790440f3fa5900f3ad1d20f2555520f0eb80d0ebc67fb0e0815b50dd52f760dcb36fc0dc84fe20d82bce40c773f860c0d30c80b15f2c70b0609310abeb7b10a7b81a90a6e173a0a4627ff0a39349c0a318f150a2c15650a1983df09362f25092d7b59091c8009090539cd0833f081082f42f207db97c8078e7200076dbcc5074f616d074f5184072b442106f85203069910f8068a022606313f6305dedabf053879fc04d9263804c06354048b09aa0449746d03c5ab7203a207df039fa6b5036a1861030b9f2e02b2e7c002aad2c5029f3d0302364b0c01dbcf08017be39a0109c30d00e490f200e34df100ddf2a3
  | 8, 1 => 0x2629e4ba2603f20d25cf8ed2254a64ef24ebbc0224adcced2456a3632406283b23ba19b0239cfdf323771c992337f35b22e9472922e5603922cbe4a522a83ace2272cfa322628db6224ab559216a7a5e20fe59dd20e76f1520c162cc20413c611f598dcd1f1de2f31e52e8751e1f0c7f1dedaf2f1de9b2d51cb620801c4f9d401c21cf931bfa5e071b7a5e6c1b5837d81b23c1681afe2ed51ab270b81ab0bdc01a80a4a91a3c9bce1a0a904718f6971718d249fc188644d0182316f117e236e61795e897168f19c1165c071916410bfc1499daaf144d75e413e066d313d5d6711398ef5013172ba712afea60127e084312621fea1203cd3d11f56dd811aa665d
  | 8, 2 => 0x3b772aa23b6203c23ac240543a93fdb63a5d6d8d39d18c61394fb8b438e1339038334b8d378e462f37839df3375cae6737599ab236749073357b370535758c3a353ad8eb351f28e734f2412834b61b21346eef69342fa729340a2dc333fa8a6f33dd330932624d2e321af5983209bee431f62cad31cf51d531cd2cc231a9088330f8a76830290db42efd20052efb36e42ee480802e5e87332e1d54c32c76797b2c75d4d22c54b4db2c15bd4a2be60a062b7606152b6a57012adb030f2a7f57d22a709c152a4383fa2a03bd0c29c1469029bd37e2298a64c92946da27292cd5a028f77bf62877513827dc96a02770017727335ae826e82b0126516308264ef7d7
  | 8, 3 => 0x4d4d1ae64d1f0d0a4d0926484ceeee9e4c3413564c197ce34beff0934b8bd0864b7de2204b68370a49e3d24e49ae78a4498803884982a83a493fdda948f2133348c49ed047aa8650479eb2bf4750e8494732c7a146a00c7e465f8381460f73274601619d45c4a49d455186bb4518904744cc331244bce07c4424224d43ef3faf43007ac442b3a25d429c681a41dca50e41a5e6104127055141063c8740fbaa5140c24e17404f1c0b40452806403c12c64004bb263ff68f7c3f565a033ef803273eaffdf93e95daab3d79f0be3d64d1663d5b38783d4653de3d421e443cecc7523ceb48163c72e43a3c5548163c4fa8a53c47a3c83bef7fd43b833cf43b7a38d3
  | 8, 4 => 0x66a83bea668492776673a3f36633c4bb65cf86ba65b7cff065ac0cb8658d4dec64fe0ced64ea79b16498198864551b2863e0daa3632cf89862e4a82462e1516561f6fab761ea5a3f61cbcfb8619d587e61437d3a611f4c95610435b360e283725faa0f485f0070025ec4e5225e6fdd7c5df356535d2be6265cd9d4965ccd19515c2fe5c95b9300ff5b642e4059d44cdb595bcad858d9d417583a9aa157f54dac57071c3856f6dacc55b0691a55802c59551bf51d54faa4b654e7127f54b439e854acda40547a381d5408293353f2a6e153af9a6d53580fea5259d3f65169f3c25146eedb4fb656414f3dc68f4f23b3f54ee79c974ddd2f934d654bd94d60ad1d
  | 8, 5 => 0x7b0410d47aa961167a7d51517a74076c7a73dcc57a72d59579eed83c79eac4a479925e6378dc266778bbf1df7761408c7703944876c6f065769239d8763fb6b175a3384475835276757c98e975001a6b74c2d76b7433b9e7742490e174202eff740f0c9873f2d574731551ac72973ea3722f1a6071df6540716e180b71246430709f29e0703826c06ffb47d66ff842d26fe334a96fdfd4706efb5b9c6e9f6f316def1a866dc9ac696d7021b16d097f346c3fb0cc6c3b3fd86c2af9786be756ea6bdfc9916bd100ab6b6945db6a9ca6ba6a43e06669f7689d6990f250697b9b7e696c7d4d694327da69299735689a8b93686b79bd67c38335670c27f966b03c99
  | 8, 6 => 0x904481bd8f7b7f1a8ed83cbc8ea617348dbb17a38d9263128d8d8c8c8d7050208d6196138ca08ee28c564a1f8b44b64e8b313f378af104c38abc432d89aaf21e896c6154891d8b73891622078900296988f3d1a288e0c85d88d9bf08887d9a7e87eccaff878f7c00878bfb7785f394f385a5fba68533b1568529b7e685096e7584f45e3c84cb225e84c7ef06847d64f584515c6283f51b85838f1173835820f58338b34d8335bccb8162dfe3816091638147473580bf2f29805cdfa18059a252800163fe7fe33ba27fd0a08c7fb76cb07f4e6f717f3218677f19460a7edfe1557e22d36f7e1a41d17ddf8e827d7af2fe7cd1c3137cc8d37b7c5139427bf5a68f
  | 8, 7 => 0xa4c972f6a46f7ccda46d1040a445f1fca437b696a4219285a390573ea2bcd0bba250b03aa1f93924a1798e48a08a9f8fa0879d3aa0580e3a9fe86e8d9f7083209f665d639f1e214a9ed6f20d9ea809f79e87d3649e80c2f39e6b37349d88b8ae9d7dd3be9d74f3089d5b9bb69d1eedb49cacdeca9c975c789c5f7a039c2db8489af4a6149abe4f199a6434249a2e810c99ef25fd99eba47299d191d89993231599601a5b9953801d98cdf0cd98a02c33988a940b98183d3a97a08bf0976cea5a971576b396c7ac3d969dce7695a5e4029575775e9462b9ff9430861d9422854893ed392e9380803992e93b1e92586433924c0e44916cbbed90bdf75290af3f80
  | 8, 8 => 0xbc1bf5eebbfe3380bbe65413bb57e24fbb3c7291bafd5248ba5dd02cba193071ba0fad65b9b6b765b9a9397fb95728e1b917cd8fb8d96746b89cf869b87c35b6b6d8d75bb68da774b6074455b5f3d32ab428e0a8b3a73663b36f1e86b3030af2b2c3d893b29d1a79b2716118b1835a13b0ba412eb08cb4d5b07cfb78afe6373aafb0dd90af18598aae97cbcaae13f666adb40031ada8e087ada2c284ad8f2f48ac905a35ac88f15aac0707d9ac03c689abd1ae2faba80171ab24231eaa8f5ebaaa57ed2ba8b166afa85be6eea854886da8249728a81a4110a7b45779a7a52599a787170ba7451c10a7325707a6c36e48a641cd3da6132c8fa5e1048ba595d4a4
  | 8, 9 => 0xcf2bfc21cee4c0d7ce984a8acdfdc547cdd866edcd8669b3cd75390ecd1d64afcd087d4bccf611f9ccaea0ebcbfcd68ccbf52518cb4cccc0cb078035caea6e3dcad798a1caada87dc9ebfcccc85c2247c8056c20c7b2b977c78ef939c74fc98cc712a95cc6ff1725c6ac745fc6961c3bc5d12534c5abd254c57678aac541960cc520b378c4724e40c404d970c401c7bcc3c94e1ec3b2d527c397ce49c35c2706c31a71ffc28895cfc24a4dcbc23db30dc1c961a3c1a17268c174ce48c11ea7c2c0847af0c0277fcebffa6377bf932072bf6ba5fcbee9bc69beaa9bedbea0b357be9151c1be46a967be3cff8dbda79e73bd803bb0bcb08eaabca76cc7bc493651
  | 8, 10 => 0xec49cb77ec02065cebd29a6deb937f53eb387d72eada512aea5ac554ea35130dea1cb7a9e9ece1f0e9c11186e955a311e92f5526e90c618ae8083267e7b46f4be7484ecae71ca81ee6ede709e646e807e5b9d19ce591dc4ae57b7d34e4f1973be2b31bb3e1f7d916e1daa23be152439de0839152e079795be052c65fdfdc66f4dfb9ecf3dd4e61d9dc6d9039dbcd82d2dba8f6f6da40aaa2da3e4308d9ce1a0cd962ace9d953f517d8a178c2d85ec19bd7a55292d7202886d714b7dfd702bf77d64c5e49d6069045d5785759d56e1b5dd56a2110d544fd3ed4faffb6d4029aa7d3803890d3261dd9d2cc32a8d1bae1c4d14d2c02d12c9509cfe18f39cfa4eee7
  | 8, 11 => 0xffa59132ff59cf87ff4ee851ff1600c5fe02d276fdf36a02fd3f6a72fcd07d12fb7f6cb6fb6d6566fb10db2cfa8ae9a3f9cf5244f921b10ff889789af8213c27f7e6f7f4f6b1a46cf60d202bf589f083f4ea3e47f4d53b27f4a87c20f49d0e79f3e99500f3481209f2d76f2bf2d294c6f2d2750bf2cdd8a2f2a17b2cf1714c2bf16dda4df110d2ecf0fd7c3cf0fa02bdf0ed0e96f0cb414af0c94cbfefced22eefbf048eef86a911ed407379ed235708
  | 9, 0 => 0xf98822def7e6f7f4ebbf6fd7dac79d07d292fa8ecbc2a3a1c2f82f95be137c31b2f317faa31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d475dbbe83dd5d1c119d9378515d5932113753dcd0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x4051d310c84004151d300c84006311d3110140083101464c4400000000008410100000000841010011d310c83006311d31101400000c8604c43004051d310c8400484c0631054006311d31101400650c83110140000000000841016311d3010540000041300c830000041310c8300474c831101400000000008410132101464c44000000000084101484c06310540000000000841010000042104202000000008410183105464c04006311d3110140083105464c0400001856510130000000000841010011d310c83004051d310c8400
  | 5, 1 => 0x4051d310c84000000000084101000004210420283105464c04006311d311014006511d3110140075105464c0400
  | 6, 0 => 0x100105310c83000000000010103000c4050c8300000c86510d3000000000084101000c8008c43000000065101200000000640a200000c86110d300000004210c202000000001010300000104c02000000000000000000c4048c830000000104c4200000c863101300000000000000100188310c5300000c8311013000000000084101000c0068c8300000000000000100006300c830000184320c930000000614082020011d31101300000c063105300000004510c20200014310c83000019465501300000c463101300
  | 6, 1 => 0x4210c202001c8304c0300000004210c202000c83001230000000104c0200000c8600c930000000604c4200000c4058c830000000000841010000000084101000c86510130000184320c930000000451082020011d3110130000105464c0300000006140820200194255013000005465101300001d4434c8300000c4300c8300000004210c2020001e310c83000019431101300000c86510d300000c4048c83000000000000001000000000000000000320c4200000000505420200000100c8200000004210c2020000000084101
  | 6, 2 => 0x1c0434c83000000041090202000c0304c83000000042050202001c8304c0300000843608530000000430902020000000000001000000000000100000000000030000002840200000004309020200000464c42000000000000001000c4300c8300000004510c202000c8008c43000000005054202000004210c2020000000000001000c8304c430000195310c83000011d310c830000000431082020000005054202000000000000100105464c03000000043108202000004510c202000c4300c830000115310c83000001a310c8300
  | 6, 3 => 0x841010000043090202001d5310c8300000004210c20200184320c9300000c8008c43000000000000001000006504120200000000841010011d3010530000000431082020000043108202000843608530000188310c5300000c831101300000001041620000000000841010000000000001000c8008c43000000000084101000004210c2020011d310c8300001d44040a300000c86110d3000000000084101000000008410100188310c5300000c83110130000000160142000019d310c8300000000008410100105300c8300
  | 6, 4 => 0x10011d310c8300000c4300c830000016310c830000000411082020000000000001000000000000100000421042020000000000001000004210c202000000010010300000650052020000045108202000c86510d3000011d310c83000011d31101300000c4154c8300000c06310530000184320c93000000000084101000c46310130000105464c0300000c86310530000016310c83000000000084101000c4300c8300000c8310c530000000410902020001a310c83000001e310c830000000431142020000000000001
  | 6, 5 => 0xc86010d30000000038412000000042050202000004510c2020000000084101000004309020200188310c5300000c8311013000000000084101000000000000100000650052020000001841200000c8300d43000000042104202001d4464c030000000164c0200000c86510d30000000000841010011d300c830000184320c930000002310c830000012310c8300001c4434c83000011d310c83000008436085300000004210c202000004311420200101310c8300000c8350c43000001a310c8300000000000000100014310c8300
  | 6, 6 => 0x4210c202000c8464c430000000000841010000000084101000c46310130000000310c82000000000000001000c863105300000c4620c5300001d4300c8300000c4054c83000000000084101000c0434c830000000310c820000000000841010001a310c8300000c8028c4300001940390130000000000000010000041090202000c831016300000000000000000194019013000000000000001000c4434c83000000000000001000c8008c4300000c4614c83000000041090202001c4434c8300000c8264c43000000043114202
  | 6, 7 => 0x10011d310c83000000043108202000c83001630000014310c830000000464c4200000c063105300000d4651013000011d3110130000000320c02000001e300c83000000060105200000c463101300000c8631053000008036081300000006504120200000430902020000000000000000006504120200180320c930000000431142020000000000001000c06310530000000000000000001a310c830000000050412000000000084101000001001220000016310c8300000c8631053000011d31101300000c063105300
  | 6, 8 => 0xc83104130000105464c0300000000000000100000320c420000012310c8300000004210c202000006504120200000431082020000041108202000004144120000000000841010001e310c830000000000841010000042150202000004210c202000c86510d30000012310c8300000000008410100085320c43000000000000000000843608530000014310c8300000000000000100012310c830000000000000010001e6510130000000300c820000084360853000000000084101000006504120200000000000010000000084101
  | 6, 9 => 0x10000045090202000000008410100101464c4300000c063105300000c8354c430000194055013000000042050202000c9320c030000000651012000000000000001000c463101300000c86110d300000c86310530000002310c8300000000008410100000300c8200000c4300c83000011d310c83000000000084101000c8060d4300000c4068c83000000000084101000c86110d300000c8254c43000000000000001000000000000100184320c9300000004315020200000431142020000043108202000c8324c4300
  | 6, 10 => 0xc863105300001c1310c830000000300c82000000000000001000c4068c8300000004210c2020000000084101
  | 7, 0 => 0x414162000000000084101000000581420000000310c820000000000000010000000054102000000000000400000000000000000000000001000006010d200000000580e200000000010410200000000161020000000000000000004140a2000000000000004000000000000100000008c820000000414c8200000000005410200000304c020000000000121020000000000002000001640e2000000000000002000003100a200000000640e200000000500a2000000000000000000000000000000000000000040000000000004
  | 7, 1 => 0x1814200000000000000000000000000040000000000004000000000d102000006005520000000610c12000000000050102000000010c10200000360022000000006901200000000001010200000000000010000000000001000000000000100000350d5200000001640e2000000000812200000000008410000000651012000000000000004000003110120000000310c8200000001640e20000000000000020000000000004000000000000000000000000010000000000000000000580a200000000005410200000414c0200
  | 7, 2 => 0x5812200000000008410100000310c52000000000041102000000000000200000414d42000000000000000000000000000100000464142000000005414200000000000e102000000004110000000008c42000000000000001000000000000200000001041020000000000003000000010810200000000000010000005901200000000000000100000464c420000000000000000000000000002000006110d200000000180a200000000480a20000000464022000000000000004000004141420000000000c11020000002814200
  | 7, 3 => 0x54102000006011520000000310c820000000000000040000031016200000000581420000000001081020000002812200000000181220000000300c82000000005802200000000005410200000360022000000031101200000000000000400000460d520000000000000010000000016100000003100a200000004640620000000000000010000000000000000000640e200000000005410200000620c5200000000381220000000404c820000000310c82000000000000004000000000000100000038142000000000000004
  | 7, 4 => 0x9152000000000000004000000381220000000600d52000000000012102000004140a200000006008520000000008c420000000000411020000001812200000000000000100000000000010000005412200000002640e2000000001885200000006500220000000008c820000000000000010000000000001000000000810200000000000010000065101200000000580a200000000001410200000000000000000041416200000000000a1000000041402200000000000000400000001081020000005414200000004510c202
  | 7, 5 => 0x114102000003000a200000000000a102000000381220000000001441020000000000001000004540a2000000003885200000003600a20000000000000010000000000002000000009010200000304c02000000000000001000003100a200000000000000200000000000040000000000000000003608520000000000000040000060095200000000000000300000654c42000000000000003000000000a10200000000411020000000108102000003050120000000350c8200000000001010200000350d5200
  | 7, 6 => 0x1000000541420000000310c020000000620d520000000000c1102000000000000400000310c520000000000000040000000016102000000000510200000601152000000000000004000003040220000000000101030000000000001000000000000400000000000000000000000000000000000000400000000000040000000000000000003600620000000068c42000000036014200000000000a10200000310c82000000000012102000000000e102000000000000000000310c820000000058122000000000114102
  | 7, 7 => 0x46402200000002640e200000000000000400000610952000000041108202000000000000100000000501020000000104102000000000e10200000000000040000000000001000006310520000000000000040000041402200000000010c10200000058c4200000000010c1020000000012102000003100e20000000600c5200000003040a2000000001895200000000000000000000000000040000000000000000004210c2020000000012102000000000000400000018c92000000001841200000000010c1020000000006102
  | 7, 8 => 0x310c8200000000000000400000050122000000000000000000000005410200000360852000000000000002000000001210000000068c8200000006510d200000000389520000000464c4200000006005520000000000411020000000000000000006048420000000310552000000036002200000000004110200000018c82000000003854200000000000000100000000000040000000000001000000080a200000000000000400000610c9200000004140a20000000310c5200000003240e200000001040e2000000036085200
  | 7, 9 => 0x61020000000000004000000000000200000300c520000000000000040000005085200000000000a10200000000c010000000058c820000000038c820000000310c8200000002640e200000000000000100000068c020000000000000020000000000004000000000000000000018022000000000000004000000000000000000600852000000041416200000000180e20000000300062000000000000004000000010810200000038122000000000000000000000640e20000000300c8200000000000000200000314c8200
  | 7, 10 => 0x15454200000000000000300000434c820000000464c0200000000000000000000154c820000000000000000000000016102000003609520000000654c0200000000380220000000464c4200000003001620000000000411020000000000001000004140a200000003000e20000000310c8200000000000000000000300c4200000000008410100000059152000000060115200000000005410200000018d520000000631012000000000084101000006210d20000000058c4200000006041620000000050122000000000000004
  | 7, 11 => 0x3000002148420000000000000040000030416200000000000000400000000000010000000104102000000000000000000310c8200000004140e200000004040a200000000000000100000000411020000031014200000000000000400000154c0200000003540e20000000000000000000005505200000000000000400000000000040000000054102000000000000000000000081020000000000000000000000000400000000141020000000012102000006540e200000000000000000000610d52000000061501200
  | 7, 12 => 0x180a2000000000000000000000000000400000018142000000000000000000000080a20000000464c4200000000000000400000000000000000000000001000000081620000000414162000000000108102000000180e200000001640e20000000001141020000025414200000000000a10200000300c82000000065101200000000000000000000311012000000000000004000001501420000000350c42000000006814200000000000000200000069012000000032414200000000504120000000310c82000000004885200
  | 7, 13 => 0x4140e200000000000a10000000038142000000010412200000000000000100000068c8200000000000e1000000000000000000000001210200000434c8200000000000000000000464c0200000000010c102000000010410200000610c9200000000010410200000635012000000000000004000003100220000000000000040000000002100000000001210200000000000000000031012200000000010c102000000000000400000050c820000000320c42000000000041102000000000000400000000000020000000000002
  | 7, 14 => 0x4000004141420000000310c82000000001812200000000000210200000404c5200000000010810200000300d42000000035414200000000000000400000069012000000000054102000003600220000000000000030000000000000000000000000100000600d5200000000005410200000000061020000025412200000006510d200000003100a20000000000c11020000001901200000001501220000000620c520000000404c820000000350c8200000000380a200000000010410200000324122000000000000001
  | 7, 15 => 0x6010d200000003001220000000600c920000000310c820000000000841010000000000001000004641420000000001141020000001802200000006210d2000000065002200000000000000000000000000030000000090102000000000000300000008c8200000001640e200000006500a20000000250952000000005901200000000004010000000039012000000065101200000003110120000000048c8200000004140e200000003640a20000000000000040000000006102000000000e10200000000141000000000000001
  | 7, 16 => 0x1000003140a20000000000000040000035412200000000081620000000000000030000003802200000003600a200000000010c10200000008c4200000000010410200000000000040000060416200000000000000000000000000040000000101100000000180a20000000600952000000001905200000006110d20000000264c4200000001550120000000620d520000000008c52000000036095200000000081220000000350d520000000000061000000001814200000000011410200000000000000000003812200
  | 7, 17 => 0x360022000000015402200000000500a200000000004110200000300c82000000041414200000000580a2000000046095200000004210c202000000380a20000000610d52000000000104102000003100a20000000000000040000000000001000004140e200000000000000000000000000040000046406200000003601420000000620c520000000404c8200000001545420000000364142000000010440200000004210c2020000000000000000000010c10200000434c4200000003100e2000000003814200000003000a200
  | 7, 18 => 0x434c82000000000000001000000000000100000304c02000000000000002000000000a10200000008c8200000000000000400000000000000000000000002000000000a1020000000094100000000000000000000614c8200000001540a2000000000000000000003101620000000600c520000000350c8200000000000000100000651012000000060416200000000181220000000600d520000000310c82000000060085200000000000000100000000841010000000050102000006109520000000000000000000041485200
  | 7, 19 => 0x6540a20000000414c920000000620c120000000105052000000005414200000003600a20000000620d5200000000000000100000351012000000000000004000003010d2000000000012102000000480a200000000010410200000431082020000005012200000000010c102000006009520000000320c9200000003600620000000164c020000000028c4200000000000000000000000000010000000000001000000000000400000310c820000000350d52000000060484200000000381220000000000161020000000090102
  | 7, 20 => 0x300162000000041414200000000000000100000058c520000000310142000000000041102000001640e20000000604162000000063105200000000000000000000000061020000005806200000003601420000000000c11020000000000003000003100e2000000041495200000000004110200000000000040000000000001000000010410200000058c82000000000016102000000690520000000000000000000041454200000002640e2000000000000000000002008120000000054c420000000068c0200000003000a200
  | 7, 21 => 0x610c12000000000000003000000000000400000000c81000000000000001000006010d200000000000000400000000000010000000000001000000580e200000000000000400000058c420000000068c820000000600c520000000000000010000063105200000000000000400000414c82000000000050102000003200a20000000018c82000000035002200000000000e1020000065002200000001640e2000000000000004000000010810200000000061020000000000001000000500a20000000464c420000000000c0100
  | 7, 22 => 0x310122000000005012200000000000000400000320c4200000003100e200000000009010200000000411020000000812200000001541620000000620c520000000604842000000000000004000000001410000000038c820000000300c820000000310c8200000000000000400000600c920000000414022000000000114102000000000a10200000054c8200000004140e2000000025095200000004040a20000000414c0200000003000a2000000030006200000003500a200000000640e200000000010c1020000001915200
  | 7, 23 => 0x80a200000001044020000000058c82000000000000004000002640e2000000030406200000000000000000000068c02000000000000001000001600a20000000000121020000000016100000000480a200000006310520000000464022000000000104102000000010c1020000000000003000003000e20000000000000040000000000000000000391520000000001441020000000000001000006005520000000414d5200000004210c20200000054c020000000610c12000000036095200000006310120000000000c8100
  | 7, 24 => 0x40000061095200000000000000100000000000010000000081100000004640a200000003040e2000000000000004000000640e200000000000000100000464c42000000000000001000003001620000000018022000000065002200000000008410100000310c520000000310142000000000000004000000000610200000000c110200000000000040000000104102000000000000400000000000010000060416200000000010c1020000000000004000000000a102000000010c1020000000000001000004210c202
  | 7, 25 => 0x5901200000003501620000000050c8200000000000000000000320c420000000000c0100000000000000000000320c92000000000006100000004140a20000000000000000000041414200000000000000200000000000000000000000000000000000000400000000c110200000000000040000006901200000000000000200000000161020000003802200000004140e200000004040a2000000005814200000000000000400000000000000000006814200000000000e102000000001210200000000000000000000006102
  | 7, 26 => 0x1000000000000400000310852000000000000004000000000000400000001041020000000006102000000000000100000000c11020000000000004000000000d10200000610d5200000000080a2000000000000002000000000000000000600c52000000045414200000000010c1020000036081200000000010410200000464142000000000000004000000004110200000000000010000031014200000000090d20000000000c110200000000d01020000000000003000006250520000000000000040000031012200
  | 7, 27 => 0x1081020000000000004000003041420000000048c8200000000010c1020000000000002000000550120000000000000040000000000004000000640a20000000000000010000000008102000000001410200000068c0200000000000e102000000081620000000068c42000000000000001000000004010000000000841010000063105200000000010810200000058122000000000000000000006510d2000000002901200000000190120000000000161000000031012200000004340a200000000000a1020000061416200
  | 7, 28 => 0x30012200000000010410200000000000000000060085200000000001610200000600c9200000000000e10000000000000000000006901200000004140220000000028022000000001802200000006210d2000000065002200000000000000200000000000010000031012200000000010810200000304c0200000000010410200000000000010000000000004000000005410200000320c4200000000580a2000000000000000000002509520000000039012000000000054102000003600a2000000000000001000000000a102
  | 7, 29 => 0x6041620000000350d5200000001640a20000000054022000000000000000000000000000100000610c9200000004140a2000000005901200000000000a100000000180a2000000000150102000000010c10200000001081020000000114102000000010810200000324c4200000000000e1000000031041200000002640e20000000048c82000000000000001000000014410200000350c8200000003609520000000434c82000000000000001000000000000100000311052000000041414200000003208520000000600d5200
  | 7, 30 => 0x310c82000000000006102000000380a20000000610d520000000310c8200000000000a1020000000000001000003600620000000304122000000000000002000000010c1020000000010102000000540a20000000104402000000000104102000000000000000000001011000000000041102000003608520000000300122000000000084101000006110d2000000046414200000000000000400000000000020000000000004000003008520000000038022000000000000000000000010410200000304c020000000254c4200
  | 7, 31 => 0x10000065105200000003100e20000000300c420000000000c010000000320c9200000000000e102000000590d20000000104c82000000000006102000006011520000000464c420000000008122000000006901200000000000000100000310c82000000000000000000006550120000000000000010000000000004000000000000200000008162000000061095200000000541420000000620d520000000060d420000000000000040000000000001000000010c102000000000000300000000c8100000000010c102
  | 7, 32 => 0x68c8200000003009520000000350c82000000000000004000000000000300000018c8200000000000e100000004040a200000003005420000000354c4200000004210c20200000600d52000000000012102000006008520000000300c920000000104c020000000000021020000000000003000000000000100000000161020000000108102000001545420000000650412020000000000004000006110d2000000032095200000000580a2000000000000004000006310520000000008c420000000150c82000000000000004
  | 7, 33 => 0x200000414162000000000000001000003600620000000028162000000001816200000000180e200000000000000400000008c820000000310c8200000000690520000000038c8200000004210c20200000300c82000000020081200000000008410100000620c1200000000000000100000000c110200000000000040000000000001000003000620000000018c520000000304c0200000000010c102000000640e2000000000104102000002148420000000000841010000000054102000006550520000000320c9200
  | 7, 34 => 0x6010d2000000063105200000000000000000000038162000000000000000000003100e20000000604c420000000000000010000000054102000000010410200000000c0100000001540620000000414c8200000000180a200000000000000000000054162000000065101200000001640e200000000500a200000000001410000000354c820000000360852000000000000004000003000e200000000541420000000038c520000000620d520000000631012000000000000002000000000000100000008162000000000000000
  | 7, 35 => 0x610c1200000000681420000000610c920000000000000030000000054102000000000000100000068c82000000000000000000000010c102000000081220000000000801000000000006102000001540e20000000000c110200000018c820000000310c8200000000000a1020000000016102000000001210000000000000040000000000002000003100a20000000414c0200000003101420000000404852000000000000000000000000000400000300d5200000000000000000000434c8200000000000000300000464c0200
  | 7, 36 => 0x1640e2000000000041102000003600a200000000081220000000038c82000000065101200000003110120000000305052000000000109100000000010c1020000000010102000000000000400000000000010000000885200000000010c10200000000000030000000050102000000480a200000000000e1020000046402200000000004110200000000000040000030006200000000000000400000310c8200000001640e20000000310c8200000000640e2000000000000000000001600220000000600552000000006905200
  | 7, 37 => 0x25501200000006110d200000000000e1020000000000001000000640e20000000000000040000000108102000001510120000000414022000000000000004000003000e2000000000000004000000480a20000000018142000000000000004000000000000400000310c52000000032501200000003101220000000404412000000002885200000000000000200000414c8200000000001610000000050c820000000000000020000063101200000002148420000000320c4200000000000210000000000000010000000006102
  | 7, 38 => 0x464062000000031105200000000081620000000620c5200000000000000100000404c820000000000121020000000000004000000000e1020000015454200000000581420000000038142000000031014200000006510d200000000190120000000000000030000035006200000000000000400000000000000000000054102000000000000000000008c4200000000000000400000000c1102000003000a200000000005410200000414c020000000310c820000000050c5200000003600a200000000001410000000000c1102
  | 7, 39 => 0x1500a2000000000000004000004040220000000028c9200000001040a2000000001812200000002509520000000000000040000003901200000001541420000000000000010000000144102000003500e200000000000000400000048c820000000068142000000000895200000000010810200000000141020000036002200000000000000100000320c42000000000854200000000000e102000003100a2000000000000000000000008410100000000000010000000000004000003240220000000104022000000000000001
  | 7, 40 => 0x200000350d5200000006510d200000000581220000000000161020000003812200000000000000400000310122000000000000001000000180a200000000000000100000310c820000000050c820000000320c42000000000000001000003550120000000360952000000000000004000000000a1020000000000004000000000000000000008c82000000030012200000003141220000000600c92000000000041102000000289520000000000000000000001802200000006210d20000000310c52000000065002200
  | 7, 41 => 0x80a20000000008d5200000000380a200000003000a200000006510d200000000581220000000019012000000000000004000000000000000000000c810000000154122000000030105200000000588520000000000000000000000000000000003600a200000000000000000000000000010000000006102000000000000000000000c110200000310c02000000000108102000000000a102000000000210000000600952000000063505200000000380220000000068c4200000006041620000000414c82000000000000004
  | 7, 42 => 0x411020000000000004000000000000100000000000020000000000000000002509520000000610c9200000004140a2000000000016102000004040e20000000048c820000000000000010000000000004000002640e200000003540a2000000000006102000000005410200000310c82000000000000000000000000000400000310c820000000000000010000000114102000000681420000000000841010000000000004000000000610200000605052000000041402200000003601420000000000141000000000016102
  | 7, 43 => 0x360952000000000054102000000190d2000000000000004000000010810200000000000040000030012200000004040a20000000600c9200000000010c1020000036085200000000000e10200000620c1200000000010c1020000000054102000000000000400000320c020000000350142000000000104102000000000000100000000061000000001802200000000001610200000058c4200000006210d200000006500220000000000c810000000600c5200000000000000100000350c8200
  | 7, 44 => 0x104402000000000000000000004340e2000000006905200000006011520000000000000040000000000000000000000000400000454c4200000002008120000000050122000000000000004000000000000100000620c120000000000c1102000000080e200000000000000400000058952000000000108102000006041620000000000c110200000000000010000060484200000000585420000000310c820000000000000000000000000000000000180a20000000320c9200000003241620000000000000040000010416200
  | 7, 45 => 0x310c8200000004140a200000000500a20000000604162000000000000004000006109520000000350122000000000000002000000000000100000000121020000015454200000000000e102000000000000200000058c82000000000000004000002640e20000000068c0200000000380a20000000610d52000000000000000000000000e10200000000541020000000108102000000080a200000000000000300000000841010000000000004000000181620000000001141020000041402200000000000000000000300c4200
  | 7, 46 => 0x540620000000454c8200000003110120000000000000040000030105200000000000000100000414c520000000310c8200000000000000100000001081020000000016102000000000000400000068c82000000021484200000001641420000000610c120000000304c4200000006010d2000000005802200000000005410200000464c42000000003816200000000010810200000300162000000002806200000000000000100000414c8200000000000000000000000000020000000000004000001640e2000000000000001
  | 7, 47 => 0x400000620c1200000000480a20000000000000000000000000001000004640220000000000000010000000090102000003011520000000000000020000060055200000000000000100000300c4200000000000e10000000320c92000000063416200000000011410200000414162000000000000000000004140e200000000000a102000004040a20000000008c4200000000280e200000000180e200000000010c1020000000812200000000000000400000058d520000000300c8200000000000000100000310c8200
  | 7, 48 => 0x651012000000000000000000000080a2000000000000000000004341420000000000061020000000000001000000010c10200000434c820000000464c0200000004140220000000000061000000000090102000000000000000000304c820000000654c820000000000000000000001816200000003100220000000600952000000000000000000003600220000000000000020000000000000000001550520000000069052000000000016102000000001210200000000000040000020081200000000540e200000000000a102
  | 7, 49 => 0x40000000016100
  | 8, 0 => 0x14100000000000000100000000c010000000000000020000000002100000000000000000000000161000000000055100000000000e100000000000a1000000000101100000000000000100000000000000000000000004000000000610000000000061000000000000001000000010d10000000000c81000000000000002000000010510000000000c810000000000d5100000000000210000000001011000000000000002000000000e10000000000c81000000000105100000000000000000000000000000000000006100
  | 8, 1 => 0x200000000000020000000101100000000000000400000000c4100000000000000400000000000000000000000001000000000e100000000000000400000000000020000000000000000000000210000000000411000000000006100000000001610000000000000040000000000002000000001210200000000c8100000000000e1000000000016100000000000e10000000000021000000000000004000000008510000000000c410000000000000020000000054102000000000000300000000000020000000000004
  | 8, 2 => 0x200000000d410000000000021000000000000001000000000000100000000c110000000000c410000000001011000000000000002000000001410000000000000010000000015100000000000e10000000000c0100000000001610000000001081020000000000004000000000e1020000000000002000000010810200000000c8100000000000000200000001011000000000000002000000011510000000000061000000000006102000000009510000000000c110200000000000010000000000004000000000a100
  | 8, 3 => 0xa10000000000161020000000000003000000001210000000000000000000000104102000000000000200000000061000000000000004000000010810200000000061000000000000004000000000a100000000010110000000000c910000000000000010000000000000000000010c1020000000002100000000011510000000000c01000000000000002000000010c1020000000085100000000000a1000000000000002000000000000200000000141000000000000001000000001410000000000841000000000016100
  | 8, 4 => 0x20000000000001000000010410200000001091000000000105100000000000a100000000010c102000000008010000000000141000000000016102000000000000400000000c810000000000c9100000000010510000000000d51000000000002100000000001210000000000151000000000094100000000000e100000000004010000000000000000000000000001000000001210000000000121000000000000004000000000000200000000161000000000015100000000008410000000000000030000000104102
  | 8, 5 => 0x21000000000081100000000008110000000000061000000000000001000000000000200000000000020000000040100000000010810200000000000040000000012100000000000000000000000141000000000000000000000000a10000000000000000000000000000000000001610000000000000020000000108102000000000610000000000c4100000000001610000000000d510000000001011000000000115100000000000e100000000010410200000000c010000000000c4100000000000000000000000c0100
  | 8, 6 => 0x1000000010c10200000000c01000000000000002000000000000200000000000040000000000000000000000000100000000c1102000000000e100000000000000200000000c010000000000000020000000000002000000000a100000000000000000000000c810000000000000010000000000000000000001410000000000000010000000000004000000000a100000000000000400000001051000000000000002000000010110000000000c81000000000000003000000001610000000000000040000000000001
  | 8, 7 => 0x101100000000000e102000000000000100000000000040000000095100000000004110000000000551000000000006100000000000e10200000000000040000000105100000000010510000000000000000000000006100000000000610200000000c1102000000000000200000000d5100000000000610200000000c11020000000000004000000010410200000000141000000000055100000000010510000000000c51000000000000001000000000000000000000c9100000000000000000000000161000000000002100
  | 8, 8 => 0xc41000000000101100000000000610000000000000010000000000002000000000e102000000010510000000001011000000000002100000000000000100000000d4100000000010d10000000000161000000000006102000000000210000000000c110000000000c1102000000000a10000000001051000000000014100000000000e100000000000000200000000000020000000000001000000000e10000000000c8100000000000e100000000008510000000000c1100000000000000000000000000020000000000002
  | 8, 9 => 0xd41000000000006100000000000000000000000000020000000041102000000010810200000000c110000000000021000000000000000000000001410000000001051000000000000004000000000000000000000021000000000016102000000001410000000000000020000000000004000000005410000000000000020000000016102000000000e1000000000000004000000000000000000000c41000000000012100000000010d10000000000c0100000000010110000000000951000000000000002000000000e102
  | 8, 10 => 0x6102000000010c10200000000000020000000012100000000000000100000000000040000000094100000000001610200000000121000000000000002000000000e1020000000101100000000000e10000000000c4100000000001510000000000000040000000084100000000000e100000000000a10200000000c01000000000000004000000000000200000000061020000000000002000000000a10000000000c110200000001051000000000105100000000000000100000000c9100000000000a10000000000c8100
  | 8, 11 => 0x610000000000c4100000000000000200000000c41000000000000001000000000a100000000000e10000000001091000000000105100000000000000200000000000020000000000002000000010510000000000c41000000000000004000000010c1020000000095100000000000000000000000000010000000080100000000001410000000000061000000000104102000000010d1000000000000002000000010910000000000121000000000040100000000000000000000000c010000000000801000000000012102
  | 8, 12 => 0xc810000000000541000000000054102000000000000000000000000000000000000004000000004010000000000c410000000000061000000000016102000000000000400000000d510000000000c8100000000000e100000000000000200000000811000000000000000000000001410000000000121000000000105100000000000000200000000161000000000000000000000000000200000000411000000000000000000000000000000000000000040000000016100000000000e10000000000141000000000000002
  | 8, 13 => 0x16100000000000000200000000000040000000105100000000000000400000000141000000000002100000000000000200000000000000000000000002000000000000000000000801000000000000002000000001210000000000c5100000000000000000000000c810000000000c510000000000c010000000000c4100000000000e10000000000c0100000000008510000000000161000000000000001000000011510000000000000040000000101100000000005510000000000c010000000000c81000000000000001
  | 8, 14 => 0xe102000000004110200000000c8100000000000000400000000c4100000000000e1000000000085100000000000000200000000c410000000000000020000000000001000000001210000000000000010000000000002000000000000300000000c0100000000000610200000000c110200000000551000000000000004000000000a100000000001410000000000061000000000000001000000000000200000000c8100000000000000000000000d51000000000000002000000000a10000000000021000000000105100
  | 8, 15 => 0x610000000000c810000000001011000000000000004000000010110000000000000010000000000004000000011510000000000c0100000000000a10200000000c910000000001011000000000105100000000000a10200000000411000000000012100000000000000100000000541020000000000001000000000000400000000000040000000000002000000000000100000000000040000000000002000000000000200000000d4100000000000a1000000000105100000000001410000000000411020000000000004
  | 8, 16 => 0xa100000000000000000000000000030000000000001000000000a102000000010910000000000000000000000014100000000000610000000000411020000000002100000000000a100000000000210000000001051000000000080100000000000000200000000c4100000000009410000000000c01000000000016100000000000210000000000411020000000012102000000001210000000000000010000000000002000000001610000000000541000000000054100000000001210200000000151000000000084100
  | 8, 17 => 0x80100000000000000200000000061000000000054102000000000000100000000c8100000000000210000000000551000000000081100000000005410200000000941000000000105100000000010d1000000000000004000000001210000000000000040000000015100000000008410000000000141000000000006100000000000a1000000000000002000000001210200000000000020000000101100000000000000400000000c910000000000000020000000016102000000000000200000000c4100000000000a100
  | 8, 18 => 0xa10000000000c51000000000000002000000000e10000000000000010000000101100000000000000200000000c110000000000411000000000000002000000000a10200000000000040000000016100000000000e10000000000c41000000000000004000000000000400000001051000000000000001000000000000400000000c410000000000c01000000000000000000000010910000000000000020000000006100000000000a10000000001011000000000000004000000004110200000000000020000000000002
  | 8, 19 => 0xa10000000000000020000000000002000000000000200000000c010000000000951000000000016100000000000000200000000021000000000000000000000000000100000000c410000000000c81000000000002100000000008110000000000000010000000000000000000001610000000000c8100000000010510000000000121020000000000004000000000a102000000000000200000000541020000000014100000000004110000000000000000000000000001000000001610000000000161000000000002100
  | 8, 20 => 0xc0100000000000000200000000c410000000000c81000000000054102000000010110000000000061000000000000000000000000210000000001051000000000000000000000000000400000000141000000000000001000000000000400000000d4100000000000000200000000c11000000000000001000000000000200000000c5100000000001410000000000000000000000016100000000000000400000000941000000000000004000000011410200000000c4100000000000000400000000c01000000000014100
  | 8, 21 => 0x12100000000000e100000000010c1020000000000004000000010110000000000c01000000000000002000000004110200000000c41000000000105100000000000610000000000851000000000101100000000000a1000000000000002000000011510000000000c0100000000000000200000000c81000000000006100000000000a10000000000000020000000000002000000001610000000000121000000000000004000000000210000000001081020000000000002000000005410000000000121000000000000002
  | 8, 22 => 0x400000000c410000000000c010000000000000020000000012100000000000a10000000000000040000000012102000000000e1000000000000000000000000a10000000000c810000000000401000000000000004000000000000200000000021000000000002100000000010d100000000000000200000000541000000000095100000000000000000000000c410000000000c510000000000c410000000000000010000000002100000000000a102000000010410200000000000010000000000004000000000e100
  | 8, 23 => 0x1410000000000c01000000000000004000000000000100000000d4100000000000000400000000000020000000041100000000001610000000000c810000000001011000000000000004
  | 9, 0 => 0x200000000000020000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000002000000000000000000000000000000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 3 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 4 => checkCutEntry dom_125 roots_125 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 83 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 83 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_560 : ∀ i, 560 ≤ i → i < 568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 560 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 568 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272))))) (range_split (range_split (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416)))) (range_split (range_split (range_split z6_432 z6_448) (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560))))))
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
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2057 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 2048 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2057 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496))))) (range_split (range_split (range_split (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624))) (range_split (range_split (range_split z7_640 z7_656) (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752)))) (range_split (range_split (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816)) (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880))) (range_split (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944)) (range_split (range_split z7_960 z7_976) (range_split z7_992 z7_1008)))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 z7_1072)) (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 z7_1136))) (range_split (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 z7_1200)) (range_split (range_split z7_1216 z7_1232) (range_split z7_1248 z7_1264)))) (range_split (range_split (range_split (range_split z7_1280 z7_1296) (range_split z7_1312 z7_1328)) (range_split (range_split z7_1344 z7_1360) (range_split z7_1376 z7_1392))) (range_split (range_split (range_split z7_1408 z7_1424) (range_split z7_1440 z7_1456)) (range_split (range_split z7_1472 z7_1488) (range_split z7_1504 z7_1520))))) (range_split (range_split (range_split (range_split (range_split z7_1536 z7_1552) (range_split z7_1568 z7_1584)) (range_split (range_split z7_1600 z7_1616) (range_split z7_1632 z7_1648))) (range_split (range_split (range_split z7_1664 z7_1680) (range_split z7_1696 z7_1712)) (range_split (range_split z7_1728 z7_1744) (range_split z7_1760 z7_1776)))) (range_split (range_split (range_split (range_split z7_1792 z7_1808) (range_split z7_1824 z7_1840)) (range_split (range_split z7_1856 z7_1872) (range_split z7_1888 z7_1904))) (range_split (range_split (range_split z7_1920 z7_1936) (range_split z7_1952 z7_1968)) (range_split (range_split z7_1984 z7_2000) (range_split z7_2016 (range_split z7_2032 z7_2048))))))))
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
private theorem z8_848 : ∀ i, 848 ≤ i → i < 857 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 848 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 857 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416))))) (range_split (range_split (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split z8_480 (range_split z8_496 z8_512))) (range_split (range_split z8_528 (range_split z8_544 z8_560)) (range_split (range_split z8_576 z8_592) (range_split z8_608 z8_624)))) (range_split (range_split (range_split z8_640 (range_split z8_656 z8_672)) (range_split (range_split z8_688 z8_704) (range_split z8_720 z8_736))) (range_split (range_split z8_752 (range_split z8_768 z8_784)) (range_split (range_split z8_800 z8_816) (range_split z8_832 z8_848))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 45 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 45 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366919971322826057590575701426176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_109898__k11_aux

theorem PEqualNP.Outside.V_meta_109898__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919971322826057590575701426176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919971322826057590575701426176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109898__k11_aux.upper, PEqualNP.Outside.V_meta_109898__k11_aux.lower⟩
