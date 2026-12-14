import unittest
from screen import matches, question_window

def names(s):
    return {x["recipe"] for x in matches(question_window(s))}

class RoutingTests(unittest.TestCase):
    def test_polish_direction(self):
        self.assertEqual(names("Problem 7. If X is separable metrizable and Ck(X) is stratifiable, is X Polish?"),{"polish-direct"})
    def test_comment_not_premise(self):
        self.assertEqual(names("Question 3.3. Is Z Eberlein? It is known that Ck(X) is stratifiable for a Polish X."),set())
    def test_multiple_clauses(self):
        s=question_window("Question 4.2. Is Ck-stratifiability countably productive? Is its product with a Polish space Ck-stratifiable? More results follow.")
        self.assertIn("Polish",s)
        self.assertIn("polish-product",names(s))
    def test_target_map(self):
        self.assertIn("table-relative",names("Question 27. Is a certain family a deformation retract of the hyperspace of a homogeneous continuum?"))
    def test_independent_obstruction(self):
        self.assertIn("compact-escape",names("Question 5. Is every connected space a quotient image of a connected locally compact paracompact space?"))
    def test_no_generic_product(self):
        self.assertEqual(names("Question 10. Is the square of any such space Lindelöf?"),set())
    def test_repeated_stable(self):
        s="Is a compact metrizable continuum with a retract contractible?"
        self.assertEqual(matches(s),matches(s))
        self.assertTrue(all(r["proof_obligation"] and r["substitution"] for r in matches(s)))

if __name__=="__main__":
    unittest.main()
